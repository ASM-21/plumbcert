"""Stage 1H: vector loops with no closed-form closure.

Stage 1F needs the loop output as a ratio of polynomials. A four-bar
linkage's output angle, or a follower riding an eccentric cam, is instead the
root of a polynomial closure residual `F(x, y) = 0`, where `x` are the
toleranced inputs and `y` the unknown. The root involves a square root, so
there is no `num / den` to hand to Stage 1F.

The certificate for a band `[lo, hi]` on a branch `[Ylo, Yhi]` of the unknown
is three split trees, each proving a polynomial positive on a box:

* `-F > 0` with `y` in `[Ylo, lo]`,
* `F > 0` with `y` in `[hi, Yhi]`,
* the divided difference of `F` in `y` is positive with two values of `y`,
  both in `[lo, hi]`.

That is the one-dimensional interval Newton test: the sign change brackets
the closure and a slope that stays away from zero makes it unique. Lean's
`TolStack/Implicit.lean` builds the divided difference itself from `F`, so
this module only has to find trees that pass. Nothing it computes is believed
by Lean except through that check.

Newton's method is used here, untrusted, to solve the closure at sample
builds so the band can be chosen. Angle inputs and an angle unknown go through
half-angle tangents, rounded as in Stage 1F.
"""

from __future__ import annotations

import itertools
import math
from dataclasses import dataclass, field
from fractions import Fraction
from typing import Any, Callable

from .loop import (
    LEAF,
    Box,
    Cert,
    Expr,
    Var,
    box_to_lean,
    cert_to_lean,
    check,
    const,
    deg,
    derivative,
    eval_exact,
    expr_to_lean,
    find_cert,
    ieval,
    half_tan_box,
    parse_expr,
    var,
)

# ---------------------------------------------------------------------------
# Substitution and divided differences, mirroring TolStack.Implicit
# ---------------------------------------------------------------------------


def subst(e: Expr, i: int, j: int) -> Expr:
    """`Expr.subst i j`: rename variable `i` to `j`."""
    if e.op == "const":
        return e
    if e.op == "var":
        return var(j) if e.i == i else e
    if e.op == "neg":
        return Expr("neg", a=subst(e.a, i, j))
    return Expr(e.op, a=subst(e.a, i, j), b=subst(e.b, i, j))


def dd(e: Expr, i: int, j: int) -> Expr:
    """`Expr.dd i j`, exactly: `e[i := j] - e = (x_j - x_i) * dd e`."""
    if e.op == "const":
        return const(0)
    if e.op == "var":
        return const(1 if e.i == i else 0)
    if e.op == "add":
        return Expr("add", a=dd(e.a, i, j), b=dd(e.b, i, j))
    if e.op == "neg":
        return Expr("neg", a=dd(e.a, i, j))
    return Expr(
        "add",
        a=Expr("mul", a=dd(e.a, i, j), b=subst(e.b, i, j)),
        b=Expr("mul", a=e.a, b=dd(e.b, i, j)),
    )


def avoids(e: Expr, j: int) -> bool:
    if e.op == "const":
        return True
    if e.op == "var":
        return e.i != j
    if e.op == "neg":
        return avoids(e.a, j)
    return avoids(e.a, j) and avoids(e.b, j)


def eval_int(e: Expr, n: list[int]) -> int:
    """`Expr.eval` at an integer point."""
    if e.op == "const":
        return e.c
    if e.op == "var":
        return n[e.i] if e.i < len(n) else 0
    if e.op == "add":
        return eval_int(e.a, n) + eval_int(e.b, n)
    if e.op == "neg":
        return -eval_int(e.a, n)
    return eval_int(e.a, n) * eval_int(e.b, n)


# ---------------------------------------------------------------------------
# The centred bound, mirroring TolStack.Centered
# ---------------------------------------------------------------------------


def centre(box: Box) -> list[int]:
    return [(lo + hi) // 2 for lo, hi in box]  # Lean's Int `/` by 2 floors, as here


class Centred:
    """Leaf test and split search for `checkPosC`, with the divided
    differences cached."""

    def __init__(self, e: Expr, nvars: int):
        self.e = e
        self.J = nvars
        self.dds = [dd(e, k, nvars) for k in range(nvars)]
        self.av = avoids(e, nvars)

    def c_lo(self, box: Box) -> int:
        """`cLo e bx (centre bx) bx.length`, exactly."""
        assert len(box) == self.J
        m = centre(box)
        acc = eval_int(self.e, m)
        for k in range(self.J):
            g = ieval(self.dds[k], box + [box[k]])
            dl, dh = box[k][0] - m[k], box[k][1] - m[k]
            acc += min(dl * g[0], dl * g[1], dh * g[0], dh * g[1])
        return acc

    def score(self, box: Box) -> int:
        lo = ieval(self.e, box)[0]
        if lo > 0 or not self.av:
            return lo
        return max(lo, self.c_lo(box))

    def leaf_pos(self, box: Box) -> bool:
        """`leafPos`, exactly."""
        if ieval(self.e, box)[0] > 0:
            return True
        return self.av and self.c_lo(box) > 0

    def check(self, box: Box, c: Cert) -> bool:
        """`checkPosC`, exactly."""
        if c.split is None:
            return self.leaf_pos(box)
        i, m = c.split
        if i < len(box):
            lo, hi = box[i]
            lb, ub = list(box), list(box)
            lb[i], ub[i] = (lo, m), (m, hi)
        else:
            lb = ub = box
        return self.check(lb, c.l) and self.check(ub, c.r)

    def find(self, box: Box, max_leaves: int = 20000) -> Cert | None:
        budget = [max_leaves]

        def go(bx: Box, depth: int) -> Cert | None:
            if self.leaf_pos(bx):
                return LEAF
            if eval_int(self.e, centre(bx)) <= 0:
                return None
            if depth > 80 or budget[0] <= 0:
                return None
            best = None
            for i, (a, b) in enumerate(bx):
                if b - a < 1:
                    continue
                m = (a + b) // 2
                lb, ub = list(bx), list(bx)
                lb[i], ub[i] = (a, m), (m, b)
                sc = min(self.score(lb), self.score(ub))
                if best is None or sc > best[0]:
                    best = (sc, i, m)
            if best is None:
                return None
            _, i, m = best
            lb, ub = list(bx), list(bx)
            a, b = bx[i]
            lb[i], ub[i] = (a, m), (m, b)
            budget[0] -= 1
            cl = go(lb, depth + 1)
            if cl is None:
                return None
            cr = go(ub, depth + 1)
            if cr is None:
                return None
            return Cert((i, m), cl, cr)

        return go(box, 0)


def compile_float(e: Expr) -> Callable[[list[float]], float]:
    """A fast float evaluator for the untrusted numerics."""

    def go(x: Expr) -> str:
        if x.op == "const":
            return f"{float(x.c)!r}"
        if x.op == "var":
            return f"v[{x.i}]"
        if x.op == "add":
            return f"({go(x.a)} + {go(x.b)})"
        if x.op == "neg":
            return f"(-{go(x.a)})"
        return f"({go(x.a)} * {go(x.b)})"

    return eval(f"lambda v: {go(e)}")  # noqa: S307 - built from our own Expr


def pset(n: list[int], j: int, v: int) -> list[int]:
    """`Implicit.pset`."""
    out = list(n) + [0] * max(0, j + 1 - len(n))
    out[j] = v
    return out


# ---------------------------------------------------------------------------
# Loops
# ---------------------------------------------------------------------------


@dataclass
class Unknown:
    name: str
    label: str
    kind: str  # length | half_tan
    branch: tuple[int, int]
    scale: int = 1
    branch_deg: tuple[float, float] | None = None


@dataclass
class ImplicitLoop:
    name: str
    vars: list[Var]
    unknown: Unknown
    F: Expr
    F_src: str
    window: tuple[int, int] | None
    window_src: tuple[float, float] | None = None
    flipped: bool = False
    certs: dict[str, Any] = field(default_factory=dict)

    # -- layout, as in TolStack.Implicit.Loop --
    @property
    def y(self) -> int:
        return len(self.vars)

    @property
    def y2(self) -> int:
        return len(self.vars) + 1

    @property
    def box(self) -> Box:
        return [(v.lo, v.hi) for v in self.vars] + [self.unknown.branch]

    @property
    def xbox(self) -> Box:
        return [(v.lo, v.hi) for v in self.vars]

    @property
    def xinner(self) -> Box:
        return [v.wbox for v in self.vars]

    def below_box(self, lo: int) -> Box:
        b = self.box
        b[self.y] = (b[self.y][0], lo)
        return b

    def above_box(self, hi: int) -> Box:
        b = self.box
        b[self.y] = (hi, b[self.y][1])
        return b

    def pair_box(self, lo: int, hi: int) -> Box:
        b = self.box
        b[self.y] = (lo, hi)
        return b + [(lo, hi)]

    def slope(self) -> Expr:
        return dd(self.F, self.y, self.y2)

    # -- numerics (untrusted) --
    def _f(self) -> Callable[[list[float]], float]:
        if "_ff" not in self.__dict__:
            self.__dict__["_ff"] = compile_float(self.F)
            self.__dict__["_ffy"] = compile_float(derivative(self.F, self.y))
        return self.__dict__["_ff"]

    def solve(self, x: list[float]) -> float | None:
        """The closure on the branch at build `x`, by safeguarded Newton.
        Returns None if `F` does not change sign across the branch."""
        f = self._f()
        fy = self.__dict__["_ffy"]
        a, b = map(float, self.unknown.branch)
        fa, fb = f(x + [a]), f(x + [b])
        if fa > 0 or fb < 0:
            return None
        y = (a + b) / 2
        for _ in range(200):
            fv = f(x + [y])
            if fv == 0:
                return y
            if fv < 0:
                a = y
            else:
                b = y
            g = fy(x + [y])
            yn = y - fv / g if g > 0 else (a + b) / 2
            if not (a < yn < b):
                yn = (a + b) / 2
            if abs(yn - y) < 1e-9 * max(1.0, abs(y)):
                return yn
            y = yn
        return y

    def sample_extremes(self, per_axis: int = 5) -> tuple[tuple[float, list[float]], tuple[float, list[float]]]:
        grids = []
        for v in self.vars:
            pts = sorted({float(v.lo) + (v.hi - v.lo) * k / (per_axis - 1) for k in range(per_axis)})
            grids.append(pts)
        best_lo = best_hi = None
        for p in itertools.product(*grids):
            x = list(p)
            yv = self.solve(x)
            if yv is None:
                continue
            if best_lo is None or yv < best_lo[0]:
                best_lo = (yv, x)
            if best_hi is None or yv > best_hi[0]:
                best_hi = (yv, x)
        if best_lo is None:
            raise ValueError("the closure has no sign change across the branch at any sampled build")
        return self._refine(best_lo, -1), self._refine(best_hi, 1)

    def _refine(self, best: tuple[float, list[float]], sgn: int) -> tuple[float, list[float]]:
        """Coordinate search from the best sample, for interior extremes."""
        yv, x = best
        steps = [(v.hi - v.lo) / 8 for v in self.vars]
        for _ in range(40):
            improved = False
            for i, v in enumerate(self.vars):
                for d in (-steps[i], steps[i]):
                    t = list(x)
                    t[i] = min(float(v.hi), max(float(v.lo), t[i] + d))
                    yt = self.solve(t)
                    if yt is not None and sgn * yt > sgn * yv:
                        yv, x, improved = yt, t, True
            if not improved:
                steps = [s / 2 for s in steps]
                if max(steps) < 1e-3:
                    break
        return yv, x

    def integer_build(self, x: list[float], toward: str) -> list[int]:
        """Round a build to integer inputs inside the inner box, keeping the
        corner choice that pushes the closure furthest toward `toward`."""
        cands = []
        for v, xi in zip(self.vars, x):
            lo, hi = v.wbox
            cands.append(sorted({max(lo, min(hi, math.floor(xi))), max(lo, min(hi, math.ceil(xi)))}))
        best = None
        for p in itertools.product(*cands):
            yv = self.solve([float(t) for t in p])
            if yv is None:
                continue
            if best is None or (yv < best[0] if toward == "lo" else yv > best[0]):
                best = (yv, list(p))
        return best[1]

    def linearized(self) -> tuple[float, float]:
        """Implicit-function-theorem estimate about the box centre: the
        closure there, plus or minus sum |F_xi / F_y| * half-width. What a
        linearizing tool reports; not a bound."""
        x0 = [(v.lo + v.hi) / 2 for v in self.vars]
        y0 = self.solve(x0)
        pt = [Fraction(t) for t in x0] + [Fraction(y0)]
        fy = float(eval_exact(derivative(self.F, self.y), pt))
        spread = 0.0
        for i, v in enumerate(self.vars):
            g = float(eval_exact(derivative(self.F, i), pt)) / fy
            spread += abs(g) * (v.hi - v.lo) / 2
        return y0 - spread, y0 + spread

    # -- certificates --
    def _centred(self) -> tuple[Centred, Centred, Centred]:
        if "_cc" not in self.__dict__:
            n = len(self.box)
            self.__dict__["_cc"] = (Centred(Expr("neg", a=self.F), n), Centred(self.F, n),
                                    Centred(self.slope(), n + 1))
        return self.__dict__["_cc"]

    def find_band(self, lo: int, hi: int) -> tuple[Cert, Cert, Cert] | None:
        cneg, cpos, cslope = self._centred()
        cb = cneg.find(self.below_box(lo))
        if cb is None:
            return None
        ca = cpos.find(self.above_box(hi))
        if ca is None:
            return None
        cm = cslope.find(self.pair_box(lo, hi))
        if cm is None:
            return None
        return cb, ca, cm

    def check_band(self, lo: int, hi: int, c: tuple[Cert, Cert, Cert]) -> bool:
        """`Implicit.Loop.check`, exactly."""
        Ylo, Yhi = self.unknown.branch
        return (
            Ylo <= lo <= hi <= Yhi
            and avoids(self.F, self.y2)
            and self._centred()[0].check(self.below_box(lo), c[0])
            and self._centred()[1].check(self.above_box(hi), c[1])
            and self._centred()[2].check(self.pair_box(lo, hi), c[2])
        )

    def certify(self) -> dict[str, Any]:
        out: dict[str, Any] = {}
        (ylo, xlo), (yhi, xhi) = self.sample_extremes()
        lo, hi = math.floor(ylo), math.ceil(yhi)
        c = None
        for _ in range(8):
            c = self.find_band(lo, hi)
            if c is not None:
                break
            lo, hi = lo - 1, hi + 1
        out["band"] = (lo, hi, c)
        out["sampled"] = (ylo, yhi)
        wlo, whi = self.integer_build(xlo, "lo"), self.integer_build(xhi, "hi")
        # Tightest proved ends for the witness builds: the least v above which
        # F is positive at the low build, the greatest v below which it is
        # negative at the high build.
        vlo = next(v for v in range(lo, hi + 1) if eval_int(self.F, pset(wlo, self.y, v)) > 0)
        vhi = next(v for v in range(hi, lo - 1, -1) if eval_int(self.F, pset(whi, self.y, v)) < 0)
        out["witness"] = ((wlo, vlo), (whi, vhi))
        if self.window is not None:
            Wlo, Whi = self.window
            out["window_ok"] = c is not None and Wlo <= lo and hi <= Whi
            fail = None
            if not out["window_ok"] and c is not None:
                # A build whose closure is proved outside the window.
                if Wlo > lo and lo <= Wlo <= hi and eval_int(self.F, pset(wlo, self.y, Wlo)) > 0:
                    fail = ("lo", wlo, Wlo)
                elif Whi < hi and lo <= Whi <= hi and eval_int(self.F, pset(whi, self.y, Whi)) < 0:
                    fail = ("hi", whi, Whi)
            out["window_fail"] = fail
        self.certs = out
        return out

    def ok(self) -> bool:
        if not self.certs:
            self.certify()
        if self.certs["band"][2] is None:
            return False
        return self.window is None or self.certs["window_ok"]

    # -- display --
    def to_display(self, yv: float) -> float:
        if self.unknown.kind == "half_tan":
            return math.degrees(2 * math.atan(yv / self.unknown.scale))
        return yv / 1000.0

    def fmt(self, yv: float) -> str:
        if self.unknown.kind == "half_tan":
            return f"{self.to_display(yv):.4f} deg"
        return f"{self.to_display(yv):.4f} mm"


# ---------------------------------------------------------------------------
# Parsing
# ---------------------------------------------------------------------------


def is_implicit(data: dict[str, Any]) -> bool:
    return data.get("type") == "implicit_loop"


def _parse_var(v: dict[str, Any]) -> Var:
    kind = v.get("kind", "length")
    if kind == "length":
        nom = int(v["nominal"])
        lo, hi = nom + int(v["lowDev"]), nom + int(v["upDev"])
        if lo > hi:
            raise ValueError(f"var {v['name']}: inverted tolerance band")
        return Var(v["name"], v.get("label", v["name"]), lo, hi, Fraction(nom))
    if kind == "angle":
        scale = int(v["scale"])
        d_lo = float(v["nominal_deg"]) + float(v["lowDev_deg"])
        d_hi = float(v["nominal_deg"]) + float(v["upDev_deg"])
        (lo, hi), inner = half_tan_box(d_lo, d_hi, scale)
        nom = Fraction(round(scale * math.tan(math.radians(float(v["nominal_deg"])) / 2)))
        return Var(v["name"], v.get("label", v["name"]), lo, hi, nom, "half_tan", (d_lo, d_hi), scale, inner)
    raise ValueError(f"var {v['name']}: unknown kind {kind!r}")


def parse_implicit(data: dict[str, Any]) -> ImplicitLoop:
    vs = [_parse_var(v) for v in data["vars"]]
    names = {v.name: k for k, v in enumerate(vs)}
    u = data["unknown"]
    ukind = u.get("kind", "length")
    if ukind == "length":
        unk = Unknown(u["name"], u.get("label", u["name"]), "length", (int(u["branch"]["lo"]), int(u["branch"]["hi"])))
    elif ukind == "angle":
        scale = int(u["scale"])
        blo, bhi = float(u["branch_deg"]["lo"]), float(u["branch_deg"]["hi"])
        # The branch is an assumption about the assembly, not a tolerance, so
        # it is rounded inward: no claim is made about angles outside it.
        tl = math.ceil(scale * math.tan(math.radians(blo) / 2))
        th = math.floor(scale * math.tan(math.radians(bhi) / 2))
        unk = Unknown(u["name"], u.get("label", u["name"]), "half_tan", (tl, th), scale, (blo, bhi))
    else:
        raise ValueError(f"unknown: unknown kind {ukind!r}")
    if unk.name in names:
        raise ValueError("unknown shares a name with an input")
    names[unk.name] = len(vs)
    consts = {k: int(v) for k, v in data.get("constants", {}).items()}
    F = parse_expr(data["residual"], names, consts)
    L = ImplicitLoop(data.get("name", "implicit loop"), vs, unk, F, data["residual"], None)
    # Orient the residual so it increases with the unknown on the branch.
    x0 = [float(v.nominal) for v in vs]
    mid = (unk.branch[0] + unk.branch[1]) / 2
    if compile_float(derivative(F, L.y))(x0 + [mid]) < 0:
        L.F = Expr("neg", a=F)
        L.flipped = True
    w = data.get("window")
    if w is not None:
        if unk.kind == "half_tan":
            # Spec angles to tangent bounds, rounded inward so the proved
            # tangent band implies the angle band. tan(θ/2) increases.
            lo = math.ceil(unk.scale * math.tan(math.radians(float(w["lo_deg"])) / 2)) + 1
            hi = math.floor(unk.scale * math.tan(math.radians(float(w["hi_deg"])) / 2)) - 1
            L.window = (lo, hi)
            L.window_src = (float(w["lo_deg"]), float(w["hi_deg"]))
        else:
            L.window = (int(w["lo"]), int(w["hi"]))
            L.window_src = (float(w["lo"]), float(w["hi"]))
    return L


# ---------------------------------------------------------------------------
# Report
# ---------------------------------------------------------------------------


def report(L: ImplicitLoop) -> str:
    c = L.certs or L.certify()
    lo, hi, cert = c["band"]
    lines = [f"implicit loop: {L.name}", f"  closure       : {L.F_src} = 0"]
    for v in L.vars:
        if v.kind == "half_tan":
            lines.append(f"  {v.label:<14}: {v.deg[0]:g} to {v.deg[1]:g} deg, as {v.scale}*tan(theta/2) in [{v.lo}, {v.hi}]")
        else:
            lines.append(f"  {v.label:<14}: [{v.lo}, {v.hi}] um")
    u = L.unknown
    if u.kind == "half_tan":
        lines.append(f"  branch        : {u.branch_deg[0]:g} to {u.branch_deg[1]:g} deg, as {u.scale}*tan(theta/2) in [{u.branch[0]}, {u.branch[1]}]")
    else:
        lines.append(f"  branch        : [{u.branch[0]}, {u.branch[1]}] um")
    if cert is None:
        lines.append("  certified     : none found (the search gave up; this is not a FAIL of the design)")
        lines.append("  verdict       : FAIL")
        return "\n".join(lines)
    dl, dh = L.linearized()
    lines.append(f"  certified     : [{L.fmt(lo)}, {L.fmt(hi)}], one closure per build")
    lines.append(f"  linearized    : [{L.fmt(dl)}, {L.fmt(dh)}]  (estimate, not a bound)")
    (wlo, vlo), (whi, vhi) = c["witness"]
    lines.append(f"  attained      : low build closes below {L.fmt(vlo)}, high build above {L.fmt(vhi)}")
    leaves = sum(t.leaves() for t in cert)
    lines.append(f"  certificate   : {leaves} leaf boxes")
    if L.window is not None:
        if u.kind == "half_tan":
            lines.append(f"  window        : [{L.window_src[0]:g} deg, {L.window_src[1]:g} deg]")
        else:
            lines.append(f"  window        : [{L.fmt(L.window[0])}, {L.fmt(L.window[1])}]")
        lines.append(f"  verdict       : {'PASS' if c['window_ok'] else 'FAIL'}")
        if c.get("window_fail"):
            side, b, v = c["window_fail"]
            word = "below" if side == "lo" else "above"
            lines.append(f"  failing build : {b} closes {word} {L.fmt(v)}")
    else:
        lines.append("  verdict       : PASS")
    return "\n".join(lines)


# ---------------------------------------------------------------------------
# Lean codegen
# ---------------------------------------------------------------------------


CHUNK = 12  # leaves per kernel computation; keeps each check's memory small


def _chunks(c: Cert, path: tuple = ()) -> tuple[str, list[tuple[tuple, Cert]]]:
    """Split a tree into chunks of at most CHUNK leaves. Returns a skeleton
    (Lean, with `@k` holes for chunk names) and the chunks with their paths,
    each path a sequence of (variable, cut, side)."""
    if c.split is None or c.leaves() <= CHUNK:
        return "@", [(path, c)]
    i, m = c.split
    sl, cl = _chunks(c.l, path + ((i, m, "lower"),))
    sr, cr = _chunks(c.r, path + ((i, m, "upper"),))
    return f"(.split {i} ({m}) {sl} {sr})", cl + cr


def _box_expr(base: str, path: tuple) -> str:
    out = base
    for i, m, side in path:
        out = f"({side} {out} {i} ({m}))"
    return out


def _proof_tree(c: Cert, names: list[str]) -> str:
    """Combine chunk theorems with `checkPosC_split`, in skeleton order."""
    it = iter(names)

    def go(t: Cert) -> str:
        if t.split is None or t.leaves() <= CHUNK:
            return next(it)
        return f"(checkPosC_split {go(t.l)} {go(t.r)})"

    return go(c)


def _plist(p: list[int]) -> str:
    return "[" + ", ".join(str(x) for x in p) + "]"


def example_modules(examples: list[tuple[str, ImplicitLoop, str]], certs_ns: str = "ImplicitCerts",
                    ex_ns: str = "ImplicitExamples") -> tuple[str, str]:
    """Emit (ImplicitCerts.lean, ImplicitExamples.lean)."""
    certs = [
        "/-",
        f"# TolStack.{certs_ns}",
        "",
        "GENERATED by `python3 scripts/gen_implicit.py`; do not edit. Split trees for",
        "the Stage 1H worked examples. Split points are search hints, not claims: the",
        "checker accepts any tree under which every leaf passes, so these are free.",
        "-/",
        "import TolStack.Implicit",
        "",
        "namespace TolStack",
        f"namespace {certs_ns}",
        "",
        "open Interval Implicit",
        "",
    ]
    ex = [
        "/-",
        f"# TolStack.{ex_ns}",
        "",
        "GENERATED by `python3 scripts/gen_implicit.py` from `examples/*_implicit.json`;",
        "do not edit. Stage 1H worked examples: loops with no closed-form closure.",
        "",
        "For each loop: every closure on the branch lies in the band, a build has at",
        "most one closure there, and two integer in-tolerance builds put their",
        "closures within the stated distance of each end. All at every rational",
        "point. Angles are half-angle tangents scaled to integers, rounded by the",
        "Python bridge as in Stage 1F.",
        "-/",
        f"import TolStack.{certs_ns}",
        "",
        "namespace TolStack",
        f"namespace {ex_ns}",
        "",
        "open Interval Implicit Loop",
        "",
    ]
    for ident, L, doc in examples:
        c = L.certs or L.certify()
        lo, hi, cert = c["band"]
        assert cert is not None, ident
        assert L.check_band(lo, hi, cert), ident
        (wlo, vlo), (whi, vhi) = c["witness"]
        y = L.y
        parts = {}
        for part, tree in (("below", cert[0]), ("above", cert[1]), ("mono", cert[2])):
            skel, chunks = _chunks(tree)
            cname = f"{ident}{part.capitalize()}"
            names = []
            for k, (_, sub) in enumerate(chunks):
                certs.append(f"def {cname}_{k} : Cert :=\n  {cert_to_lean(sub)}\n")
                names.append(f"{cname}_{k}")
            it = iter(names)
            body = "".join(next(it) if ch == "@" else ch for ch in skel)
            certs.append(f"def {cname} : Cert :=\n  {body}\n")
            parts[part] = (cname, chunks)
        certs.append(f"def {ident}Band : Cert3 := ⟨{ident}Below, {ident}Above, {ident}Mono⟩\n")
        names = ", ".join(v.name for v in L.vars)
        ex += [
            f"/-- {doc} -/",
            f"def {ident} : Loop :=",
            f"  ⟨{expr_to_lean(L.F)},",
            f"   {box_to_lean(L.box)},",
            f"   {y}⟩",
            "",
            f"/-- In-range builds for `{ident}` (inputs {names}): angle boxes rounded inward. -/",
            f"def {ident}Inner : Box := {box_to_lean(L.xinner)}",
            "",
            f"/-- The in-range builds are builds of the proved box. -/",
            f"theorem {ident}_inner_sub : boxSub {ident}Inner {ident}.bx = true := by decide",
            "",
        ]
        for part, expr, base in (("below", f"(.neg {ident}.F)", f"({ident}.belowBox ({lo}))"),
                                 ("above", f"{ident}.F", f"({ident}.aboveBox ({hi}))"),
                                 ("mono", f"{ident}.slope", f"({ident}.pairBox ({lo}) ({hi}))")):
            cname, chunks = parts[part]
            tree = cert[("below", "above", "mono").index(part)]
            names = []
            for k, (path, _) in enumerate(chunks):
                tname = f"{ident}_{part}_{k}"
                names.append(tname)
                ex += [
                    f"private theorem {tname} : checkPosC {expr}",
                    f"    {_box_expr(base, path)}",
                    f"    {certs_ns}.{cname}_{k} = true := by decide +kernel",
                    "",
                ]
            ex += [
                f"private theorem {ident}_{part} : checkPosC {expr} {base} {certs_ns}.{cname} = true :=",
                f"  {_proof_tree(tree, names)}",
                "",
            ]
        ex += [
            f"/-- The band certificate, its trees checked in pieces. -/",
            f"theorem {ident}_facts : {ident}.Facts ({lo}) ({hi}) :=",
            f"  facts_of_parts (by decide) {ident}_below {ident}_above {ident}_mono",
            "",
            f"/-- **Every closure lies in the band**, at every rational point of the box. -/",
            f"theorem {ident}_band {{q : Int}} {{n : List Int}} (h : {ident}.Closes q n) :",
            f"    q * ({lo}) < pget n {y} ∧ pget n {y} < q * ({hi}) :=",
            f"  closure_mem_band {ident}_facts h",
            "",
            f"/-- **One closure per build** on the branch. -/",
            f"theorem {ident}_unique {{q : Int}} {{n₁ n₂ : List Int}} (h₁ : {ident}.Closes q n₁)",
            f"    (h₂ : {ident}.Closes q n₂) (hx : ∀ k, k ≠ {y} → pget n₁ k = pget n₂ k) :",
            f"    pget n₁ {y} = pget n₂ {y} :=",
            f"  closure_unique {ident}_facts h₁ h₂ hx",
            "",
            f"/-- An in-range build at the low end. -/",
            f"def {ident}LoBuild : List Int := {_plist(wlo)}",
            "",
            f"/-- An in-range build at the high end. -/",
            f"def {ident}HiBuild : List Int := {_plist(whi)}",
            "",
            f"theorem {ident}_lo_build : inputsIn {ident}Inner {ident}LoBuild = true ∧",
            f"    0 < {ident}.F.eval (pset {ident}LoBuild {y} ({vlo})) := by decide +kernel",
            "",
            f"theorem {ident}_hi_build : inputsIn {ident}Inner {ident}HiBuild = true ∧",
            f"    {ident}.F.eval (pset {ident}HiBuild {y} ({vhi})) < 0 := by decide +kernel",
            "",
            f"/-- **The low end is attained**: the low build closes inside `({lo}, {vlo})`. -/",
            f"theorem {ident}_lo_attained {{q : Int}} {{n : List Int}} (h : {ident}.Closes q n)",
            f"    (hx : ∀ k, k ≠ {y} → pget n k = q * pget {ident}LoBuild k) : pget n {y} < q * ({vlo}) :=",
            f"  closure_lt {ident}_facts (by decide) {ident}_lo_build.2 h hx",
            "",
            f"/-- **The high end is attained**: the high build closes inside `({vhi}, {hi})`. -/",
            f"theorem {ident}_hi_attained {{q : Int}} {{n : List Int}} (h : {ident}.Closes q n)",
            f"    (hx : ∀ k, k ≠ {y} → pget n k = q * pget {ident}HiBuild k) : q * ({vhi}) < pget n {y} :=",
            f"  closure_gt {ident}_facts (by decide) {ident}_hi_build.2 h hx",
            "",
        ]
        # Where the linearized estimate misses a proved closure, say so in Lean.
        dl, dh = L.linearized()
        mlo, mhi = math.floor(dl), math.ceil(dh)
        if mhi < vhi and lo <= mhi:
            ex += [
                f"/-- **The linearized estimate misses the top of the band.** A linearized stack",
                f"puts the high end at {L.fmt(dh)} (at most `{mhi}` in tangent units); the high build closes above it. -/",
                f"theorem {ident}_linearized_misses_hi {{q : Int}} {{n : List Int}} (h : {ident}.Closes q n)",
                f"    (hx : ∀ k, k ≠ {y} → pget n k = q * pget {ident}HiBuild k) : q * ({mhi}) < pget n {y} :=",
                f"  closure_gt {ident}_facts (by decide) (by decide +kernel) h hx",
                "",
            ]
        if mlo > vlo and mlo <= hi:
            ex += [
                f"/-- **The linearized estimate misses the bottom of the band.** A linearized stack",
                f"puts the low end at {L.fmt(dl)} (at least `{mlo}` in tangent units); the low build closes below it. -/",
                f"theorem {ident}_linearized_misses_lo {{q : Int}} {{n : List Int}} (h : {ident}.Closes q n)",
                f"    (hx : ∀ k, k ≠ {y} → pget n k = q * pget {ident}LoBuild k) : pget n {y} < q * ({mlo}) :=",
                f"  closure_lt {ident}_facts (by decide) (by decide +kernel) h hx",
                "",
            ]
        if L.window is not None:
            Wlo, Whi = L.window
            if c["window_ok"]:
                ex += [
                    f"/-- **The design window is met** by every closure. -/",
                    f"theorem {ident}_window {{q : Int}} {{n : List Int}} (h : {ident}.Closes q n) :",
                    f"    q * ({Wlo}) < pget n {y} ∧ pget n {y} < q * ({Whi}) :=",
                    f"  closure_mem_window {ident}_facts (by decide) (by decide) h",
                    "",
                ]
            else:
                side, b, v = c["window_fail"]
                bname = f"{ident}LoBuild" if side == "lo" else f"{ident}HiBuild"
                if side == "lo":
                    ex += [
                        f"/-- **The design window is not met**: the low build closes below it. -/",
                        f"theorem {ident}_window_fails {{q : Int}} {{n : List Int}} (h : {ident}.Closes q n)",
                        f"    (hx : ∀ k, k ≠ {y} → pget n k = q * pget {bname} k) : pget n {y} < q * ({Wlo}) :=",
                        f"  closure_lt {ident}_facts (by decide) (by decide +kernel) h hx",
                        "",
                    ]
                else:
                    ex += [
                        f"/-- **The design window is not met**: the high build closes above it. -/",
                        f"theorem {ident}_window_fails {{q : Int}} {{n : List Int}} (h : {ident}.Closes q n)",
                        f"    (hx : ∀ k, k ≠ {y} → pget n k = q * pget {bname} k) : q * ({Whi}) < pget n {y} :=",
                        f"  closure_gt {ident}_facts (by decide) (by decide +kernel) h hx",
                        "",
                    ]
    certs += [f"end {certs_ns}", "end TolStack", ""]
    ex += [f"end {ex_ns}", "end TolStack", ""]
    return "\n".join(certs), "\n".join(ex)


def implicit_to_lean(L: ImplicitLoop, ident: str = "loop") -> str:
    """One self-contained Lean module for a user's loop, for `--lean`."""
    certs, ex = example_modules([(ident, L, L.name)], "GeneratedImplicitCerts", "GeneratedImplicit")
    body = ex.split("import TolStack.GeneratedImplicitCerts", 1)[1].lstrip()
    return certs.rstrip() + "\n\n" + body
