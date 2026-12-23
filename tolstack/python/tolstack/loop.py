"""Stage 1F: 2D vector loops with angles, certified by interval splitting.

A vector loop whose closure involves an angle is nonlinear in its inputs. Once
each angle is written through its half-angle tangent, `t = tan(theta / 2)`, so
that `cos(theta) = (1 - t^2) / (1 + t^2)` and `sin(theta) = 2t / (1 + t^2)`,
the closed-form output is a ratio of polynomials, `num / den`.

This module is the untrusted half. It parses the loop, computes the output's
range numerically, picks bounds, and searches for a split tree under which
interval evaluation proves each bound on every leaf. The trusted half is
`TolStack/Interval.lean` and `TolStack/Loop.lean`, which re-check the tree.
Nothing this file computes is believed by Lean except through that check.

Integer arithmetic here mirrors the Lean definitions exactly (`ieval` is
`Expr.ieval`), so a tree this module accepts is one the kernel accepts.

The one step Lean does not see is turning an angle tolerance in degrees into a
box for its half-angle tangent. That needs `tan`, so it is done here, rounded
outward, and the report prints the box so it can be checked with a calculator.
"""

from __future__ import annotations

import ast
import math
from dataclasses import dataclass, field
from fractions import Fraction
from typing import Any, Iterable

# ---------------------------------------------------------------------------
# Expressions, mirroring TolStack.Interval.Expr
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class Expr:
    op: str  # const | var | add | neg | mul
    c: int = 0
    i: int = 0
    a: "Expr | None" = None
    b: "Expr | None" = None

    def __add__(self, o: "Expr | int") -> "Expr":
        return Expr("add", a=self, b=lift(o))

    def __radd__(self, o: int) -> "Expr":
        return Expr("add", a=lift(o), b=self)

    def __neg__(self) -> "Expr":
        return Expr("neg", a=self)

    def __sub__(self, o: "Expr | int") -> "Expr":
        return Expr("add", a=self, b=Expr("neg", a=lift(o)))

    def __rsub__(self, o: int) -> "Expr":
        return Expr("add", a=lift(o), b=Expr("neg", a=self))

    def __mul__(self, o: "Expr | int") -> "Expr":
        return Expr("mul", a=self, b=lift(o))

    def __rmul__(self, o: int) -> "Expr":
        return Expr("mul", a=lift(o), b=self)


def const(c: int) -> Expr:
    return Expr("const", c=int(c))


def var(i: int) -> Expr:
    return Expr("var", i=i)


def lift(x: "Expr | int") -> Expr:
    return x if isinstance(x, Expr) else const(x)


def sub(a: Expr, b: Expr) -> Expr:
    """Same shape as Lean's `Expr.sub`."""
    return Expr("add", a=a, b=Expr("neg", a=b))


def deg(e: Expr) -> int:
    if e.op == "const":
        return 0
    if e.op == "var":
        return 1
    if e.op == "add":
        return max(deg(e.a), deg(e.b))
    if e.op == "neg":
        return deg(e.a)
    return deg(e.a) + deg(e.b)


def eval_exact(e: Expr, x: list[Fraction]) -> Fraction:
    if e.op == "const":
        return Fraction(e.c)
    if e.op == "var":
        return x[e.i] if e.i < len(x) else Fraction(0)
    if e.op == "add":
        return eval_exact(e.a, x) + eval_exact(e.b, x)
    if e.op == "neg":
        return -eval_exact(e.a, x)
    return eval_exact(e.a, x) * eval_exact(e.b, x)


def eval_s(e: Expr, q: int, n: list[int]) -> int:
    """`Expr.evalS`: q ** deg(e) * e(n / q), in integers."""
    if e.op == "const":
        return e.c
    if e.op == "var":
        return n[e.i] if e.i < len(n) else 0
    if e.op == "add":
        d = max(deg(e.a), deg(e.b))
        return q ** (d - deg(e.a)) * eval_s(e.a, q, n) + q ** (d - deg(e.b)) * eval_s(e.b, q, n)
    if e.op == "neg":
        return -eval_s(e.a, q, n)
    return eval_s(e.a, q, n) * eval_s(e.b, q, n)


def derivative(e: Expr, i: int) -> Expr:
    """Symbolic partial derivative, used only for the linearized estimate."""
    if e.op in ("const",):
        return const(0)
    if e.op == "var":
        return const(1 if e.i == i else 0)
    if e.op == "add":
        return derivative(e.a, i) + derivative(e.b, i)
    if e.op == "neg":
        return -derivative(e.a, i)
    return derivative(e.a, i) * e.b + e.a * derivative(e.b, i)


Box = list[tuple[int, int]]


def ieval(e: Expr, box: Box) -> tuple[int, int]:
    """`Expr.ieval`, exactly."""
    if e.op == "const":
        return (e.c, e.c)
    if e.op == "var":
        return box[e.i] if e.i < len(box) else (0, 0)
    if e.op == "add":
        a, b = ieval(e.a, box), ieval(e.b, box)
        return (a[0] + b[0], a[1] + b[1])
    if e.op == "neg":
        a = ieval(e.a, box)
        return (-a[1], -a[0])
    a, b = ieval(e.a, box), ieval(e.b, box)
    cs = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return (min(cs), max(cs))


# ---------------------------------------------------------------------------
# Certificates, mirroring TolStack.Interval.Cert
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class Cert:
    split: tuple[int, int] | None = None  # (variable, cut point)
    l: "Cert | None" = None
    r: "Cert | None" = None

    def leaves(self) -> int:
        return 1 if self.split is None else self.l.leaves() + self.r.leaves()


LEAF = Cert()


def _halves(box: Box, i: int, m: int) -> tuple[Box, Box]:
    lo, hi = box[i]
    lb, ub = list(box), list(box)
    lb[i] = (lo, m)
    ub[i] = (m, hi)
    return lb, ub


def check(e: Expr, box: Box, c: Cert, strict: bool = False) -> bool:
    """`Interval.check` (or `checkPos` when strict), exactly."""
    if c.split is None:
        lo = ieval(e, box)[0]
        return lo > 0 if strict else lo >= 0
    i, m = c.split
    lb, ub = _halves(box, i, m) if i < len(box) else (box, box)
    return check(e, lb, c.l, strict) and check(e, ub, c.r, strict)


def _center(box: Box) -> list[Fraction]:
    return [Fraction(lo + hi, 2) for lo, hi in box]


def find_cert(e: Expr, box: Box, strict: bool = False, max_leaves: int = 4096) -> Cert | None:
    """Search for a split tree. Splits the variable whose halving most raises
    the worse child's interval lower bound; gives up if a box centre is already
    negative (the bound is false there) or the tree grows past `max_leaves`.
    """
    budget = [max_leaves]

    def ok(lo: int) -> bool:
        return lo > 0 if strict else lo >= 0

    def go(bx: Box, depth: int) -> Cert | None:
        lo = ieval(e, bx)[0]
        if ok(lo):
            return LEAF
        v = eval_exact(e, _center(bx))
        if (v <= 0) if strict else (v < 0):
            return None
        if depth > 60 or budget[0] <= 0:
            return None
        best = None
        for i, (a, b) in enumerate(bx):
            if b - a < 1:
                continue
            m = (a + b) // 2
            lb, ub = _halves(bx, i, m)
            score = min(ieval(e, lb)[0], ieval(e, ub)[0])
            if best is None or score > best[0]:
                best = (score, i, m)
        if best is None:
            return None
        _, i, m = best
        lb, ub = _halves(bx, i, m)
        budget[0] -= 1
        cl = go(lb, depth + 1)
        if cl is None:
            return None
        cr = go(ub, depth + 1)
        if cr is None:
            return None
        return Cert((i, m), cl, cr)

    return go(box, 0)


# ---------------------------------------------------------------------------
# Loops
# ---------------------------------------------------------------------------


@dataclass
class Var:
    name: str
    label: str
    lo: int
    hi: int
    nominal: Fraction
    kind: str = "length"  # length | half_tan
    deg: tuple[float, float] | None = None  # angle tolerance, for half_tan
    scale: int = 1
    inner: tuple[int, int] | None = None  # in-range integer box, for witnesses

    @property
    def wbox(self) -> tuple[int, int]:
        return self.inner if self.inner is not None else (self.lo, self.hi)


@dataclass
class Loop:
    name: str
    vars: list[Var]
    num: Expr
    den: Expr
    num_src: str
    den_src: str
    window: tuple[Fraction, Fraction]
    display: str = "um"  # um | acos_deg
    resolution: Fraction = Fraction(1)
    certs: dict[str, Any] = field(default_factory=dict)
    window_deg: tuple[float, float] | None = None

    @property
    def box(self) -> Box:
        return [(v.lo, v.hi) for v in self.vars]

    def value(self, x: list[Fraction]) -> Fraction:
        return eval_exact(self.num, x) / eval_exact(self.den, x)

    def nominal_point(self) -> list[Fraction]:
        return [v.nominal for v in self.vars]

    # -- the bounds as cleared-denominator expressions, as in TolStack.Loop --
    @staticmethod
    def frac(f: Fraction) -> tuple[int, int]:
        return f.numerator, f.denominator

    def ge_expr(self, b: Fraction) -> Expr:
        bn, bd = self.frac(b)
        return sub(const(bd) * self.num, const(bn) * self.den)

    def le_expr(self, b: Fraction) -> Expr:
        bn, bd = self.frac(b)
        return sub(const(bn) * self.den, const(bd) * self.num)

    # -- numerics (untrusted) --
    def sample_extremes(self, per_axis: int = 9) -> tuple[tuple[Fraction, list[Fraction]], tuple[Fraction, list[Fraction]]]:
        """Least and greatest value over a grid including every corner, refined
        by coordinate search. Used only to choose bounds and witnesses."""
        grids = []
        for v in self.vars:
            pts = {Fraction(v.lo), Fraction(v.hi)}
            for k in range(per_axis):
                pts.add(Fraction(v.lo) + Fraction(v.hi - v.lo) * k / (per_axis - 1))
            grids.append(sorted(pts))
        best_lo = best_hi = None

        def visit(idx: int, cur: list[Fraction]):
            nonlocal best_lo, best_hi
            if idx == len(grids):
                y = self.value(cur)
                if best_lo is None or y < best_lo[0]:
                    best_lo = (y, list(cur))
                if best_hi is None or y > best_hi[0]:
                    best_hi = (y, list(cur))
                return
            for g in grids[idx]:
                cur.append(g)
                visit(idx + 1, cur)
                cur.pop()

        visit(0, [])
        return best_lo, best_hi

    def integer_witness(self, x: list[Fraction], toward: str) -> list[int]:
        """Round a point to integer coordinates inside the box, keeping the
        side (corner-seeking) that makes the value most extreme."""
        out = []
        for v, xi in zip(self.vars, x):
            lo, hi = v.wbox
            cands = {max(lo, min(hi, math.floor(xi))), max(lo, min(hi, math.ceil(xi)))}
            out.append(sorted(cands))
        best = None
        import itertools

        for p in itertools.product(*out):
            y = self.value([Fraction(t) for t in p])
            if best is None or (y < best[0] if toward == "lo" else y > best[0]):
                best = (y, list(p))
        return best[1]

    def linearized(self) -> tuple[Fraction, Fraction]:
        """The direct linearization (DLM) worst case: nominal value plus or
        minus the sum of |partial derivative| times half-band, about the box
        centre. This is what linearizing tools report; it is not a bound."""
        x0 = [Fraction(v.lo + v.hi, 2) for v in self.vars]
        n0, d0 = eval_exact(self.num, x0), eval_exact(self.den, x0)
        y0 = n0 / d0
        spread = Fraction(0)
        for i, v in enumerate(self.vars):
            dn = eval_exact(derivative(self.num, i), x0)
            dd = eval_exact(derivative(self.den, i), x0)
            g = (dn * d0 - n0 * dd) / (d0 * d0)
            spread += abs(g) * Fraction(v.hi - v.lo, 2)
        return y0 - spread, y0 + spread

    def certify(self) -> dict[str, Any]:
        """Find certificates for: den > 0, the design window, and the tight
        enclosure at `resolution`. Returns a dict of results."""
        out: dict[str, Any] = {}
        cden = find_cert(self.den, self.box, strict=True)
        out["den"] = cden
        (ylo, xlo), (yhi, xhi) = self.sample_extremes()
        r = self.resolution
        # Tight enclosure, rounded outward to the resolution grid.
        tlo = (ylo / r).__floor__() * r
        thi = -((-yhi / r).__floor__()) * r
        clo = chi = None
        for _ in range(6):
            clo = find_cert(self.ge_expr(tlo), self.box)
            if clo is not None:
                break
            tlo -= r
        for _ in range(6):
            chi = find_cert(self.le_expr(thi), self.box)
            if chi is not None:
                break
            thi += r
        out["tight"] = (tlo, thi, clo, chi)
        wlo, whi = self.integer_witness(xlo, "lo"), self.integer_witness(xhi, "hi")
        out["witness"] = (wlo, whi)
        lo, hi = self.window
        wl = find_cert(self.ge_expr(lo), self.box)
        wh = find_cert(self.le_expr(hi), self.box)
        out["window"] = (wl, wh)
        out["sampled"] = (ylo, yhi)
        self.certs = out
        return out

    def ok(self) -> bool:
        if not self.certs:
            self.certify()
        wl, wh = self.certs["window"]
        return self.certs["den"] is not None and wl is not None and wh is not None


# ---------------------------------------------------------------------------
# Parsing
# ---------------------------------------------------------------------------


def parse_expr(src: str, names: dict[str, int], consts: dict[str, int]) -> Expr:
    """Parse `+ - *`, integer literals, parentheses, `x**k` for small k, and
    variable or constant names. Anything else is rejected."""
    tree = ast.parse(src, mode="eval")

    def go(n: ast.AST) -> Expr:
        if isinstance(n, ast.Expression):
            return go(n.body)
        if isinstance(n, ast.Constant) and isinstance(n.value, int) and not isinstance(n.value, bool):
            return const(n.value)
        if isinstance(n, ast.Name):
            if n.id in names:
                return var(names[n.id])
            if n.id in consts:
                return const(consts[n.id])
            raise ValueError(f"unknown name {n.id!r}")
        if isinstance(n, ast.UnaryOp) and isinstance(n.op, ast.USub):
            return -go(n.operand)
        if isinstance(n, ast.BinOp):
            if isinstance(n.op, ast.Add):
                return go(n.left) + go(n.right)
            if isinstance(n.op, ast.Sub):
                return go(n.left) - go(n.right)
            if isinstance(n.op, ast.Mult):
                return go(n.left) * go(n.right)
            if isinstance(n.op, ast.Pow) and isinstance(n.right, ast.Constant) and n.right.value in (2, 3, 4):
                base = go(n.left)
                out = base
                for _ in range(n.right.value - 1):
                    out = out * base
                return out
        raise ValueError(f"unsupported expression: {ast.dump(n)}")

    return go(tree)


def half_tan_box(deg_lo: float, deg_hi: float, scale: int) -> tuple[tuple[int, int], tuple[int, int]]:
    """Integer boxes for `scale * tan(theta / 2)` over [deg_lo, deg_hi].

    The outer box is rounded outward and then widened by one unit to absorb
    floating-point error, so it contains every angle in the range: the bounds
    are proved over it. The inner box is rounded inward and narrowed by one
    unit, so every point of it is an angle inside the range: witnesses are
    taken from it.
    """
    tl = scale * math.tan(math.radians(deg_lo) / 2)
    th = scale * math.tan(math.radians(deg_hi) / 2)
    outer = (math.floor(tl) - 1, math.ceil(th) + 1)
    inner = (math.ceil(tl) + 1, math.floor(th) - 1)
    return outer, inner


def is_loop(data: dict[str, Any]) -> bool:
    return data.get("type") == "vector_loop"


def parse_loop(data: dict[str, Any]) -> Loop:
    vs: list[Var] = []
    names: dict[str, int] = {}
    consts: dict[str, int] = {k: int(v) for k, v in data.get("constants", {}).items()}
    for k, v in enumerate(data["vars"]):
        kind = v.get("kind", "length")
        if kind == "length":
            nom = int(v["nominal"])
            lo, hi = nom + int(v["lowDev"]), nom + int(v["upDev"])
            if lo > hi:
                raise ValueError(f"var {v['name']}: inverted tolerance band")
            vs.append(Var(v["name"], v.get("label", v["name"]), lo, hi, Fraction(nom)))
        elif kind == "angle":
            scale = int(v["scale"])
            d_lo = float(v["nominal_deg"]) + float(v["lowDev_deg"])
            d_hi = float(v["nominal_deg"]) + float(v["upDev_deg"])
            (lo, hi), inner = half_tan_box(d_lo, d_hi, scale)
            nom = Fraction(round(scale * math.tan(math.radians(float(v["nominal_deg"])) / 2)))
            vs.append(Var(v["name"], v.get("label", v["name"]), lo, hi, nom, "half_tan", (d_lo, d_hi), scale, inner))
        else:
            raise ValueError(f"var {v['name']}: unknown kind {kind!r}")
        names[v["name"]] = k
    out = data["output"]
    num = parse_expr(out["num"], names, consts)
    den = parse_expr(out["den"], names, consts)
    w = data.get("window")
    res = Fraction(str(data.get("resolution", 1)))
    if "window_deg" in data:
        # Spec angles become cosine bounds, rounded inward so the proved cosine
        # band implies the angle band. cos is decreasing on [0, 180].
        wd = data["window_deg"]
        clo = math.cos(math.radians(float(wd["hi"])))
        chi = math.cos(math.radians(float(wd["lo"])))
        w = {"lo": Fraction(math.ceil(clo / res)) * res + res, "hi": Fraction(math.floor(chi / res)) * res - res}
    return Loop(
        name=data.get("name", "loop"),
        vars=vs,
        num=num,
        den=den,
        num_src=out["num"],
        den_src=out["den"],
        window=(Fraction(str(w["lo"])), Fraction(str(w["hi"]))),
        display=data.get("display", "um"),
        resolution=res,
        window_deg=(float(data["window_deg"]["lo"]), float(data["window_deg"]["hi"])) if "window_deg" in data else None,
    )


# ---------------------------------------------------------------------------
# Report
# ---------------------------------------------------------------------------


def _fmt(loop: Loop, y: Fraction) -> str:
    if loop.display == "acos_deg":
        c = max(-1.0, min(1.0, float(y)))
        return f"{float(y):.7f} (angle {math.degrees(math.acos(c)):.4f} deg)"
    return f"{float(y) / 1000:.4f} mm"


def report(loop: Loop) -> str:
    c = loop.certs or loop.certify()
    lines = [f"vector loop: {loop.name}", f"  output        : ({loop.num_src}) / ({loop.den_src})"]
    for v in loop.vars:
        if v.kind == "half_tan":
            lines.append(
                f"  {v.label:<14}: {v.deg[0]:g} to {v.deg[1]:g} deg, as {v.scale}*tan(theta/2) in [{v.lo}, {v.hi}]"
            )
        else:
            lines.append(f"  {v.label:<14}: [{v.lo}, {v.hi}] um")
    tlo, thi, clo, chi = c["tight"]
    dl, dh = loop.linearized()
    lines.append(f"  certified     : [{_fmt(loop, tlo)}, {_fmt(loop, thi)}]")
    lines.append(f"  linearized    : [{_fmt(loop, dl)}, {_fmt(loop, dh)}]  (estimate, not a bound)")
    wl, wh = c["window"]
    lines.append(f"  window        : [{_fmt(loop, loop.window[0])}, {_fmt(loop, loop.window[1])}]")
    leaves = sum(x.leaves() for x in (c["den"], clo, chi) if x is not None)
    lines.append(f"  certificate   : {leaves} leaf boxes")
    ok = c["den"] is not None and wl is not None and wh is not None
    lines.append(f"  verdict       : {'PASS' if ok else 'FAIL'}")
    if not ok:
        wlo, whi = c["witness"]
        if wl is None:
            lines.append(f"  low build     : {wlo} -> {_fmt(loop, loop.value([Fraction(t) for t in wlo]))}")
        if wh is None:
            lines.append(f"  high build    : {whi} -> {_fmt(loop, loop.value([Fraction(t) for t in whi]))}")
    return "\n".join(lines)


# ---------------------------------------------------------------------------
# Lean codegen
# ---------------------------------------------------------------------------


def expr_to_lean(e: Expr) -> str:
    if e.op == "const":
        return f"(.const ({e.c}))"
    if e.op == "var":
        return f"(.var {e.i})"
    if e.op == "add":
        return f"(.add {expr_to_lean(e.a)} {expr_to_lean(e.b)})"
    if e.op == "neg":
        return f"(.neg {expr_to_lean(e.a)})"
    return f"(.mul {expr_to_lean(e.a)} {expr_to_lean(e.b)})"


def cert_to_lean(c: Cert) -> str:
    if c.split is None:
        return ".leaf"
    i, m = c.split
    return f"(.split {i} ({m}) {cert_to_lean(c.l)} {cert_to_lean(c.r)})"


def box_to_lean(box: Box) -> str:
    return "[" + ", ".join(f"⟨{lo}, {hi}⟩" for lo, hi in box) + "]"


# ---------------------------------------------------------------------------
# Lean modules for the worked examples
# ---------------------------------------------------------------------------


def _q(f: Fraction, den: int | None = None) -> tuple[int, int]:
    """A bound as (numerator, denominator), on the resolution grid if given."""
    if den is not None and (f * den).denominator == 1:
        return int(f * den), den
    return f.numerator, f.denominator


def _cert3(den: Cert, lo: Cert, hi: Cert) -> str:
    return f"⟨{cert_to_lean(den)},\n    {cert_to_lean(lo)},\n    {cert_to_lean(hi)}⟩"


def _plist(p: list[int]) -> str:
    return "[" + ", ".join(str(x) for x in p) + "]"


def example_modules(examples: list[tuple[str, Loop, str]], certs_ns: str = "LoopCerts",
                    ex_ns: str = "LoopExamples") -> tuple[str, str]:
    """Emit (LoopCerts.lean, LoopExamples.lean) for `(ident, loop, doc)` triples.

    The certificate trees go in their own module: their split points are
    untrusted search hints, so any value that still checks is as good as any
    other, and mutation testing has nothing to pin there. Every constant in
    the examples module is a claim.
    """
    certs = [
        "/-",
        "# TolStack.LoopCerts",
        "",
        "GENERATED by `python3 scripts/gen_loops.py`; do not edit. Split trees for the",
        "Stage 1F worked examples. Split points are search hints, not claims: the",
        "checker accepts any tree under which every leaf passes, so these are free.",
        "-/",
        "import TolStack.Loop",
        "",
        "namespace TolStack",
        f"namespace {certs_ns}",
        "",
        "open Interval Loop",
        "",
    ]
    ex = [
        "/-",
        "# TolStack.LoopExamples",
        "",
        "GENERATED by `python3 scripts/gen_loops.py` from `examples/*_loop.json` and",
        "`examples/tilt_post.json`; do not edit. Stage 1F worked examples.",
        "",
        "Every band below is proved at every rational point of its tolerance box,",
        "and each end is shown attained, to the stated resolution, by an integer",
        "in-tolerance build. Angles are half-angle tangents scaled to integers; the",
        "boxes for them were rounded outward from the degree tolerance, and the",
        "witness boxes inward, by the Python bridge (the one step that needs `tan`).",
        "-/",
        "import TolStack.LoopCerts",
        "",
        "namespace TolStack",
        f"namespace {ex_ns}",
        "",
        "open Interval Loop Ratio",
        "",
    ]
    for ident, L, doc in examples:
        c = L.certs or L.certify()
        D = (1 / L.resolution)
        assert D.denominator == 1
        D = int(D)
        tlo, thi, clo, chi = c["tight"]
        assert c["den"] is not None and clo is not None and chi is not None, ident
        ln, ld = _q(tlo, D)
        hn, hd = _q(thi, D)
        certs.append(f"def {ident}Band : Ratio.Cert3 :=\n  {_cert3(c['den'], clo, chi)}\n")
        wl_, wh_ = c["window"]
        if wl_ is not None and wh_ is not None:
            certs.append(f"def {ident}Window : Ratio.Cert3 :=\n  {_cert3(c['den'], wl_, wh_)}\n")
        wlo, whi = c["witness"]
        inner = [v.wbox for v in L.vars]
        ex += [
            f"/-- {doc} -/",
            f"def {ident} : Ratio :=",
            f"  ⟨{expr_to_lean(L.num)},",
            f"   {expr_to_lean(L.den)}⟩",
            "",
            f"/-- Tolerance box for `{ident}` (variables: {', '.join(v.name for v in L.vars)}). -/",
            f"def {ident}Box : Box := {box_to_lean(L.box)}",
            "",
            f"/-- In-range builds for `{ident}`: angle boxes rounded inward. -/",
            f"def {ident}Inner : Box := {box_to_lean(inner)}",
            "",
            f"/-- **Certified band** for `{ident}`, at every rational point of the box. -/",
            f"theorem {ident}_band : {ident}.Within {ident}Box ({ln}) {ld} ({hn}) {hd} :=",
            f"  within_of_check (c := {certs_ns}.{ident}Band) (by decide)",
            "",
            f"/-- An in-range build at the low end of the band. -/",
            f"def {ident}LoBuild : List Int := {_plist(wlo)}",
            "",
            f"/-- An in-range build at the high end of the band. -/",
            f"def {ident}HiBuild : List Int := {_plist(whi)}",
            "",
            f"/-- The low end is attained to within one resolution step by an in-range build. -/",
            f"theorem {ident}_lo_attained :",
            f"    InBoxInt {ident}Inner {ident}LoBuild = true ∧",
            f"    {ident}.num.eval {ident}LoBuild * {ld} < ({ln} + 1) * {ident}.den.eval {ident}LoBuild := by",
            "  decide",
            "",
            f"/-- The high end is attained to within one resolution step by an in-range build. -/",
            f"theorem {ident}_hi_attained :",
            f"    InBoxInt {ident}Inner {ident}HiBuild = true ∧",
            f"    ({hn} - 1) * {ident}.den.eval {ident}HiBuild < {hd} * {ident}.num.eval {ident}HiBuild := by",
            "  decide",
            "",
            f"/-- The in-range builds are builds of the proved box. -/",
            f"theorem {ident}_inner_sub : ∀ n, InBoxInt {ident}Inner n = true → InBoxInt {ident}Box n = true := by",
            "  intro n h",
            "  simp only [InBoxInt, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h ⊢",
            "  intro i hi",
            f"  have := h i (by simp [{ident}Inner, {ident}Box] at hi ⊢; omega)",
            f"  rcases i with _ | _ | _ | i <;> simp_all [bget, {ident}Inner, {ident}Box] <;> omega",
            "",
        ]
        wn, wd = _q(L.window[0])
        vn, vd = _q(L.window[1])
        if wl_ is not None and wh_ is not None:
            ex += [
                f"/-- **The design window is met** by every build. -/",
                f"theorem {ident}_window : {ident}.Within {ident}Box ({wn}) {wd} ({vn}) {vd} :=",
                f"  within_of_check (c := {certs_ns}.{ident}Window) (by decide)",
                "",
            ]
        else:
            w = f"{ident}LoBuild" if wl_ is None else f"{ident}HiBuild"
            ex += [
                f"/-- **The design window is not met**: an in-range build falls outside it. -/",
                f"theorem {ident}_window_fails : ¬ {ident}.Within {ident}Box ({wn}) {wd} ({vn}) {vd} := by",
                "  intro h",
                f"  have hw : InBoxInt {ident}Box {w} = true := by decide",
                f"  have := h.int (inBoxInt_sound hw)",
                "  revert this",
                "  decide",
                "",
            ]
    certs += [f"end {certs_ns}", "end TolStack", ""]
    ex += [f"end {ex_ns}", "end TolStack", ""]
    return "\n".join(certs), "\n".join(ex)


def loop_to_lean(L: Loop, ident: str = "loop") -> str:
    """One self-contained Lean module for a user's loop, for `--lean`."""
    certs, ex = example_modules([(ident, L, L.name)], "GeneratedLoopCerts", "GeneratedLoop")
    body = ex.split("import TolStack.LoopCerts", 1)[1].lstrip()
    return certs.rstrip() + "\n\n" + body
