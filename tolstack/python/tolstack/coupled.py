"""Stage 1I: vector loops with two coupled unknowns.

A four-bar with both the coupler angle and the rocker angle unknown closes by
two residuals, the x and y components of the loop, `F1(x, y) = F2(x, y) = 0`.
Neither unknown has a closed form, and they are coupled: each residual
involves both. The certificate has two parts.

* **Band.** A tree of splits over the branch box (the range the assembly can
  take). Every leaf either lies inside the claimed band box, or has one
  residual, or a fixed integer combination of the two, with a constant sign
  on it, so no closure is there. So every closure lies in the band.
* **Uniqueness.** A tree of splits over pairs of points of the band. Walking
  from one point to the other one unknown at a time, each residual changes by
  `h1 * G_i1 + h2 * G_i2`, with `G_ij` divided differences. If the 2 by 2
  determinant of the `G`s keeps one sign on every leaf, two closures with the
  same inputs coincide.

Combinations of residuals ("preconditioning", `G = C F` with `C` near the
inverse slope matrix) are what make the band's edges certifiable: close to a
closure each combination behaves like one unknown alone. They vanish at every
closure, so they exclude exactly as the residuals do.

Existence for a build is the Poincaré–Miranda theorem applied to sign
conditions on the faces of a small box, which Lean checks; the theorem itself
needs the reals and is a paper step, as the intermediate value theorem is for
Stage 1H. Newton's method is in the search only.
"""

from __future__ import annotations

import itertools
import math
from dataclasses import dataclass, field
from fractions import Fraction
from typing import Any, Callable

from .implicit import Centred, avoids, compile_float, dd, eval_int, pset, subst
from .loop import (
    LEAF,
    Box,
    Cert,
    Expr,
    Var,
    box_to_lean,
    cert_to_lean,
    const,
    derivative,
    eval_exact,
    expr_to_lean,
    half_tan_box,
    ieval,
    parse_expr,
)
from .implicit import _parse_var  # noqa: F401  (shared input parsing)


def neg(e: Expr) -> Expr:
    return Expr("neg", a=e)


def lincomb(c1: int, f1: Expr, c2: int, f2: Expr) -> Expr:
    """Same shape as Lean's `Coupled.lincomb`."""
    return Expr("add", a=Expr("mul", a=const(c1), b=f1), b=Expr("mul", a=const(c2), b=f2))


def min4(a, b, c, d):
    return min(a, b, c, d)


def max4(a, b, c, d):
    return max(a, b, c, d)


def iprod(x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
    cs = (x[0] * y[0], x[0] * y[1], x[1] * y[0], x[1] * y[1])
    return min(cs), max(cs)


# ---------------------------------------------------------------------------
# Exclusion trees, mirroring TolStack.Coupled.XCert
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class XCert:
    kind: str  # inner | excl | split
    k: int = 0
    split: tuple[int, int] | None = None
    l: "XCert | None" = None
    r: "XCert | None" = None

    def leaves(self) -> int:
        return 1 if self.kind != "split" else self.l.leaves() + self.r.leaves()


def box_in(inner: Box, outer: Box) -> bool:
    """`Coupled.boxIn`: coordinate by coordinate, over both lengths."""
    n = max(len(inner), len(outer))
    for i in range(n):
        a = inner[i] if i < len(inner) else (0, 0)
        b = outer[i] if i < len(outer) else (0, 0)
        if not (b[0] <= a[0] and a[1] <= b[1]):
            return False
    return True


def xcert_to_lean(c: XCert) -> str:
    if c.kind == "inner":
        return ".inner"
    if c.kind == "excl":
        return f"(.excl {c.k})"
    i, m = c.split
    return f"(.split {i} ({m}) {xcert_to_lean(c.l)} {xcert_to_lean(c.r)})"


def _halves(bx: Box, i: int, m: int) -> tuple[Box, Box]:
    a, b = bx[i]
    lb, ub = list(bx), list(bx)
    lb[i], ub[i] = (a, m), (m, b)
    return lb, ub


# ---------------------------------------------------------------------------
# The loop
# ---------------------------------------------------------------------------


@dataclass
class Unknown:
    name: str
    label: str
    branch: tuple[int, int]
    branch_deg: tuple[float, float]
    scale: int


@dataclass
class CoupledLoop:
    name: str
    vars: list[Var]
    unknowns: list[Unknown]  # exactly two
    F1: Expr
    F2: Expr
    src: tuple[str, str]
    C: tuple[int, int, int, int] = (1, 0, 0, 1)
    certs: dict[str, Any] = field(default_factory=dict)

    # -- layout, as in TolStack.Coupled.Loop2 --
    @property
    def y1(self) -> int:
        return len(self.vars)

    @property
    def y2(self) -> int:
        return len(self.vars) + 1

    @property
    def L(self) -> int:
        return len(self.vars) + 2

    @property
    def box(self) -> Box:
        return [(v.lo, v.hi) for v in self.vars] + [u.branch for u in self.unknowns]

    @property
    def xinner(self) -> Box:
        return [v.wbox for v in self.vars]

    def band_box(self, band: tuple[int, int, int, int]) -> Box:
        b = self.box
        b[self.y1] = (band[0], band[1])
        b[self.y2] = (band[2], band[3])
        return b

    def pair_box(self, band) -> Box:
        return self.band_box(band) + [(band[0], band[1]), (band[2], band[3])]

    @property
    def G1(self) -> Expr:
        c11, c12, _, _ = self.C
        return lincomb(c11, self.F1, c12, self.F2)

    @property
    def G2(self) -> Expr:
        _, _, c21, c22 = self.C
        return lincomb(c21, self.F1, c22, self.F2)

    def excl_exprs(self) -> list[Expr]:
        """`Loop2.excl`, in order."""
        out = []
        for e in (self.F1, self.F2, self.G1, self.G2):
            out += [e, neg(e)]
        return out

    # -- numerics (untrusted) --
    def _fns(self):
        if "_fn" not in self.__dict__:
            f1, f2 = compile_float(self.F1), compile_float(self.F2)
            d = [[compile_float(derivative(f, j)) for j in (self.y1, self.y2)] for f in (self.F1, self.F2)]
            self.__dict__["_fn"] = (f1, f2, d)
        return self.__dict__["_fn"]

    def jac(self, x: list[float], y: list[float]) -> list[list[float]]:
        _, _, d = self._fns()
        p = x + y
        return [[d[i][j](p) for j in range(2)] for i in range(2)]

    def solve(self, x: list[float], y0: list[float] | None = None) -> list[float] | None:
        f1, f2, _ = self._fns()
        if y0 is None:
            y0 = [(u.branch[0] + u.branch[1]) / 2 for u in self.unknowns]
        y = list(y0)
        for _ in range(100):
            p = x + y
            r = [f1(p), f2(p)]
            J = self.jac(x, y)
            det = J[0][0] * J[1][1] - J[0][1] * J[1][0]
            if det == 0:
                return None
            dy0 = (J[1][1] * r[0] - J[0][1] * r[1]) / det
            dy1 = (-J[1][0] * r[0] + J[0][0] * r[1]) / det
            y = [y[0] - dy0, y[1] - dy1]
            if abs(dy0) + abs(dy1) < 1e-7:
                break
        for u, v in zip(self.unknowns, y):
            if not (u.branch[0] <= v <= u.branch[1]):
                return None
        return y

    def nominal_closure(self) -> list[float]:
        x0 = [(v.lo + v.hi) / 2 for v in self.vars]
        return x0, self.solve(x0, self.__dict__.get("_guess"))

    def precondition(self) -> None:
        """C = round(K * inverse slope at the nominal closure), with K chosen
        so the combinations change by about one unit per unit of unknown."""
        x0, y0 = self.nominal_closure()
        J = self.jac(x0, y0)
        det = J[0][0] * J[1][1] - J[0][1] * J[1][0]
        inv = [[J[1][1] / det, -J[0][1] / det], [-J[1][0] / det, J[0][0] / det]]
        big = max(abs(v) for row in inv for v in row)
        K = 10 ** 6 / big
        self.C = tuple(int(round(K * v)) for row in inv for v in row)

    def extremes(self, per_axis: int = 3):
        """Least and greatest closure of each unknown over a corner grid,
        refined by coordinate search."""
        grids = [sorted({float(v.lo) + (v.hi - v.lo) * k / (per_axis - 1) for k in range(per_axis)}) for v in self.vars]
        x0, y0 = self.nominal_closure()
        best = [[None, None], [None, None]]
        for p in itertools.product(*grids):
            x = list(p)
            y = self.solve(x, y0)
            if y is None:
                continue
            for j in range(2):
                if best[j][0] is None or y[j] < best[j][0][0]:
                    best[j][0] = (y[j], x)
                if best[j][1] is None or y[j] > best[j][1][0]:
                    best[j][1] = (y[j], x)
        out = []
        for j in range(2):
            lo = self._refine(best[j][0], j, -1, y0)
            hi = self._refine(best[j][1], j, 1, y0)
            out.append((lo, hi))
        return out

    def _refine(self, b, j, sgn, y0):
        val, x = b
        steps = [(v.hi - v.lo) / 4 for v in self.vars]
        for _ in range(30):
            imp = False
            for i, v in enumerate(self.vars):
                for d in (-steps[i], steps[i]):
                    t = list(x)
                    t[i] = min(float(v.hi), max(float(v.lo), t[i] + d))
                    y = self.solve(t, y0)
                    if y is not None and sgn * y[j] > sgn * val:
                        val, x, imp = y[j], t, True
            if not imp:
                steps = [s / 2 for s in steps]
                if max(steps) < 1e-3:
                    break
        return val, x

    def linearized(self):
        """Implicit-function estimate about the box centre, both unknowns."""
        x0, y0 = self.nominal_closure()
        J = self.jac(x0, y0)
        det = J[0][0] * J[1][1] - J[0][1] * J[1][0]
        inv = [[J[1][1] / det, -J[0][1] / det], [-J[1][0] / det, J[0][0] / det]]
        p = [Fraction(t) for t in x0] + [Fraction(t) for t in y0]
        spread = [0.0, 0.0]
        for i, v in enumerate(self.vars):
            fx = [float(eval_exact(derivative(f, i), p)) for f in (self.F1, self.F2)]
            for j in range(2):
                g = -(inv[j][0] * fx[0] + inv[j][1] * fx[1])
                spread[j] += abs(g) * (v.hi - v.lo) / 2
        return [(y0[j] - spread[j], y0[j] + spread[j]) for j in range(2)]

    # -- certificate search --
    def _cents(self):
        if "_cc" not in self.__dict__:
            n = len(self.box)
            self.__dict__["_cc"] = [Centred(e, n) for e in self.excl_exprs()]
        return self.__dict__["_cc"]

    def find_exclusion(self, band, max_leaves: int = 40000) -> XCert | None:
        B = self.band_box(band)
        cents = self._cents()
        budget = [max_leaves]
        # try the combinations first: near the band they are the ones that work
        order = [4, 5, 6, 7, 0, 1, 2, 3]

        def go(bx: Box, depth: int) -> XCert | None:
            if box_in(bx, B):
                return XCert("inner")
            for k in order:
                if ieval(cents[k].e, bx)[0] > 0:
                    return XCert("excl", k=k)
            for k in order:
                if cents[k].leaf_pos(bx):
                    return XCert("excl", k=k)
            if depth > 90 or budget[0] <= 0:
                return None
            # split: prefer the unknowns at B's edges, else the widest scaled
            best = None
            for i, (a, b) in enumerate(bx):
                if b - a < 1:
                    continue
                if i in (self.y1, self.y2):
                    blo, bhi = B[i]
                    cuts = [c for c in (blo, bhi) if a < c < b]
                    if cuts:
                        m = cuts[0]
                        best = (float("inf"), i, m)
                        break
                m = (a + b) // 2
                lb, ub = _halves(bx, i, m)
                sc = min(max(cents[k].score(lb) for k in order[:4]), max(cents[k].score(ub) for k in order[:4]))
                if best is None or sc > best[0]:
                    best = (sc, i, m)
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
            return XCert("split", split=(i, m), l=cl, r=cr)

        return go(self.box, 0)

    def check_exclusion(self, band, c: XCert, bx: Box | None = None) -> bool:
        """`Coupled.checkX`, exactly."""
        B = self.band_box(band)
        bx = self.box if bx is None else bx
        if c.kind == "inner":
            return box_in(bx, B)
        if c.kind == "excl":
            ex = self._cents()
            return c.k < len(ex) and ex[c.k].leaf_pos(bx)
        i, m = c.split
        lb, ub = _halves(bx, i, m) if i < len(bx) else (bx, bx)
        return self.check_exclusion(band, c.l, lb) and self.check_exclusion(band, c.r, ub)

    def slope_exprs(self) -> list[tuple[Expr, Expr]]:
        """Rows (G_i1, G_i2) as `Loop2.slope1` and `Loop2.slope2` build them."""
        L = self.L
        out = []
        for f in (self.F1, self.F2):
            g1 = dd(f, self.y1, L)
            g2 = dd(subst(f, self.y1, L), self.y2, L + 1)
            out.append((g1, g2))
        return out

    def det_leaf(self, bx: Box) -> bool:
        """`Loop2.detLeaf`, exactly."""
        (a, b), (c, d) = [(ieval(g1, bx), ieval(g2, bx)) for g1, g2 in self.slope_exprs()]
        p = iprod(a, d)
        qq = iprod(b, c)
        return p[0] > qq[1] or p[1] < qq[0]

    def find_unique(self, band, max_leaves: int = 20000) -> Cert | None:
        budget = [max_leaves]

        def go(bx: Box, depth: int) -> Cert | None:
            if self.det_leaf(bx):
                return LEAF
            if depth > 60 or budget[0] <= 0:
                return None
            best = None
            for i, (a, b) in enumerate(bx):
                if b - a < 1:
                    continue
                w = (b - a)
                if best is None or w > best[0]:
                    best = (w, i, (a + b) // 2)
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

        return go(self.pair_box(band), 0)

    def check_unique(self, band, c: Cert, bx: Box | None = None) -> bool:
        bx = self.pair_box(band) if bx is None else bx
        if c.split is None:
            return self.det_leaf(bx)
        i, m = c.split
        lb, ub = _halves(bx, i, m) if i < len(bx) else (bx, bx)
        return self.check_unique(band, c.l, lb) and self.check_unique(band, c.r, ub)

    # -- Miranda boxes at integer builds --
    def miranda_box(self, w: list[int], y: list[float], r: int) -> tuple[int, int, int, int]:
        return (math.floor(y[0]) - r, math.ceil(y[0]) + r, math.floor(y[1]) - r, math.ceil(y[1]) + r)

    def miranda_faces(self, w: list[int], mb) -> list[tuple[Expr, Box]] | None:
        """The four face checks for G = (G1, G2) on the box `mb` at build `w`,
        as positivity claims: -G1 on y1 = lo, G1 on y1 = hi, -G2 on y2 = lo,
        G2 on y2 = hi. Orientation is fixed by C, which makes G ≈ y - y*."""
        base = [(t, t) for t in w]
        faces = []
        lo1, hi1, lo2, hi2 = mb
        faces.append((neg(self.G1), base + [(lo1, lo1), (lo2, hi2)]))
        faces.append((self.G1, base + [(hi1, hi1), (lo2, hi2)]))
        faces.append((neg(self.G2), base + [(lo1, hi1), (lo2, lo2)]))
        faces.append((self.G2, base + [(lo1, hi1), (hi2, hi2)]))
        return faces

    def certify(self) -> dict[str, Any]:
        out: dict[str, Any] = {}
        self.precondition()
        ext = self.extremes()
        band = (math.floor(ext[0][0][0]), math.ceil(ext[0][1][0]), math.floor(ext[1][0][0]), math.ceil(ext[1][1][0]))
        out["sampled"] = ext
        xc = None
        for slack in (1, 2, 4, 8, 16, 32):
            b = (band[0] - slack, band[1] + slack, band[2] - slack, band[3] + slack)
            xc = self.find_exclusion(b)
            if xc is not None:
                band = b
                break
        out["band"] = band
        out["exclusion"] = xc
        out["unique"] = self.find_unique(band) if xc is not None else None
        # Witness builds: one per band end, with a Miranda box of radius r.
        x0, y0 = self.nominal_closure()
        wits = []
        for j in range(2):
            for side, (val, x) in zip(("lo", "hi"), ext[j]):
                w = [max(v.wbox[0], min(v.wbox[1], round(t))) for v, t in zip(self.vars, x)]
                y = self.solve([float(t) for t in w], y0)
                mb = None
                for r in (1, 2, 3, 5, 8):
                    cand = self.miranda_box(w, y, r)
                    if all(Centred(e, len(bx)).find(bx) is not None for e, bx in self.miranda_faces(w, cand)):
                        mb = cand
                        break
                wits.append((j, side, w, y, mb))
        out["witness"] = wits
        self.certs = out
        return out


# ---------------------------------------------------------------------------
# Parsing
# ---------------------------------------------------------------------------


def is_coupled(data: dict[str, Any]) -> bool:
    return data.get("type") == "coupled_loop"


def parse_coupled(data: dict[str, Any]) -> CoupledLoop:
    vs = [_parse_var(v) for v in data["vars"]]
    names = {v.name: k for k, v in enumerate(vs)}
    us = []
    for u in data["unknowns"]:
        scale = int(u["scale"])
        blo, bhi = float(u["branch_deg"]["lo"]), float(u["branch_deg"]["hi"])
        tl = math.ceil(scale * math.tan(math.radians(blo) / 2))
        th = math.floor(scale * math.tan(math.radians(bhi) / 2))
        if u["name"] in names:
            raise ValueError("unknown shares a name with an input")
        names[u["name"]] = len(vs) + len(us)
        us.append(Unknown(u["name"], u.get("label", u["name"]), (tl, th), (blo, bhi), scale))
    if len(us) != 2:
        raise ValueError("a coupled loop has exactly two unknowns")
    consts = {k: int(v) for k, v in data.get("constants", {}).items()}
    r1, r2 = data["residuals"]
    L = CoupledLoop(data.get("name", "coupled loop"), vs, us, parse_expr(r1, names, consts),
                    parse_expr(r2, names, consts), (r1, r2))
    if "guess_deg" in data:
        L.__dict__["_guess"] = [u.scale * math.tan(math.radians(float(g)) / 2) for u, g in zip(us, data["guess_deg"])]
    return L


# ---------------------------------------------------------------------------
# Report
# ---------------------------------------------------------------------------


def to_deg(u: Unknown, t: float) -> float:
    return math.degrees(2 * math.atan(t / u.scale))


def report(L: CoupledLoop) -> str:
    c = L.certs or L.certify()
    lines = [f"coupled loop: {L.name}"]
    for v in L.vars:
        if v.kind == "half_tan":
            lines.append(f"  {v.label:<14}: {v.deg[0]:g} to {v.deg[1]:g} deg, as {v.scale}*tan(theta/2) in [{v.lo}, {v.hi}]")
        else:
            lines.append(f"  {v.label:<14}: [{v.lo}, {v.hi}] um")
    band = c["band"]
    ok = c["exclusion"] is not None and c["unique"] is not None
    lin = L.linearized()
    for j, u in enumerate(L.unknowns):
        lo, hi = band[2 * j], band[2 * j + 1]
        lines.append(f"  {u.label:<14}: branch {u.branch_deg[0]:g} to {u.branch_deg[1]:g} deg")
        if ok:
            lines.append(f"    certified   : [{to_deg(u, lo):.4f} deg, {to_deg(u, hi):.4f} deg]")
            lines.append(f"    linearized  : [{to_deg(u, lin[j][0]):.4f} deg, {to_deg(u, lin[j][1]):.4f} deg]  (estimate, not a bound)")
    if ok:
        lines.append("  uniqueness    : one closure per build on the branch")
        n_ok = sum(1 for w in c["witness"] if w[4] is not None)
        lines.append(f"  attained      : {n_ok} of 4 band ends shown by builds with a Miranda box")
        lines.append(f"  certificate   : {c['exclusion'].leaves()} exclusion leaves, {c['unique'].leaves()} uniqueness leaves")
    lines.append(f"  verdict       : {'PASS' if ok else 'FAIL (no certificate found)'}")
    return "\n".join(lines)


# ---------------------------------------------------------------------------
# Lean codegen
# ---------------------------------------------------------------------------

CHUNK = 12


def _xchunks(c: XCert, path: tuple = ()):
    if c.kind != "split" or c.leaves() <= CHUNK:
        return "@", [(path, c)]
    i, m = c.split
    sl, cl = _xchunks(c.l, path + ((i, m, "lower"),))
    sr, cr = _xchunks(c.r, path + ((i, m, "upper"),))
    return f"(.split {i} ({m}) {sl} {sr})", cl + cr


def _xproof(c: XCert, names: list[str], comb: str) -> str:
    it = iter(names)

    def go(t: XCert) -> str:
        if t.kind != "split" or t.leaves() <= CHUNK:
            return next(it)
        return f"({comb} {go(t.l)} {go(t.r)})"

    return go(c)


def _box_expr(base: str, path: tuple) -> str:
    out = base
    for i, m, side in path:
        out = f"({side} {out} {i} ({m}))"
    return out


def _plist(p: list[int]) -> str:
    return "[" + ", ".join(str(x) for x in p) + "]"


def example_modules(examples: list[tuple[str, CoupledLoop, str]], certs_ns: str = "CoupledCerts",
                    ex_ns: str = "CoupledExamples") -> tuple[str, str]:
    certs = [
        "/-",
        f"# TolStack.{certs_ns}",
        "",
        "GENERATED by `python3 scripts/gen_coupled.py`; do not edit. Trees for the",
        "Stage 1I worked examples. Split points and leaf labels are search hints, not",
        "claims: the checkers accept any tree under which every leaf passes.",
        "-/",
        "import TolStack.Coupled",
        "",
        "namespace TolStack",
        f"namespace {certs_ns}",
        "",
        "open Interval Coupled",
        "",
    ]
    ex = [
        "/-",
        f"# TolStack.{ex_ns}",
        "",
        "GENERATED by `python3 scripts/gen_coupled.py` from `examples/*_coupled.json`;",
        "do not edit. Stage 1I worked examples: loops with two coupled unknowns.",
        "",
        "For each loop: every closure on the branch lies in the band box, a build has",
        "at most one closure there, and integer builds carry Poincaré–Miranda face",
        "conditions on small boxes at the band's ends. All at every rational point.",
        "Angles are half-angle tangents scaled to integers, rounded by the Python",
        "bridge as in Stage 1F.",
        "-/",
        f"import TolStack.{certs_ns}",
        "",
        "namespace TolStack",
        f"namespace {ex_ns}",
        "",
        "open Interval Implicit Coupled Loop2",
        "",
    ]
    for ident, L, doc in examples:
        c = L.certs or L.certify()
        band = c["band"]
        xc, uc = c["exclusion"], c["unique"]
        assert xc is not None and uc is not None, ident
        assert L.check_exclusion(band, xc) and L.check_unique(band, uc), ident
        b = " ".join(f"({v})" for v in band)
        skel, chunks = _xchunks(xc)
        names = []
        for k, (_, sub) in enumerate(chunks):
            certs.append(f"def {ident}Excl_{k} : XCert :=\n  {xcert_to_lean(sub)}\n")
            names.append(f"{ident}Excl_{k}")
        it = iter(names)
        certs.append(f"def {ident}Excl : XCert :=\n  {''.join(next(it) if ch == '@' else ch for ch in skel)}\n")
        certs.append(f"def {ident}Pairs : Cert :=\n  {cert_to_lean(uc)}\n")
        c11, c12, c21, c22 = L.C
        ex += [
            f"/-- {doc} -/",
            f"def {ident} : Loop2 :=",
            f"  ⟨{expr_to_lean(L.F1)},",
            f"   {expr_to_lean(L.F2)},",
            f"   {box_to_lean(L.box)},",
            f"   {L.y1}, {L.y2}, ({c11}), ({c12}), ({c21}), ({c22})⟩",
            "",
            f"/-- In-range builds for `{ident}`: angle boxes rounded inward. -/",
            f"def {ident}Inner : Box := {box_to_lean(L.xinner)}",
            "",
            f"/-- The in-range builds are builds of the proved box. -/",
            f"theorem {ident}_inner_sub : boxSub {ident}Inner {ident}.bx = true := by decide",
            "",
        ]
        tnames = []
        base = f"{ident}.bx"
        B = f"({ident}.bandBox {b})"
        for k, (path, _) in enumerate(chunks):
            tn = f"{ident}_excl_{k}"
            tnames.append(tn)
            ex += [
                f"private theorem {tn} : {ident}.checkX {B}",
                f"    {_box_expr(base, path)}",
                f"    {certs_ns}.{ident}Excl_{k} = true := by decide +kernel",
                "",
            ]
        ex += [
            f"private theorem {ident}_excl : {ident}.checkX {B} {base} {certs_ns}.{ident}Excl = true :=",
            f"  {_xproof(xc, tnames, f'{ident}.checkX_split')}",
            "",
            f"private theorem {ident}_pairs : checkTree {ident}.detLeaf ({ident}.pairBox {b})",
            f"    {certs_ns}.{ident}Pairs = true := by decide +kernel",
            "",
            f"/-- The band and uniqueness certificates, checked. -/",
            f"theorem {ident}_facts : {ident}.Facts {b} :=",
            f"  facts_of_parts (by decide) {ident}_excl {ident}_pairs",
            "",
            f"/-- **Every closure lies in the band**, both unknowns, at every rational point. -/",
            f"theorem {ident}_band {{q : Int}} {{n : List Int}} (h : {ident}.Closes q n) :",
            f"    (q * ({band[0]}) ≤ pget n {L.y1} ∧ pget n {L.y1} ≤ q * ({band[1]})) ∧",
            f"      (q * ({band[2]}) ≤ pget n {L.y2} ∧ pget n {L.y2} ≤ q * ({band[3]})) :=",
            f"  closure_mem_band {ident}_facts h",
            "",
            f"/-- **One closure per build** on the branch. -/",
            f"theorem {ident}_unique {{q : Int}} {{n₁ n₂ : List Int}} (h₁ : {ident}.Closes q n₁)",
            f"    (h₂ : {ident}.Closes q n₂) (hx : ∀ k, k ≠ {L.y1} → k ≠ {L.y2} → pget n₁ k = pget n₂ k) :",
            f"    pget n₁ {L.y1} = pget n₂ {L.y1} ∧ pget n₁ {L.y2} = pget n₂ {L.y2} :=",
            f"  closure_unique {ident}_facts h₁ h₂ hx",
            "",
            f"/-- The combinations lose nothing: `det C ≠ 0`. -/",
            f"theorem {ident}_detC : {ident}.c₁₁ * {ident}.c₂₂ - {ident}.c₁₂ * {ident}.c₂₁ ≠ 0 := by decide",
            "",
        ]
        for j, side, w, y, mb in c["witness"]:
            if mb is None:
                continue
            u = "y₁" if j == 0 else "y₂"
            tag = f"{side}{j + 1}"
            l1, h1, l2, h2 = mb
            faces = L.miranda_faces(w, mb)
            fc = []
            for fi, (e, bx) in enumerate(faces):
                t = Centred(e, len(bx)).find(bx)
                assert t is not None
                certs.append(f"def {ident}Face_{tag}_{fi} : Cert :=\n  {cert_to_lean(t)}\n")
                fc.append(f"{certs_ns}.{ident}Face_{tag}_{fi}")
            end = "low" if side == "lo" else "high"
            ex += [
                f"/-- An in-range build at the {end} end of unknown {j + 1}. -/",
                f"def {ident}Build_{tag} : List Int := {_plist(w)}",
                "",
                f"theorem {ident}_build_{tag} : inputsIn {ident}Inner {ident}Build_{tag} = true := by decide",
                "",
                f"/-- **Miranda box at the {end} end of unknown {j + 1}**: the face conditions for a",
                f"closure of this build in `[{l1}, {h1}] × [{l2}, {h2}]`. -/",
                f"theorem {ident}_miranda_{tag} : {ident}.Miranda {ident}Build_{tag} ({l1}) ({h1}) ({l2}) ({h2}) :=",
                f"  miranda_of_check (c₁ := {fc[0]}) (c₂ := {fc[1]}) (c₃ := {fc[2]}) (c₄ := {fc[3]})",
                "    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)",
                "",
            ]
    certs += [f"end {certs_ns}", "end TolStack", ""]
    ex += [f"end {ex_ns}", "end TolStack", ""]
    return "\n".join(certs), "\n".join(ex)
