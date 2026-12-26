"""Stage 1J: vector loops with any number of coupled unknowns.

Stage 1I proved uniqueness for two unknowns with a 2 by 2 interval
determinant. That does not scale: an `n` by `n` interval determinant has `n!`
terms and loses the dependency between them. This module mirrors
`TolStack/CoupledN.lean`, which needs no determinant:

* **Band.** As in Stage 1I, a tree of splits over the branch box. Every leaf
  either lies inside the claimed band box, or has a residual, an integer
  combination `G = C F` of the residuals, or the negative of one, positive on
  it, so no closure is there.
* **Uniqueness.** Moving the unknowns from one closure to another one at a
  time, each combination changes by `sum_j S_ij h_j` with `S_ij` divided
  differences read at one point that holds both closures. If on every leaf of
  a tree over pairs of points in the band each row of the interval matrix
  `S` is strictly diagonally dominant (`mig S_ii > sum_{j != i} mag S_ij`),
  then `h = 0`. With `C` near the inverse slope matrix, `S` is near a multiple
  of the identity and the test passes on few leaves.
* **The combinations lose nothing.** An integer left inverse `D` with
  `D C = s I`, `s != 0` (the adjugate of `C`, `s = det C`), checked in Lean.
* **Existence** for a build: Poincare-Miranda face conditions on a small box
  (`G_i < 0` on `y_i = lo_i`, `G_i > 0` on `y_i = hi_i`, every `i`), checked
  in Lean at every rational point of each face. The theorem itself needs the
  reals and is a paper step, as in Stage 1I.

Newton's method, the corner sampling and the choice of `C` are untrusted
search; Lean believes nothing here except through its own checkers.
"""

from __future__ import annotations

import itertools
import math
from dataclasses import dataclass, field
from fractions import Fraction
from typing import Any

from .coupled import XCert, _halves, box_in, neg, xcert_to_lean
from .implicit import Centred, _parse_var, compile_float, dd, eval_int, subst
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
    ieval,
    parse_expr,
)

# ---------------------------------------------------------------------------
# Mirrors of TolStack.CoupledN
# ---------------------------------------------------------------------------


def comb(cs: list[int], fs: list[Expr]) -> Expr:
    """`CoupledN.comb`, same shape: add (mul (const c) f) (comb cs fs), ending in const 0."""
    if not cs or not fs:
        return const(0)
    return Expr("add", a=Expr("mul", a=const(cs[0]), b=fs[0]), b=comb(cs[1:], fs[1:]))


def ab(x: int) -> int:
    return x if x >= 0 else -x


def mag(v: tuple[int, int]) -> int:
    """`CoupledN.mag`."""
    return max(ab(v[0]), ab(v[1]))


def mig(v: tuple[int, int]) -> int:
    """`CoupledN.mig`."""
    if v[0] > 0:
        return v[0]
    if v[1] < 0:
        return -v[1]
    return 0


def solve_linear(A: list[list[float]], b: list[float]) -> list[float] | None:
    """Gaussian elimination with partial pivoting (untrusted numerics)."""
    n = len(b)
    M = [list(map(float, row)) + [float(bi)] for row, bi in zip(A, b)]
    for c in range(n):
        piv = max(range(c, n), key=lambda r: abs(M[r][c]))
        if abs(M[piv][c]) < 1e-300:
            return None
        M[c], M[piv] = M[piv], M[c]
        for r in range(n):
            if r != c:
                f = M[r][c] / M[c][c]
                for k in range(c, n + 1):
                    M[r][k] -= f * M[c][k]
    return [M[i][n] / M[i][i] for i in range(n)]


def inverse(A: list[list[float]]) -> list[list[float]]:
    n = len(A)
    cols = [solve_linear(A, [1.0 if i == j else 0.0 for i in range(n)]) for j in range(n)]
    return [[cols[j][i] for j in range(n)] for i in range(n)]


def frac_det(A: list[list[Fraction]]) -> Fraction:
    n = len(A)
    M = [list(r) for r in A]
    det = Fraction(1)
    for c in range(n):
        piv = next((r for r in range(c, n) if M[r][c] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != c:
            M[c], M[piv] = M[piv], M[c]
            det = -det
        det *= M[c][c]
        for r in range(c + 1, n):
            f = M[r][c] / M[c][c]
            for k in range(c, n):
                M[r][k] -= f * M[c][k]
    return det


def adjugate(C: list[list[int]]) -> tuple[list[list[int]], int]:
    """Integer `D` and `s` with `D C = s I`: the adjugate and the determinant."""
    n = len(C)
    F = [[Fraction(x) for x in r] for r in C]
    s = frac_det(F)
    D = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            minor = [[F[r][c] for c in range(n) if c != i] for r in range(n) if r != j]
            D[i][j] = int((-1) ** (i + j) * (frac_det(minor) if n > 1 else 1))
    s = int(s)
    g = abs(s)
    for r in D:
        for x in r:
            g = math.gcd(g, x)
    if g > 1:
        D = [[x // g for x in r] for r in D]
        s //= g
    return D, s


def left_inv_ok(C: list[list[int]], nF: int, D: list[list[int]], s: int) -> bool:
    """`LoopN.leftInv`, exactly."""
    if s == 0 or any(len(r) != nF for r in C):
        return False
    for l in range(nF):
        for k in range(nF):
            Dl = D[l] if l < len(D) else []
            tot = 0
            for i in range(len(C)):
                d = Dl[i] if i < len(Dl) else 0
                c = C[i][k] if k < len(C[i]) else 0
                tot += d * c
            if tot != (s if l == k else 0):
                return False
    return True


# ---------------------------------------------------------------------------
# The loop
# ---------------------------------------------------------------------------


@dataclass
class UnknownN:
    name: str
    label: str
    branch: tuple[int, int]
    kind: str = "length"  # length | half_tan
    scale: int = 1
    branch_deg: tuple[float, float] | None = None

    def display(self, t: float) -> float:
        if self.kind == "half_tan":
            return math.degrees(2 * math.atan(t / self.scale))
        return t / self.scale

    @property
    def unit(self) -> str:
        return "deg" if self.kind == "half_tan" else "mm"

    def raw(self, d: float) -> float:
        if self.kind == "half_tan":
            return self.scale * math.tan(math.radians(d) / 2)
        return d * self.scale


@dataclass
class CoupledLoopN:
    name: str
    vars: list[Var]
    unknowns: list[UnknownN]
    F: list[Expr]
    src: list[str]
    C: list[list[int]] = field(default_factory=list)
    certs: dict[str, Any] = field(default_factory=dict)

    # -- layout, as in TolStack.CoupledN.LoopN --
    @property
    def p(self) -> int:
        return len(self.vars)

    @property
    def n(self) -> int:
        return len(self.unknowns)

    @property
    def V(self) -> int:
        return self.p + self.n

    @property
    def inp(self) -> Box:
        return [(v.lo, v.hi) for v in self.vars]

    @property
    def br(self) -> Box:
        return [u.branch for u in self.unknowns]

    @property
    def box(self) -> Box:
        return self.inp + self.br

    @property
    def xinner(self) -> Box:
        return [v.wbox for v in self.vars]

    def band_box(self, band: list[tuple[int, int]]) -> Box:
        return self.inp + list(band)

    def pair_box(self, band) -> Box:
        return self.inp + list(band) + list(band)

    @property
    def G(self) -> list[Expr]:
        return [comb(r, self.F) for r in self.C]

    def row(self, i: int) -> Expr:
        G = self.G
        return G[i] if i < len(G) else const(0)

    def excl_exprs(self) -> list[Expr]:
        """`LoopN.excl`, in order: F, -F, G, -G."""
        G = self.G
        return list(self.F) + [neg(f) for f in self.F] + G + [neg(g) for g in G]

    def pre(self, g: Expr, j: int) -> Expr:
        """`LoopN.pre`."""
        for k in range(j):
            g = subst(g, self.p + k, self.V + k)
        return g

    def slope(self, g: Expr, j: int) -> Expr:
        """`LoopN.slope`."""
        return dd(self.pre(g, j), self.p + j, self.V + j)

    def slope_matrix(self) -> list[list[Expr]]:
        if "_S" not in self.__dict__:
            self.__dict__["_S"] = [[self.slope(self.row(i), j) for j in range(self.n)] for i in range(self.n)]
        return self.__dict__["_S"]

    def dom_leaf(self, bx: Box) -> bool:
        """`LoopN.domLeaf`, exactly."""
        S = self.slope_matrix()
        for i in range(self.n):
            ivs = [ieval(S[i][j], bx) for j in range(self.n)]
            off = sum(mag(ivs[j]) for j in range(self.n) if j != i)
            if not off < mig(ivs[i]):
                return False
        return True

    def well_formed(self) -> bool:
        def vlt(e: Expr) -> bool:
            if e.op == "const":
                return True
            if e.op == "var":
                return e.i < self.V
            if e.op == "neg":
                return vlt(e.a)
            return vlt(e.a) and vlt(e.b)

        return all(vlt(f) for f in self.F)

    # -- numerics (untrusted) --
    def _fns(self):
        if "_fn" not in self.__dict__:
            fs = [compile_float(f) for f in self.F]
            d = [[compile_float(derivative(f, self.p + j)) for j in range(self.n)] for f in self.F]
            self.__dict__["_fn"] = (fs, d)
        return self.__dict__["_fn"]

    def jac(self, x: list[float], y: list[float]) -> list[list[float]]:
        _, d = self._fns()
        pt = list(x) + list(y)
        return [[d[i][j](pt) for j in range(self.n)] for i in range(len(self.F))]

    def solve(self, x: list[float], y0: list[float] | None = None) -> list[float] | None:
        fs, _ = self._fns()
        if y0 is None:
            y0 = [(u.branch[0] + u.branch[1]) / 2 for u in self.unknowns]
        y = list(y0)
        for _ in range(100):
            pt = list(x) + y
            r = [f(pt) for f in fs]
            dy = solve_linear(self.jac(x, y), r)
            if dy is None:
                return None
            y = [a - b for a, b in zip(y, dy)]
            if sum(abs(t) for t in dy) < 1e-8:
                break
        for u, v in zip(self.unknowns, y):
            if not (u.branch[0] <= v <= u.branch[1]):
                return None
        return y

    def nominal_closure(self):
        x0 = [(v.lo + v.hi) / 2 for v in self.vars]
        return x0, self.solve(x0, self.__dict__.get("_guess"))

    def precondition(self) -> None:
        """C = round(K * inverse slope at the nominal closure), K so that the
        largest entry is 10^6."""
        x0, y0 = self.nominal_closure()
        inv = inverse(self.jac(x0, y0))
        big = max(abs(v) for row in inv for v in row)
        K = 10 ** 6 / big
        self.C = [[int(round(K * v)) for v in row] for row in inv]

    def extremes(self, per_axis: int = 2):
        """Least and greatest closure of each unknown over a grid of input
        values, refined by coordinate search."""
        grids = [sorted({float(v.lo) + (v.hi - v.lo) * k / (per_axis - 1) for k in range(per_axis)}) for v in self.vars]
        _, y0 = self.nominal_closure()
        best = [[None, None] for _ in range(self.n)]
        for pt in itertools.product(*grids):
            x = list(pt)
            y = self.solve(x, y0)
            if y is None:
                continue
            for j in range(self.n):
                if best[j][0] is None or y[j] < best[j][0][0]:
                    best[j][0] = (y[j], x)
                if best[j][1] is None or y[j] > best[j][1][0]:
                    best[j][1] = (y[j], x)
        return [(self._refine(best[j][0], j, -1, y0), self._refine(best[j][1], j, 1, y0)) for j in range(self.n)]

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
        """Implicit-function estimate about the box centre, every unknown."""
        x0, y0 = self.nominal_closure()
        inv = inverse(self.jac(x0, y0))
        pt = [Fraction(t) for t in x0] + [Fraction(t) for t in y0]
        spread = [0.0] * self.n
        for i, v in enumerate(self.vars):
            fx = [float(eval_exact(derivative(f, i), pt)) for f in self.F]
            for j in range(self.n):
                g = -sum(inv[j][k] * fx[k] for k in range(len(self.F)))
                spread[j] += abs(g) * (v.hi - v.lo) / 2
        return [(y0[j] - spread[j], y0[j] + spread[j]) for j in range(self.n)]

    # -- certificate search --
    def _cents(self):
        if "_cc" not in self.__dict__:
            self.__dict__["_cc"] = [Centred(e, len(self.box)) for e in self.excl_exprs()]
        return self.__dict__["_cc"]

    def find_exclusion(self, band, max_leaves: int = 40000) -> XCert | None:
        B = self.band_box(band)
        cents = self._cents()
        n = len(self.F)
        g0 = 2 * n
        order = list(range(g0, len(cents))) + list(range(g0))
        budget = [max_leaves]
        ys = set(range(self.p, self.V))

        def go(bx: Box, depth: int) -> XCert | None:
            if box_in(bx, B):
                return XCert("inner")
            for k in order:
                if ieval(cents[k].e, bx)[0] > 0:
                    return XCert("excl", k=k)
            for k in order:
                if cents[k].leaf_pos(bx):
                    return XCert("excl", k=k)
            if depth > 120 or budget[0] <= 0:
                return None
            best = None
            for i, (a, b) in enumerate(bx):
                if b - a < 1:
                    continue
                if i in ys:
                    blo, bhi = B[i]
                    cuts = [c for c in (blo, bhi) if a < c < b]
                    if cuts:
                        best = (float("inf"), i, cuts[0])
                        break
                m = (a + b) // 2
                lb, ub = _halves(bx, i, m)
                sc = min(max(cents[k].score(lb) for k in order[:2 * len(self.C)]),
                         max(cents[k].score(ub) for k in order[:2 * len(self.C)]))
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
        """`LoopN.checkX`, exactly."""
        B = self.band_box(band)
        bx = self.box if bx is None else bx
        if c.kind == "inner":
            return box_in(bx, B)
        if c.kind == "excl":
            ex = self._cents()
            if c.k >= len(ex):
                return Centred(const(0), len(bx)).leaf_pos(bx)
            if len(bx) != len(self.box):
                return Centred(ex[c.k].e, len(bx)).leaf_pos(bx)
            return ex[c.k].leaf_pos(bx)
        i, m = c.split
        lb, ub = _halves(bx, i, m) if i < len(bx) else (bx, bx)
        return self.check_exclusion(band, c.l, lb) and self.check_exclusion(band, c.r, ub)

    def find_unique(self, band, max_leaves: int = 20000) -> Cert | None:
        budget = [max_leaves]

        def go(bx: Box, depth: int) -> Cert | None:
            if self.dom_leaf(bx):
                return LEAF
            if depth > 60 or budget[0] <= 0:
                return None
            best = None
            for i, (a, b) in enumerate(bx):
                if b - a < 1:
                    continue
                if best is None or b - a > best[0]:
                    best = (b - a, i, (a + b) // 2)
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
        """`checkTree LoopN.domLeaf`, exactly."""
        bx = self.pair_box(band) if bx is None else bx
        if c.split is None:
            return self.dom_leaf(bx)
        i, m = c.split
        lb, ub = _halves(bx, i, m) if i < len(bx) else (bx, bx)
        return self.check_unique(band, c.l, lb) and self.check_unique(band, c.r, ub)

    # -- Miranda boxes at integer builds --
    @staticmethod
    def face_box(w: list[int], ivs: list[tuple[int, int]]) -> Box:
        """`LoopN.faceBox`."""
        return [(t, t) for t in w] + list(ivs)

    def miranda_faces(self, w: list[int], ivs: list[tuple[int, int]]) -> list[tuple[Expr, Box]]:
        """The 2n face checks, as positivity claims: -G_i on y_i = lo_i, G_i on
        y_i = hi_i (`faceLo`, `faceHi`)."""
        out = []
        for i in range(self.n):
            lo, hi = ivs[i]
            fl, fh = list(ivs), list(ivs)
            fl[i], fh[i] = (lo, lo), (hi, hi)
            out.append((neg(self.row(i)), self.face_box(w, fl)))
            out.append((self.row(i), self.face_box(w, fh)))
        return out

    def miranda_certs(self, w, ivs) -> list[Cert] | None:
        out = []
        for e, bx in self.miranda_faces(w, ivs):
            t = Centred(e, len(bx)).find(bx)
            if t is None:
                return None
            out.append(t)
        return out

    def check_faces(self, w, ivs, cs: list[Cert]) -> bool:
        """`LoopN.checkFaces`, exactly."""
        if len(w) != self.p or len(ivs) != self.n:
            return False
        for (e, bx), c in zip(self.miranda_faces(w, ivs), cs):
            if not Centred(e, len(bx)).check(bx, c):
                return False
        return len(cs) == 2 * self.n

    def tighten(self, band, xc: XCert, ext) -> tuple[list[tuple[int, int]], XCert]:
        """Move each band end inward one unit at a time while an exclusion tree
        still exists, stopping at the sampled extreme. Untrusted search: the
        result is only a band to try; the checkers decide."""
        band = [tuple(b) for b in band]
        for j in range(self.n):
            for side in (0, 1):
                while True:
                    cand = band[j][side] + (1 if side == 0 else -1)
                    true = ext[j][side][0]
                    if (side == 0 and cand > math.floor(true)) or (side == 1 and cand < math.ceil(true)):
                        break
                    b = list(band)
                    b[j] = (cand, b[j][1]) if side == 0 else (b[j][0], cand)
                    x = self.find_exclusion(b, max_leaves=4 * xc.leaves())
                    if x is None:
                        break
                    band, xc = b, x
        return band, xc

    def certify(self, tighten: bool = False) -> dict[str, Any]:
        out: dict[str, Any] = {}
        self.precondition()
        out["D"], out["s"] = adjugate(self.C)
        ext = self.extremes()
        out["sampled"] = ext
        band0 = [(math.floor(e[0][0]), math.ceil(e[1][0])) for e in ext]
        xc, band = None, band0
        hint = self.__dict__.get("_band_hint")
        if hint is not None:
            xc = self.find_exclusion(hint)
            if xc is not None:
                band = hint
        if xc is None:
            for slack in (1, 2, 4, 8, 16, 32):
                b = [(lo - slack, hi + slack) for lo, hi in band0]
                xc = self.find_exclusion(b)
                if xc is not None:
                    band = b
                    break
        if xc is not None and tighten:
            band, xc = self.tighten(band, xc, ext)
        out["band"] = band
        out["exclusion"] = xc
        out["unique"] = self.find_unique(band) if xc is not None else None
        _, y0 = self.nominal_closure()
        wits = []
        for j in range(self.n):
            for side, (val, x) in zip(("lo", "hi"), ext[j]):
                w = [max(v.wbox[0], min(v.wbox[1], round(t))) for v, t in zip(self.vars, x)]
                y = self.solve([float(t) for t in w], y0)
                mb = cs = None
                for r in (0, 1, 2, 3, 5, 8):
                    cand = [_around(t, r) for t in y]
                    cs = self.miranda_certs(w, cand)
                    if cs is not None:
                        mb = cand
                        break
                wits.append((j, side, w, y, mb, cs))
        out["witness"] = wits
        self.certs = out
        return out


def _around(t: float, r: int) -> tuple[int, int]:
    """The integer interval of width 1 + 2r around `t`; width 2 + 2r when `t`
    is (numerically) an integer, so the closure is never on a face."""
    k = round(t)
    if abs(t - k) < 1e-6:
        return k - 1 - r, k + 1 + r
    return math.floor(t) - r, math.ceil(t) + r


# ---------------------------------------------------------------------------
# Parsing
# ---------------------------------------------------------------------------


def is_coupled_n(data: dict[str, Any]) -> bool:
    return data.get("type") == "coupled_loop_n"


def parse_coupled_n(data: dict[str, Any]) -> CoupledLoopN:
    vs = [_parse_var(v) for v in data["vars"]]
    names = {v.name: k for k, v in enumerate(vs)}
    us = []
    for u in data["unknowns"]:
        if u["name"] in names:
            raise ValueError("unknown shares a name with an input")
        if "branch_deg" in u:
            scale = int(u["scale"])
            blo, bhi = float(u["branch_deg"]["lo"]), float(u["branch_deg"]["hi"])
            tl = math.ceil(scale * math.tan(math.radians(blo) / 2))
            th = math.floor(scale * math.tan(math.radians(bhi) / 2))
            uu = UnknownN(u["name"], u.get("label", u["name"]), (tl, th), "half_tan", scale, (blo, bhi))
        else:
            lo, hi = int(u["branch"]["lo"]), int(u["branch"]["hi"])
            if lo > hi:
                raise ValueError(f"unknown {u['name']}: inverted branch")
            uu = UnknownN(u["name"], u.get("label", u["name"]), (lo, hi), "length", int(u.get("scale", 1000)))
        names[u["name"]] = len(vs) + len(us)
        us.append(uu)
    if len(us) < 1:
        raise ValueError("a coupled loop needs at least one unknown")
    consts = {k: int(v) for k, v in data.get("constants", {}).items()}
    rs = list(data["residuals"])
    if len(rs) != len(us):
        raise ValueError("a coupled loop needs one residual per unknown")
    L = CoupledLoopN(data.get("name", "coupled loop"), vs, us, [parse_expr(r, names, consts) for r in rs], rs)
    if "band_hint" in data:
        L.__dict__["_band_hint"] = [(int(lo), int(hi)) for lo, hi in data["band_hint"]]
    guess = data.get("guess", data.get("guess_deg"))
    if guess is not None:
        L.__dict__["_guess"] = [u.raw(float(g)) for u, g in zip(us, guess)]
    return L


# ---------------------------------------------------------------------------
# Report
# ---------------------------------------------------------------------------


def report(L: CoupledLoopN) -> str:
    c = L.certs or L.certify()
    lines = [f"coupled loop ({L.n} unknowns): {L.name}"]
    for v in L.vars:
        if v.kind == "half_tan":
            lines.append(f"  {v.label:<16}: {v.deg[0]:g} to {v.deg[1]:g} deg, as {v.scale}*tan(theta/2) in [{v.lo}, {v.hi}]")
        else:
            lines.append(f"  {v.label:<16}: [{v.lo}, {v.hi}] um")
    band = c["band"]
    ok = c["exclusion"] is not None and c["unique"] is not None and left_inv_ok(L.C, len(L.F), c["D"], c["s"])
    lin = L.linearized()
    for j, u in enumerate(L.unknowns):
        lo, hi = band[j]
        if u.kind == "half_tan":
            lines.append(f"  {u.label:<16}: branch {u.branch_deg[0]:g} to {u.branch_deg[1]:g} deg")
        else:
            lines.append(f"  {u.label:<16}: branch [{u.branch[0]}, {u.branch[1]}] um")
        if ok:
            lines.append(f"    certified     : [{u.display(lo):.4f} {u.unit}, {u.display(hi):.4f} {u.unit}]")
            lines.append(f"    linearized    : [{u.display(lin[j][0]):.4f} {u.unit}, {u.display(lin[j][1]):.4f} {u.unit}]"
                         "  (estimate, not a bound)")
    if ok:
        lines.append("  uniqueness      : one closure per build on the branch")
        n_ok = sum(1 for w in c["witness"] if w[4] is not None)
        lines.append(f"  attained        : {n_ok} of {2 * L.n} band ends shown by builds with a Miranda box")
        lines.append(f"  certificate     : {c['exclusion'].leaves()} exclusion leaves, {c['unique'].leaves()} uniqueness leaves")
    lines.append(f"  verdict         : {'PASS' if ok else 'FAIL (no certificate found)'}")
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


def _xproof(c: XCert, names: list[str], comb_: str) -> str:
    it = iter(names)

    def go(t: XCert) -> str:
        if t.kind != "split" or t.leaves() <= CHUNK:
            return next(it)
        return f"({comb_} {go(t.l)} {go(t.r)})"

    return go(c)


def _box_expr(base: str, path: tuple) -> str:
    out = base
    for i, m, side in path:
        out = f"({side} {out} {i} ({m}))"
    return out


def _plist(p: list[int]) -> str:
    return "[" + ", ".join(str(x) for x in p) + "]"


def _mat(M: list[list[int]]) -> str:
    return "[" + ", ".join(_plist(r) for r in M) + "]"


def _ivs(b: list[tuple[int, int]]) -> str:
    return box_to_lean(list(b))


def example_modules(examples: list[tuple[str, CoupledLoopN, str]], certs_ns: str = "CoupledNCerts",
                    ex_ns: str = "CoupledNExamples") -> tuple[str, str]:
    certs = [
        "/-",
        f"# TolStack.{certs_ns}",
        "",
        "GENERATED by `python3 scripts/gen_coupledn.py`; do not edit. Trees for the",
        "Stage 1J worked examples. Split points and leaf labels are search hints, not",
        "claims: the checkers accept any tree under which every leaf passes.",
        "-/",
        "import TolStack.CoupledN",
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
        "GENERATED by `python3 scripts/gen_coupledn.py` from `examples/*_coupledn.json`;",
        "do not edit. Stage 1J worked examples: loops with any number of coupled unknowns.",
        "",
        "For each loop: every closure on the branch lies in the band box, a build has",
        "at most one closure there, the combinations have a checked left inverse, and",
        "integer builds carry Poincaré–Miranda face conditions on small boxes at the",
        "band's ends. All at every rational point.",
        "-/",
        f"import TolStack.{certs_ns}",
        "",
        "namespace TolStack",
        f"namespace {ex_ns}",
        "",
        "open Interval Implicit Coupled CoupledN LoopN",
        "",
    ]
    for ident, L, doc in examples:
        c = L.certs or L.certify()
        band = c["band"]
        xc, uc = c["exclusion"], c["unique"]
        assert xc is not None and uc is not None, ident
        assert L.check_exclusion(band, xc) and L.check_unique(band, uc), ident
        assert left_inv_ok(L.C, len(L.F), c["D"], c["s"]), ident
        assert L.well_formed(), ident
        bl = _ivs(band)
        skel, chunks = _xchunks(xc)
        names = []
        for k, (_, sub) in enumerate(chunks):
            certs.append(f"def {ident}Excl_{k} : XCert :=\n  {xcert_to_lean(sub)}\n")
            names.append(f"{ident}Excl_{k}")
        it = iter(names)
        certs.append(f"def {ident}Excl : XCert :=\n  {''.join(next(it) if ch == '@' else ch for ch in skel)}\n")
        certs.append(f"def {ident}Pairs : Cert :=\n  {cert_to_lean(uc)}\n")
        fs = ",\n    ".join(expr_to_lean(f) for f in L.F)
        ex += [
            f"/-- {doc} -/",
            f"def {ident} : LoopN :=",
            f"  ⟨[{fs}],",
            f"   {box_to_lean(L.inp)},",
            f"   {box_to_lean(L.br)},",
            f"   {_mat(L.C)}⟩",
            "",
            f"/-- The claimed band, one interval per unknown. -/",
            f"def {ident}Band : List Iv := {bl}",
            "",
            f"/-- In-range builds for `{ident}`: the input box, any angle inputs rounded inward. -/",
            f"def {ident}Inner : Box := {box_to_lean(L.xinner)}",
            "",
            f"/-- The in-range builds are builds of the proved box. -/",
            f"theorem {ident}_inner_sub : boxSub {ident}Inner {ident}.inp = true := by decide",
            "",
        ]
        tnames = []
        base = f"{ident}.bx"
        B = f"({ident}.bandBox {ident}Band)"
        for k, (path, _) in enumerate(chunks):
            tn = f"{ident}_excl_{k}"
            tnames.append(tn)
            ex += [
                f"private theorem {tn} : {ident}.checkX {B}",
                f"    {_box_expr(base, path)}",
                f"    {certs_ns}.{ident}Excl_{k} = true := by decide +kernel",
                "",
            ]
        conds = [f"(q * ({lo}) ≤ pget m {L.p + j} ∧ pget m {L.p + j} ≤ q * ({hi}))" for j, (lo, hi) in enumerate(band)]
        eqs = " ∧ ".join(f"pget m₁ {L.p + j} = pget m₂ {L.p + j}" for j in range(L.n))
        ex += [
            f"private theorem {ident}_excl : {ident}.checkX {B} {base} {certs_ns}.{ident}Excl = true :=",
            f"  {_xproof(xc, tnames, f'{ident}.checkX_split')}",
            "",
            f"private theorem {ident}_pairs : checkTree {ident}.domLeaf ({ident}.pairBox {ident}Band)",
            f"    {certs_ns}.{ident}Pairs = true := by decide +kernel",
            "",
            f"/-- The band and uniqueness certificates, checked. -/",
            f"theorem {ident}_facts : {ident}.Facts {ident}Band :=",
            f"  facts_of_parts (by decide) (by decide) {ident}_excl {ident}_pairs",
            "",
            f"/-- **Every closure lies in the band**, every unknown, at every rational point. -/",
            f"theorem {ident}_band {{q : Int}} {{m : List Int}} (h : {ident}.Closes q m) :",
            "    " + " ∧\n      ".join(conds) + " := by",
            f"  have b := closure_mem_band {ident}_facts h",
            "  exact " + "⟨" + ", ".join(f"b {j} (by decide)" for j in range(L.n)) + "⟩",
            "",
            f"/-- **One closure per build** on the branch. -/",
            f"theorem {ident}_unique {{q : Int}} {{m₁ m₂ : List Int}} (h₁ : {ident}.Closes q m₁)",
            f"    (h₂ : {ident}.Closes q m₂) (hx : ∀ k, k < {L.p} → pget m₁ k = pget m₂ k) :",
            f"    {eqs} := by",
            f"  have u := closure_unique {ident}_facts h₁ h₂ hx",
            "  exact " + "⟨" + ", ".join(f"u {j} (by decide)" for j in range(L.n)) + "⟩",
            "",
            f"/-- The combinations lose nothing: `D C = s I` with `s ≠ 0`. -/",
            f"theorem {ident}_leftInv : {ident}.leftInv {_mat(c['D'])} ({c['s']}) = true := by decide",
            "",
        ]
        for j, side, w, y, mb, cs in c["witness"]:
            if mb is None:
                continue
            tag = f"{side}{j + 1}"
            for fi, t in enumerate(cs):
                certs.append(f"def {ident}Face_{tag}_{fi} : Cert :=\n  {cert_to_lean(t)}\n")
            pairs = ", ".join(f"({certs_ns}.{ident}Face_{tag}_{2 * i}, {certs_ns}.{ident}Face_{tag}_{2 * i + 1})"
                              for i in range(L.n))
            end = "low" if side == "lo" else "high"
            boxdoc = " × ".join(f"[{lo}, {hi}]" for lo, hi in mb)
            ex += [
                f"/-- An in-range build at the {end} end of unknown {j + 1}. -/",
                f"def {ident}Build_{tag} : List Int := {_plist(w)}",
                "",
                f"theorem {ident}_build_{tag} : inputsIn {ident}Inner {ident}Build_{tag} = true := by decide",
                "",
                f"/-- **Miranda box at the {end} end of unknown {j + 1}**: the face conditions for a",
                f"closure of this build in `{boxdoc}`. -/",
                f"theorem {ident}_miranda_{tag} : {ident}.Miranda {ident}Build_{tag} {_ivs(mb)} :=",
                f"  miranda_of_check (cs := [{pairs}])",
                "    (by decide +kernel)",
                "",
            ]
    certs += [f"end {certs_ns}", "end TolStack", ""]
    ex += [f"end {ex_ns}", "end TolStack", ""]
    return "\n".join(certs), "\n".join(ex)
