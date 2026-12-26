"""Stage 1K: a part on fixed locating pins, located by a datum reference frame.

A bracket is datumed `A|B|C`: primary `A` the face it sits on, secondary `B`
a round hole, tertiary `C` a slot. Its pattern holes are toleranced in that
frame, with `B` and `C` regardless of material boundary, so the frame is the
axis of `B` and the centre line of `C`. A fixture (or a mating plate) holds
the bracket on a fixed round pin in `B` and a fixed diamond pin in `C`. The
pins cannot grow to fit each bracket, so a bracket whose `B` is larger than
its pin slides, one whose slot is wider than its pin turns, and the frame
moves in the fixture. This module mirrors `TolStack/Region.lean` and
`TolStack/Frame.lean`:

* **The region.** A pose is the frame origin `(x, y)` and the rotation, as
  `t = S tan(theta/2)`. It is possible when pin `B` fits hole `B` and the
  diamond pin's centre, read in the bracket's frame, is within half the slot
  clearance of the slot centre line: three polynomial inequalities, at the
  largest hole and slot the drawing allows.
* **The claim.** For each pattern hole at basic `(a, b)`, the pose moves that
  point by less than `Z / 2`, at every possible pose.
* **The certificate.** A split tree whose leaves carry integer weights for the
  target and the constraints; a leaf passes when `mu T + sum lambda_i g_i`
  (with `mu >= 0`, `lambda_i <= 0`) is positive on it by Stage 1H's centred
  bound. Weights near the worst pose are Karush-Kuhn-Tucker multipliers read
  at the leaf's centre. They are search hints: Lean believes only its own
  check.

The numerics here (the worst pose, the multipliers, the witness poses) are
untrusted. Every claim the report prints is checked in Lean from the same
JSON, and the tests cross-check it with an independent trigonometric pose
model.
"""

from __future__ import annotations

import itertools
import math
from dataclasses import dataclass, field
from fractions import Fraction
from typing import Any

from .coupledn import comb, solve_linear
from .implicit import Centred, compile_float, eval_int
from .loop import Box, Expr, const, derivative, eval_s, expr_to_lean, var

# Lengths are integers in units of 10 nm; the half-angle tangent is scaled by S.
UNITS_PER_MM = 100_000
S_TAN = 10 ** 8

# ---------------------------------------------------------------------------
# Expressions, mirroring TolStack.Frame exactly (same tree shapes)
# ---------------------------------------------------------------------------


def _add(a: Expr, b: Expr) -> Expr:
    return Expr("add", a=a, b=b)


def _mul(a: Expr, b: Expr) -> Expr:
    return Expr("mul", a=a, b=b)


def _neg(a: Expr) -> Expr:
    return Expr("neg", a=a)


VX, VY, VT = var(0), var(1), var(2)


def eD(S: int) -> Expr:
    return _add(const(S * S), _mul(VT, VT))


def eCs(S: int) -> Expr:
    return _add(const(S * S), _neg(_mul(VT, VT)))


def eSn(S: int) -> Expr:
    return _mul(const(2 * S), VT)


def eP(S: int, L: int) -> Expr:
    return _add(_mul(_neg(eSn(S)), _add(const(L), _neg(VX))), _neg(_mul(VY, eCs(S))))


def gB(kB: int) -> Expr:
    return _add(const(kB * kB), _neg(_add(_mul(const(4), _mul(VX, VX)), _mul(const(4), _mul(VY, VY)))))


def gC1(S: int, L: int, kC: int) -> Expr:
    return _add(_mul(const(kC), eD(S)), _neg(_mul(const(2), eP(S, L))))


def gC2(S: int, L: int, kC: int) -> Expr:
    return _add(_mul(const(kC), eD(S)), _mul(const(2), eP(S, L)))


def eWx(S: int, a: int, b: int) -> Expr:
    return _add(_add(_mul(const(-2 * a), _mul(VT, VT)), _mul(const(-2 * S * b), VT)), _mul(VX, eD(S)))


def eWy(S: int, a: int, b: int) -> Expr:
    return _add(_add(_mul(const(2 * S * a), VT), _mul(const(-2 * b), _mul(VT, VT))), _mul(VY, eD(S)))


def target(S: int, a: int, b: int, Z: int) -> Expr:
    wx, wy = eWx(S, a, b), eWy(S, a, b)
    return _add(_mul(const(Z * Z), _mul(eD(S), eD(S))),
                _neg(_add(_mul(const(4), _mul(wx, wx)), _mul(const(4), _mul(wy, wy)))))


# ---------------------------------------------------------------------------
# The region checker, mirroring TolStack.Region exactly
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class LCert:
    w: tuple[int, ...] | None = None  # leaf weights, or None for a split
    split: tuple[int, int] | None = None
    l: "LCert | None" = None
    r: "LCert | None" = None

    def leaves(self) -> int:
        return 1 if self.split is None else self.l.leaves() + self.r.leaves()


def lcert_to_lean(c: LCert) -> str:
    if c.split is None:
        return "(.leaf [" + ", ".join(f"({v})" if v < 0 else str(v) for v in c.w) + "])"
    i, m = c.split
    return f"(.split {i} ({m}) {lcert_to_lean(c.l)} {lcert_to_lean(c.r)})"


def w_ok(w: tuple[int, ...], ncons: int) -> bool:
    """`Region.wOk`."""
    return len(w) == ncons + 1 and w[0] >= 0 and all(c <= 0 for c in w[1:])


def _halves(bx: Box, i: int, m: int) -> tuple[Box, Box]:
    lo, hi = bx[i]
    lb, ub = list(bx), list(bx)
    lb[i], ub[i] = (lo, m), (m, hi)
    return lb, ub


@dataclass
class Region:
    bx: Box
    cons: list[Expr]

    def lag_expr(self, T: Expr, w: tuple[int, ...]) -> Expr:
        return comb(list(w), [T] + self.cons)

    def lag_leaf(self, T: Expr, w: tuple[int, ...], b: Box, cache: dict | None = None) -> bool:
        """`Region.lagLeaf`, exactly."""
        if not w_ok(w, len(self.cons)):
            return False
        key = tuple(w)
        if cache is not None and key in cache:
            ce = cache[key]
        else:
            ce = Centred(self.lag_expr(T, w), len(b))
            if cache is not None:
                cache[key] = ce
        return ce.leaf_pos(b)

    def check(self, T: Expr, c: LCert, b: Box | None = None, cache: dict | None = None) -> bool:
        """`Region.checkL`, exactly."""
        b = self.bx if b is None else b
        cache = {} if cache is None else cache
        if c.split is None:
            return self.lag_leaf(T, c.w, b, cache)
        i, m = c.split
        lb, ub = _halves(b, i, m) if i < len(b) else (b, b)
        return self.check(T, c.l, lb, cache) and self.check(T, c.r, ub, cache)


# ---------------------------------------------------------------------------
# The locating scheme and the bracket
# ---------------------------------------------------------------------------


def _u(mm: float) -> int:
    """mm to integer units of 10 nm (the drawing's numbers are exact there)."""
    v = round(mm * UNITS_PER_MM)
    if abs(v - mm * UNITS_PER_MM) > 1e-6:
        raise ValueError(f"{mm} mm is not a whole number of 10 nm units")
    return v


@dataclass
class Hole:
    label: str
    a: int
    b: int


@dataclass
class Bracket:
    name: str
    dB: tuple[int, int]      # datum hole B size band
    pB: int                  # round pin diameter
    wC: tuple[int, int]      # datum slot C width band
    pC: int                  # diamond pin land width
    L: int                   # pin spacing
    branch_deg: float        # |theta| <= branch_deg
    size: tuple[int, int]    # pattern hole size band
    tp: int                  # position tolerance at MMC (diameter)
    holes: list[Hole]
    studs: list[int]
    S: int = S_TAN
    hints: list[int] | None = None
    certs: dict[str, Any] = field(default_factory=dict)

    # -- the scheme, as in TolStack.Frame.Scheme --
    @property
    def kB(self) -> int:
        return self.dB[1] - self.pB

    @property
    def kC(self) -> int:
        return self.wC[1] - self.pC

    @property
    def T1(self) -> int:
        """Branch on t = S tan(theta/2), rounded outward."""
        return math.ceil(self.S * math.tan(math.radians(self.branch_deg) / 2))

    @property
    def region(self) -> Region:
        return Region([(-self.kB, self.kB), (-self.kB, self.kB), (-self.T1, self.T1)],
                      [gB(self.kB), gC1(self.S, self.L, self.kC), gC2(self.S, self.L, self.kC)])

    @property
    def vc(self) -> int:
        """Virtual condition of the pattern holes."""
        return self.size[0] - self.tp

    # -- untrusted numerics, in the trigonometric model --
    def pose_c(self, tx: float, ty: float, sigma: float) -> float | None:
        """Rotation that puts the diamond pin at offset `sigma` from the slot
        centre line, for frame origin (tx, ty): solves
        -(L - tx) sin th - ty cos th = sigma in closed form."""
        A, B = self.L - tx, ty
        r = math.hypot(A, B)
        if abs(sigma) > r:
            return None
        # A sin th + B cos th = -sigma  =>  r sin(th + phi) = -sigma, phi = atan2(B, A)
        return math.asin(-sigma / r) - math.atan2(B, A)

    def move(self, a: float, b: float, tx: float, ty: float, th: float) -> tuple[float, float]:
        c, s = math.cos(th), math.sin(th)
        return c * a - s * b - a + tx, s * a + c * b - b + ty

    def worst(self, h: Hole, n: int = 4000) -> tuple[float, tuple[float, float, float]]:
        """Largest move of basic point h over the possible poses: B on its pin
        at full clearance, the slot at full clearance on either side."""
        cB, cC = self.kB / 2, self.kC / 2
        best = (-1.0, (0.0, 0.0, 0.0))

        def val(phi: float, sg: float):
            tx, ty = cB * math.cos(phi), cB * math.sin(phi)
            th = self.pose_c(tx, ty, sg * cC)
            wx, wy = self.move(h.a, h.b, tx, ty, th)
            return math.hypot(wx, wy), (tx, ty, th)

        for sg in (-1.0, 1.0):
            for k in range(n):
                v = val(2 * math.pi * k / n, sg)
                if v[0] > best[0]:
                    best = (v[0], v[1], sg, 2 * math.pi * k / n)
        _, _, sg, phi = best
        lo, hi = phi - 2 * math.pi / n, phi + 2 * math.pi / n
        for _ in range(100):  # golden section on phi
            m1, m2 = lo + (hi - lo) * 0.382, lo + (hi - lo) * 0.618
            if val(m1, sg)[0] < val(m2, sg)[0]:
                lo = m1
            else:
                hi = m2
        v = val((lo + hi) / 2, sg)
        return v[0], v[1]

    def claim(self, h: Hole) -> int:
        """Z: the move bound, doubled, rounded up to 0.1 um (10 units) with
        at least 2 units of room."""
        if self.hints is not None:
            return self.hints[self.holes.index(h)]
        m, _ = self.worst(h)
        return 10 * math.ceil((2 * m + 2) / 10)

    def b_only(self) -> int:
        """The usual datum-shift allowance: hole B's clearance, no rotation."""
        return self.kB

    def linear(self, h: Hole) -> float:
        """The linear add: B's clearance plus the rotation both clearances
        allow, times the hole's distance from B (diametral)."""
        return self.kB + (self.kB + self.kC) * math.hypot(h.a, h.b) / self.L

    # -- certificate search (untrusted) --
    def _grads(self, T: Expr):
        exprs = [T] + self.region.cons
        fs = [[compile_float(derivative(e, i)) for i in range(3)] for e in exprs]
        return fs

    def find_region(self, T: Expr, max_leaves: int = 20000) -> LCert | None:
        R = self.region
        ncons = len(R.cons)
        cache: dict = {}
        grads = self._grads(T)
        budget = [max_leaves]
        plain = [tuple([1] + [0] * ncons)] + [tuple([0] + [-1 if j == k else 0 for j in range(ncons)])
                                             for k in range(ncons)]
        scale = [R.bx[0][1] - R.bx[0][0], R.bx[1][1] - R.bx[1][0], 2 * max(1, self.kC) * self.S // self.L]

        def lag_weights(bx: Box) -> list[tuple[int, ...]]:
            m = [(a + b) / 2 for a, b in bx]
            gT = [g(m) for g in grads[0]]
            G = [[g(m) for g in grads[k + 1]] for k in range(ncons)]
            out = []
            for r in range(1, ncons + 1):
                for sub in itertools.combinations(range(ncons), r):
                    # least squares: gT = sum_k lam_k G_k over the subset
                    A = [[sum(G[i][d] * G[j][d] for d in range(3)) for j in sub] for i in sub]
                    rhs = [sum(G[i][d] * gT[d] for d in range(3)) for i in sub]
                    lam = solve_linear(A, rhs)
                    if lam is None or any(v < 0 for v in lam):
                        continue
                    res = [gT[d] - sum(l * G[k][d] for l, k in zip(lam, sub)) for d in range(3)]
                    full = [0.0] * ncons
                    for l, k in zip(lam, sub):
                        full[k] = l
                    out.append((sum(v * v for v in res), tuple([1] + [-int(round(v)) for v in full])))
            out.sort(key=lambda z: z[0])
            return [w for _, w in out[:3]]

        def go(bx: Box, depth: int) -> LCert | None:
            for w in plain:
                if R.lag_leaf(T, w, bx, cache):
                    return LCert(w=w)
            for w in lag_weights(bx):
                if R.lag_leaf(T, w, bx, cache):
                    return LCert(w=w)
            if depth > 80 or budget[0] <= 0:
                return None
            i = max(range(3), key=lambda k: (bx[k][1] - bx[k][0]) / scale[k])
            a, b = bx[i]
            if b - a < 2:
                return None
            m = (a + b) // 2
            lb, ub = _halves(bx, i, m)
            budget[0] -= 1
            cl = go(lb, depth + 1)
            if cl is None:
                return None
            cr = go(ub, depth + 1)
            if cr is None:
                return None
            return LCert(split=(i, m), l=cl, r=cr)

        return go(R.bx, 0)

    # -- exact checks at rational points, as Lean states them --
    def Dq(self, q: int, t: int) -> int:
        return self.S * self.S * q * q + t * t

    def Cq(self, q: int, t: int) -> int:
        return self.S * self.S * q * q - t * t

    def Snq(self, q: int, t: int) -> int:
        return 2 * self.S * q * t

    def Pq(self, q: int, x: int, y: int, t: int) -> int:
        return -(2 * self.S * t) * (self.L * q - x) * q - y * self.Cq(q, t)

    def b_fits(self, dB: int, q: int, x: int, y: int) -> bool:
        return self.pB <= dB and 4 * (x * x + y * y) <= (dB - self.pB) ** 2 * q * q

    def c_fits(self, wC: int, q: int, x: int, y: int, t: int) -> bool:
        k = (wC - self.pC) * q * self.Dq(q, t)
        return self.pC <= wC and -k <= 2 * self.Pq(q, x, y, t) <= k

    def in_branch(self, q: int, t: int) -> bool:
        return -self.T1 * q <= t <= self.T1 * q

    def off(self, h: Hole, q: int, x: int, y: int, t: int, ux: int, uy: int) -> tuple[int, int]:
        """`offX`, `offY`: the landing offset from basic, over q * Dq."""
        D, C, Sn = self.Dq(q, t), self.Cq(q, t), self.Snq(q, t)
        hx, hy = h.a * q + ux, h.b * q + uy
        return C * hx - Sn * hy + x * D - h.a * q * D, Sn * hx + C * hy + y * D - h.b * q * D

    def hole_ok(self, d: int, q: int, ux: int, uy: int) -> bool:
        z = self.tp + (d - self.size[0])
        return self.size[0] <= d <= self.size[1] and 4 * (ux * ux + uy * uy) <= z * z * q * q

    def stud_enters(self, h: Hole, ds: int, d: int, q: int, x: int, y: int, t: int, ux: int, uy: int) -> bool:
        ox, oy = self.off(h, q, x, y, t, ux, uy)
        qD = q * self.Dq(q, t)
        return ds <= d and 4 * (ox * ox + oy * oy) <= (d - ds) ** 2 * qD * qD

    # -- witnesses --
    WQ = 1000

    def witness_pose(self, h: Hole) -> tuple[int, int, int, int]:
        """A rational pose (q, x, y, t), fitting at the largest B and slot,
        near the worst pose; shrunk inward until it fits exactly."""
        _, (tx, ty, th) = self.worst(h)
        q = self.WQ
        for k in range(1, 200):
            f = 1 - k * 1e-6
            ttx, tty = tx * f, ty * f
            sg = 1.0 if (-(self.L - tx) * math.sin(th) - ty * math.cos(th)) > 0 else -1.0
            th2 = self.pose_c(ttx, tty, sg * f * self.kC / 2)
            x, y = round(ttx * q), round(tty * q)
            t = round(self.S * math.tan(th2 / 2) * q)
            if (self.b_fits(self.dB[1], q, x, y) and self.c_fits(self.wC[1], q, x, y, t)
                    and self.in_branch(q, t)):
                return q, x, y, t
        raise RuntimeError("no fitting witness pose found")

    def attained(self, h: Hole, Z: int) -> int:
        """Largest multiple of 10 units below the witness pose's doubled move."""
        q, x, y, t = self.witness_pose(h)
        ox, oy = self.off(h, q, x, y, t, 0, 0)
        qD = q * self.Dq(q, t)
        lvl = Z - 10
        while lvl > 0 and not 4 * (ox * ox + oy * oy) > lvl * lvl * qD * qD:
            lvl -= 10
        return lvl

    def blocking(self, h: Hole, ds: int) -> tuple[int, int, int, int, int, int, int] | None:
        """A conforming bracket, pose and hole (at MMC, its axis at the edge of
        its zone, in the direction the frame moved it) that does not take the
        stud: (q, x, y, t, d, ux, uy)."""
        q, x, y, t = self.witness_pose(h)
        ox, oy = self.off(h, q, x, y, t, 0, 0)
        n = math.hypot(ox, oy)
        if n == 0:
            return None
        # direction of the move, read back in the bracket's frame
        th = 2 * math.atan2(t / q, self.S)
        ex, ey = ox / n, oy / n
        bx, by = math.cos(th) * ex + math.sin(th) * ey, -math.sin(th) * ex + math.cos(th) * ey
        d = self.size[0]
        r = self.tp / 2 * q * (1 - 1e-9)
        ux, uy = math.floor(bx * r) if bx > 0 else math.ceil(bx * r), math.floor(by * r) if by > 0 else math.ceil(by * r)
        if not self.hole_ok(d, q, ux, uy):
            return None
        if self.stud_enters(h, ds, d, q, x, y, t, ux, uy):
            return None
        return q, x, y, t, d, ux, uy

    # -- the whole certificate --
    def certify(self) -> dict[str, Any]:
        out = []
        for h in self.holes:
            Z = self.claim(h)
            T = target(self.S, h.a, h.b, Z)
            c = self.find_region(T)
            att = self.attained(h, Z) if c is not None else None
            out.append({"hole": h, "Z": Z, "cert": c, "attained": att, "pose": self.witness_pose(h)})
        self.certs = {"holes": out}
        return self.certs

    def studs_verdict(self) -> list[tuple[int, bool, Any]]:
        c = self.certs or self.certify()
        res = []
        for ds in self.studs:
            ok = all(e["cert"] is not None and e["Z"] + ds <= self.vc for e in c["holes"])
            blk = None
            if not ok:
                worst = max(c["holes"], key=lambda e: e["Z"])
                blk = (worst["hole"], self.blocking(worst["hole"], ds))
            res.append((ds, ok, blk))
        return res


# ---------------------------------------------------------------------------
# Parsing and report
# ---------------------------------------------------------------------------


def is_frame(data: dict[str, Any]) -> bool:
    return data.get("type") == "datum_frame"


def parse_frame(data: dict[str, Any]) -> Bracket:
    B, C, P = data["datum_B"], data["datum_C"], data["pattern"]
    holes = [Hole(hh.get("label", f"hole {k + 1}"), _u(hh["at"][0]), _u(hh["at"][1]))
             for k, hh in enumerate(P["holes"])]
    br = Bracket(
        name=data.get("name", "bracket"),
        dB=(_u(B["hole"][0]), _u(B["hole"][1])), pB=_u(B["pin"]),
        wC=(_u(C["slot"][0]), _u(C["slot"][1])), pC=_u(C["pin"]), L=_u(C["distance"]),
        branch_deg=float(data.get("branch_deg", 0.5)),
        size=(_u(P["size"][0]), _u(P["size"][1])), tp=_u(P["position"]),
        holes=holes, studs=[_u(s) for s in data.get("studs", [])],
        hints=[int(z) for z in data["claim_hint"]] if "claim_hint" in data else None,
    )
    if not (br.dB[0] <= br.dB[1] and br.pB <= br.dB[0] and br.wC[0] <= br.wC[1] and br.pC <= br.wC[0]):
        raise ValueError("each locating pin must be no larger than its datum feature at MMC")
    return br


def um(v: float) -> str:
    """Units of 10 nm to um, two decimals."""
    return f"{v / 100:.2f} um"


def mm(v: int) -> str:
    return f"{v / UNITS_PER_MM:.3f}"


def report(br: Bracket) -> str:
    c = br.certs or br.certify()
    lines = [f"Datum frame report: {br.name}"]
    lines.append(f"  frame          : A|B|C, B and C regardless of material boundary")
    lines.append(f"  datum B        : hole [{mm(br.dB[0])}, {mm(br.dB[1])}] on a {mm(br.pB)} round pin")
    lines.append(f"  datum C        : slot [{mm(br.wC[0])}, {mm(br.wC[1])}] on a {mm(br.pC)} diamond pin, "
                 f"{mm(br.L)} from B")
    lines.append(f"  pattern        : {len(br.holes)} holes [{mm(br.size[0])}, {mm(br.size[1])}], "
                 f"position dia {mm(br.tp)} at MMC, VC {mm(br.vc)}")
    lines.append(f"  frame moves    : up to {um(br.kB / 2)} at B, rotation within "
                 f"+-{math.degrees(2 * math.atan2(br.T1, br.S)):.2f} deg branch")
    ok_all = True
    for e in c["holes"]:
        h, Z = e["hole"], e["Z"]
        ok = e["cert"] is not None
        ok_all &= ok
        lines.append(f"  {h.label} at ({mm(h.a)}, {mm(h.b)})")
        if ok:
            lines.append(f"    frame shift   : under {um(Z)} (diametral), attained above {um(e['attained'])}")
            lines.append(f"    lands within  : dia {mm(br.tp + Z)} of basic at MMC, "
                         f"dia {mm(br.tp + br.size[1] - br.size[0] + Z)} at LMC")
            lines.append(f"    B-only shift  : {um(br.b_only())}  (translation only, misses the turn)")
            lines.append(f"    linear add    : {um(br.linear(h))}  (conservative)")
            lines.append(f"    certificate   : {e['cert'].leaves()} leaves")
        else:
            lines.append("    no certificate found")
    for ds, ok, blk in br.studs_verdict():
        rule = "PASS" if br.b_only() + ds <= br.vc else "FAIL"
        lines.append(f"  stud {mm(ds)} at basic: {'PASS' if ok else 'FAIL'}   (B-only rule {rule})")
        if blk is not None and blk[1] is not None:
            h, (q, x, y, t, d, ux, uy) = blk
            lines.append(f"    blocked at    : {h.label}, B shifted ({x / q / 100:.2f}, {y / q / 100:.2f}) um, "
                         f"turned {math.degrees(2 * math.atan2(t / q, br.S)) * 3600:.2f} arcsec")
    lines.append(f"  verdict        : {'PASS' if ok_all else 'FAIL (no certificate found)'}")
    return "\n".join(lines)


def ok(br: Bracket) -> bool:
    c = br.certs or br.certify()
    return all(e["cert"] is not None for e in c["holes"])


# ---------------------------------------------------------------------------
# Lean codegen
# ---------------------------------------------------------------------------

CHUNK = 12


def _chunks(c: LCert, path: tuple = ()):
    if c.split is None or c.leaves() <= CHUNK:
        return "@", [(path, c)]
    i, m = c.split
    sl, cl = _chunks(c.l, path + ((i, m, "lower"),))
    sr, cr = _chunks(c.r, path + ((i, m, "upper"),))
    return f"(.split {i} ({m}) {sl} {sr})", cl + cr


def _proof(c: LCert, names: list[str], comb_: str) -> str:
    it = iter(names)

    def go(t: LCert) -> str:
        if t.split is None or t.leaves() <= CHUNK:
            return next(it)
        return f"({comb_} {go(t.l)} {go(t.r)})"

    return go(c)


def _box_expr(base: str, path: tuple) -> str:
    out = base
    for i, m, side in path:
        out = f"({side} {out} {i} ({m}))"
    return out


def _i(v: int) -> str:
    return f"({v})" if v < 0 else str(v)


def example_modules(examples: list[tuple[str, Bracket, str]], certs_ns: str = "FrameCerts",
                    ex_ns: str = "FrameExamples", check_prefix: str | None = "FrameCheck",
                    source: str = "examples/bracket_frame.json") -> dict[str, str]:
    """The Lean modules for these examples, by module name.

    `certs_ns` holds the trees. Each hole's tree is kernel-checked in its own
    module `{check_prefix}{n}` (one per hole, each importing the one before, so
    the build runs them one at a time and each Lean process peaks near 5 GB),
    which ends with that hole's whole-tree theorem. `ex_ns` states the claims.
    With `check_prefix=None` everything goes in `ex_ns` (the CLI's one-file
    output)."""
    certs = [
        "/-",
        f"# TolStack.{certs_ns}",
        "",
        "GENERATED by `python3 scripts/gen_frame.py`; do not edit. Region trees for the",
        "Stage 1K worked example. Split points and leaf weights are search hints, not",
        "claims: the checker accepts any tree under which every leaf passes.",
        "-/",
        "import TolStack.Region",
        "",
        "namespace TolStack",
        f"namespace {certs_ns}",
        "",
        "open Region",
        "",
    ]
    checks: list[list[str]] = []
    ex = [
        "/-",
        f"# TolStack.{ex_ns}",
        "",
        f"GENERATED by `python3 scripts/gen_frame.py` from `{source}`;",
        "do not edit. Stage 1K worked example: a bracket located `A|B|C` on a round pin",
        "and a diamond pin, the frame moving with the sizes of `B` and `C`.",
        "",
        "Lengths are integers in units of 10 nm (0.01 µm); the rotation is",
        "`t = S tan(θ/2)` with `S = 10⁸`. Every claim holds at every rational pose.",
        "-/",
    ]
    ex_imports = [f"import TolStack.{certs_ns}", "import TolStack.Frame"]
    ex_body = [
        "",
        "namespace TolStack",
        f"namespace {ex_ns}",
        "",
        "open Interval Region Frame Position",
        "",
    ]
    schemes: list[str] = []
    for ident, br, doc in examples:
        schemes += [f"/-- {doc} -/", f"def {ident} : Scheme := ⟨{br.S}, {br.L}, {br.kB}, {br.kC}, {br.T1}⟩", ""]

    def check_head(n: int) -> list[str]:
        imp = ([f"import TolStack.{certs_ns}", "import TolStack.Frame"] if n == 1
               else [f"import TolStack.{check_prefix}{n - 1}"])
        return ["/-", f"# TolStack.{check_prefix}{n}", "",
                "GENERATED by `python3 scripts/gen_frame.py`; do not edit. The kernel check of one",
                "hole's region tree, in pieces of at most 12 leaves joined by `checkL_split`.",
                "Each module imports the one before so that the build checks them one at a",
                "time.", "-/"] + imp + ["", "namespace TolStack", f"namespace {ex_ns}", "",
                                        "open Interval Region Frame Position", ""]

    if check_prefix is None:
        ex_body += schemes
    n_check = 0
    for ident, br, doc in examples:
        c = br.certs or br.certify()
        S, L = br.S, br.L
        lo, hi, tp = br.size[0], br.size[1], br.tp
        for k, e in enumerate(c["holes"]):
            h, Z, xc = e["hole"], e["Z"], e["cert"]
            assert xc is not None, (ident, h.label)
            assert br.region.check(target(S, h.a, h.b, Z), xc), (ident, h.label)
            tag = f"{ident}H{k + 1}"
            tgt = f"(target {S} {_i(h.a)} {_i(h.b)} {Z})"
            skel, chunks = _chunks(xc)
            names = []
            for j, (_, sub) in enumerate(chunks):
                certs.append(f"def {tag}_{j} : LCert :=\n  {lcert_to_lean(sub)}\n")
                names.append(f"{tag}_{j}")
            it = iter(names)
            certs.append(f"def {tag} : LCert :=\n  {''.join(next(it) if ch == '@' else ch for ch in skel)}\n")
            if check_prefix is None:
                tgt_lines = ex_body
            else:
                n_check += 1
                tgt_lines = check_head(n_check) + (schemes if n_check == 1 else [])
                checks.append(tgt_lines)
            tnames = []
            base = f"{ident}.region.bx"
            for j, (path, _) in enumerate(chunks):
                tn = f"{ident}_h{k + 1}_{j}"
                tnames.append(tn)
                tgt_lines += [
                    f"private theorem {tn} : {ident}.region.checkL {tgt}",
                    f"    {_box_expr(base, path)}",
                    f"    {certs_ns}.{tag}_{j} = true := by decide +kernel",
                    "",
                ]
            tgt_lines += [
                f"/-- The whole region tree for {h.label} checks: the pieces above, joined. -/",
                f"theorem {ident}_h{k + 1}_cert : {ident}.region.checkL {tgt} {base} {certs_ns}.{tag} = true :=",
                f"  {_proof(xc, tnames, f'{ident}.region.checkL_split')}",
                "",
            ]
            q, x, y, t = e["pose"]
            att = e["attained"]
            ex_body += [
                f"/-- {h.label}, basic `({mm(h.a)}, {mm(h.b)})` mm: at every pose in the region the frame moves",
                f"its basic point by less than `{Z} / 2` units ({Z / 200:.3f} µm). -/",
                f"theorem {ident}_hole{k + 1}_moves {{q x y t : Int}} (h : {ident}.region.Feasible q [x, y, t]) :",
                f"    0 < {tgt}.evalS q [x, y, t] :=",
                f"  Region.pos_of_check {ident}_h{k + 1}_cert h",
                "",
                f"/-- **Where {h.label} lands.** For every bracket with hole `B` and slot `C` within their",
                f"limits, at every pose its pins allow (the right way round), a conforming {h.label} lands",
                f"within `({Z} + z) / 2` of basic in the fixture frame, `z` its own zone at its size. -/",
                f"theorem {ident}_hole{k + 1}_lands {{dB wC d q x y t ux uy : Int}} (hq : 0 < q)",
                f"    (hdB : dB ≤ {br.dB[1]}) (hwC : wC ≤ {br.wC[1]})",
                f"    (hB : BFits dB {br.pB} q x y) (hC : CFits {S} {L} wC {br.pC} q x y t)",
                f"    (ht : -({br.T1} * q) ≤ t ∧ t ≤ {br.T1} * q) (hh : HoleOk {lo} {hi} {tp} d q ux uy) :",
                f"    4 * nsq (offX {S} {_i(h.a)} {_i(h.b)} q x t ux uy) (offY {S} {_i(h.a)} {_i(h.b)} q y t ux uy) ≤",
                f"      ({Z} + ({tp} + (d - {lo}))) * ({Z} + ({tp} + (d - {lo}))) * ((q * Dq {S} q t) * (q * Dq {S} q t)) :=",
                f"  lands (by decide) hq (by decide) (by decide)",
                f"    ({ident}_hole{k + 1}_moves (feasible_of_fits (s := {ident}) (by decide) hq hB hC",
                f"      (by simp only [{ident}]; omega) (by simp only [{ident}]; omega) ht)) hh",
                "",
                f"/-- {h.label} at true position, on a bracket at its largest `B` and slot: this pose moves it",
                f"more than `{att} / 2` units, so the bound is attained to within {(Z - att) / 100:.1f} µm (diametral). -/",
                f"theorem {ident}_hole{k + 1}_attained :",
                f"    BFits {br.dB[1]} {br.pB} {q} {_i(x)} {_i(y)} ∧ CFits {S} {L} {br.wC[1]} {br.pC} {q} {_i(x)} {_i(y)} {_i(t)} ∧",
                f"    (-({br.T1} * {q}) ≤ {_i(t)} ∧ {_i(t)} ≤ {br.T1} * {q}) ∧",
                f"    {att} * {att} * (({q} * Dq {S} {q} {_i(t)}) * ({q} * Dq {S} {q} {_i(t)})) <",
                f"      4 * nsq (offX {S} {_i(h.a)} {_i(h.b)} {q} {_i(x)} {_i(t)} 0 0) (offY {S} {_i(h.a)} {_i(h.b)} {q} {_i(y)} {_i(t)} 0 0) := by",
                "  unfold BFits CFits nsq offX offY placeX placeY Pq Dq Cq Snq; decide",
                "",
            ]
        for ds, okv, blk in br.studs_verdict():
            if okv:
                for k, e in enumerate(c["holes"]):
                    h, Z = e["hole"], e["Z"]
                    ex_body += [
                        f"/-- **A {mm(ds)} mm stud at {h.label}'s basic position always enters**: every",
                        f"conforming bracket, every pose, every conforming hole. -/",
                        f"theorem {ident}_stud{ds}_hole{k + 1} {{dB wC d q x y t ux uy : Int}} (hq : 0 < q)",
                        f"    (hdB : dB ≤ {br.dB[1]}) (hwC : wC ≤ {br.wC[1]})",
                        f"    (hB : BFits dB {br.pB} q x y) (hC : CFits {S} {L} wC {br.pC} q x y t)",
                        f"    (ht : -({br.T1} * q) ≤ t ∧ t ≤ {br.T1} * q) (hh : HoleOk {lo} {hi} {tp} d q ux uy) :",
                        f"    StudEnters {S} {_i(h.a)} {_i(h.b)} {ds} d q x y t ux uy :=",
                        f"  stud_enters (by decide) hq (by decide) (by decide)",
                        f"    ({ident}_hole{k + 1}_moves (feasible_of_fits (s := {ident}) (by decide) hq hB hC",
                        f"      (by simp only [{ident}]; omega) (by simp only [{ident}]; omega) ht)) hh (by decide)",
                        "",
                    ]
            else:
                h, (q, x, y, t, d, ux, uy) = blk
                ex_body += [
                    f"/-- The datum-shift allowance for `B` alone ({mm(br.kB)} mm, no turn) would accept a",
                    f"{mm(ds)} mm stud: `{br.kB} + {ds} ≤ {br.vc}`, the holes' virtual condition. -/",
                    f"theorem {ident}_bOnly_accepts_{ds} : {br.kB} + {ds} ≤ {lo} - {tp} := by decide",
                    "",
                    f"/-- **But a {mm(ds)} mm stud can be blocked.** A conforming bracket (largest `B` and slot),",
                    f"at a pose its pins allow, with {h.label} at MMC and its axis at the edge of its zone:",
                    f"the stud at basic does not enter. -/",
                    f"theorem {ident}_stud{ds}_blocked :",
                    f"    BFits {br.dB[1]} {br.pB} {q} {_i(x)} {_i(y)} ∧ CFits {S} {L} {br.wC[1]} {br.pC} {q} {_i(x)} {_i(y)} {_i(t)} ∧",
                    f"    (-({br.T1} * {q}) ≤ {_i(t)} ∧ {_i(t)} ≤ {br.T1} * {q}) ∧ HoleOk {lo} {hi} {tp} {d} {q} {_i(ux)} {_i(uy)} ∧",
                    f"    ¬ StudEnters {S} {_i(h.a)} {_i(h.b)} {ds} {d} {q} {_i(x)} {_i(y)} {_i(t)} {_i(ux)} {_i(uy)} := by",
                    "  unfold BFits CFits HoleOk StudEnters nsq offX offY placeX placeY Pq Dq Cq Snq; decide",
                    "",
                ]
    certs += [f"end {certs_ns}", "end TolStack", ""]
    if n_check:
        ex_imports = [f"import TolStack.{check_prefix}{n_check}"]
    ex_body += [f"end {ex_ns}", "end TolStack", ""]
    out = {certs_ns: "\n".join(certs)}
    for n, lines in enumerate(checks, 1):
        out[f"{check_prefix}{n}"] = "\n".join(lines + [f"end {ex_ns}", "end TolStack", ""])
    out[ex_ns] = "\n".join(ex + ex_imports + ex_body)
    return out
