"""Tests for Stage 1J loops with any number of coupled unknowns (tolstack.coupledn).

Parity: the exclusion checker, the diagonal-dominance leaf test, the
combinations and the face checks are the same functions as
TolStack/CoupledN.lean, so a tree accepted here is accepted by the kernel.
Properties: the n-step slope identity holds exactly; the integer left inverse
is exact; the worked examples agree with independent closed-form solutions
(trilateration for the seated ball, a 3 by 3 linear solve per angle for the
located plate), at random builds and at every corner build; and the
Poincare-Miranda paper step holds numerically (each witness build's closure
lies in its Miranda box).
"""

from __future__ import annotations

import itertools
import json
import math
import os
import random
import subprocess
import sys
import unittest
from pathlib import Path

from tolstack import coupledn
from tolstack.coupledn import CoupledLoopN, UnknownN, adjugate, comb, left_inv_ok, mag, mig
from tolstack.implicit import eval_int
from tolstack.loop import Var, var

ROOT = Path(__file__).resolve().parents[2]
EX = ROOT / "examples"


def load(name: str) -> CoupledLoopN:
    L = coupledn.parse_coupled_n(json.loads((EX / name).read_text()))
    L.certify()
    return L


# ---------------------------------------------------------------------------
# Independent closed forms
# ---------------------------------------------------------------------------


def _sub(a, b):
    return [x - y for x, y in zip(a, b)]


def _dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def _scale(a, k):
    return [x * k for x in a]


def _cross(a, b):
    return [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]]


def trilaterate(X1, Y1, X2, Y2, X3, Y3, r1, r2, r3, R):
    """Centre of a ball of radius R touching three balls of radii r_i whose
    centres are (X_i, Y_i, r_i): the classical trilateration closed form, the
    upper of its two roots. No Newton, no intervals."""
    P = [[X1, Y1, r1], [X2, Y2, r2], [X3, Y3, r3]]
    d1, d2, d3 = R + r1, R + r2, R + r3
    e12 = _sub(P[1], P[0])
    d = math.sqrt(_dot(e12, e12))
    ex = _scale(e12, 1 / d)
    e13 = _sub(P[2], P[0])
    i = _dot(ex, e13)
    t = _sub(e13, _scale(ex, i))
    ey = _scale(t, 1 / math.sqrt(_dot(t, t)))
    j = _dot(ey, e13)
    ez = _cross(ex, ey)
    a = (d1 * d1 - d2 * d2 + d * d) / (2 * d)
    b = (d1 * d1 - d3 * d3 + i * i + j * j) / (2 * j) - i * a / j
    c = math.sqrt(d1 * d1 - a * a - b * b)
    pts = [[P[0][k] + a * ex[k] + b * ey[k] + s * c * ez[k] for k in range(3)] for s in (1, -1)]
    return max(pts, key=lambda p: p[2])


def solve3(A, b):
    """Cramer's rule, 3 by 3."""
    def det(M):
        return (M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
                - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
                + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]))
    D = det(A)
    out = []
    for k in range(3):
        M = [list(r) for r in A]
        for r in range(3):
            M[r][k] = b[r]
        out.append(det(M) / D)
    return out


def plate_pose(ax, ay, ra, bx, by, rb, cx, cy, rc):
    """Pose (x, y, theta) of a plate whose bottom edge rests on pins A and B
    and whose left edge rests on pin C. For a fixed theta the two edge lines
    are linear in (x, y); theta comes from the condition that the bottom edge
    is tangent to both A and B, which is closed form:
    -(Px - x) s + (Py - y) c + r = 0 for A and B gives
    (By - Ay) c - (Bx - Ax) s = ra - rb."""
    dx, dy = bx - ax, by - ay
    L = math.hypot(dx, dy)
    phi = math.atan2(dy, dx)
    # c * dy - s * dx = L * sin(phi - theta) = ra - rb
    th = phi - math.asin((ra - rb) / L)
    c, s = math.cos(th), math.sin(th)
    # bottom edge through A: -(ax - x) s + (ay - y) c + ra = 0
    # left edge through C:   (cx - x) c + (cy - y) s + rc = 0
    A = [[s, -c, 0.0], [-c, -s, 0.0], [0.0, 0.0, 1.0]]
    rhs = [-(-ax * s + ay * c + ra), -(cx * c + cy * s + rc), th]
    x, y, _ = solve3(A, rhs)
    return x, y, th


# ---------------------------------------------------------------------------
# Algebra
# ---------------------------------------------------------------------------


def _tiny_loop(F, p, n, C):
    vs = [Var(f"x{k}", f"x{k}", 0, -5, 5) for k in range(p)]
    us = [UnknownN(f"y{j}", f"y{j}", (-5, 5)) for j in range(n)]
    return CoupledLoopN("t", vs, us, F, ["?"] * len(F), C)


class Algebra(unittest.TestCase):
    def test_n_step_slopes_telescope(self):
        """g(y') - g(y) = sum_j h_j * slope_j at the joint point, exactly, for
        three unknowns (`row_sum` before scaling)."""
        rng = random.Random(1)
        x, a, b, c = var(0), var(1), var(2), var(3)
        shapes = [a * b * c + x, a * a - x * b + c * c * c, (a + b) * (b - 2 * c) * x + a * c,
                  a * b + b * c + c * a - 7]
        for _ in range(300):
            e = rng.choice(shapes)
            L = _tiny_loop([e, e, e], 1, 3, [[1, 0, 0], [0, 1, 0], [0, 0, 1]])
            m1 = [rng.randint(-9, 9) for _ in range(4)]
            m2 = [m1[0]] + [rng.randint(-9, 9) for _ in range(3)]
            joint = m1 + m2[1:]
            lhs = eval_int(e, m2) - eval_int(e, m1)
            rhs = sum((m2[1 + j] - m1[1 + j]) * eval_int(L.slope(e, j), joint) for j in range(3))
            self.assertEqual(lhs, rhs)

    def test_adjugate_is_exact_left_inverse(self):
        rng = random.Random(3)
        for n in (1, 2, 3, 4):
            for _ in range(40):
                C = [[rng.randint(-50, 50) for _ in range(n)] for _ in range(n)]
                D, s = adjugate(C)
                if s == 0:
                    self.assertFalse(left_inv_ok(C, n, D, s))
                    continue
                self.assertTrue(left_inv_ok(C, n, D, s))
                D[0][0] += 1
                self.assertFalse(left_inv_ok(C, n, D, s))

    def test_comb_vanishes(self):
        f1, f2, f3 = var(0) - 3, var(1) * var(0) - 6, var(2) + var(0) - 4
        self.assertEqual(eval_int(comb([5, -7, 2], [f1, f2, f3]), [3, 2, 1]), 0)

    def test_mag_mig(self):
        self.assertEqual((mag((-7, 3)), mig((-7, 3))), (7, 0))
        self.assertEqual((mag((2, 9)), mig((2, 9))), (9, 2))
        self.assertEqual((mag((-9, -2)), mig((-9, -2))), (9, 2))

    def test_dominance_implies_unique_numerically(self):
        """The lemma behind `dom_zero`: a strictly diagonally dominant matrix
        has only the zero solution. Random dominant integer matrices are
        nonsingular."""
        rng = random.Random(5)
        for _ in range(200):
            n = rng.randint(1, 5)
            A = [[rng.randint(-9, 9) for _ in range(n)] for _ in range(n)]
            for i in range(n):
                off = sum(abs(A[i][j]) for j in range(n) if j != i)
                A[i][i] = (off + rng.randint(1, 5)) * rng.choice((-1, 1))
            _, s = adjugate(A)
            self.assertNotEqual(s, 0)


# ---------------------------------------------------------------------------
# Worked example 1: a ball seated on three balls
# ---------------------------------------------------------------------------


class Seat(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.L = load("seat_coupledn.json")

    def test_certificates_check(self):
        L, c = self.L, self.L.certs
        self.assertIsNotNone(c["exclusion"])
        self.assertIsNotNone(c["unique"])
        self.assertTrue(L.check_exclusion(c["band"], c["exclusion"]))
        self.assertTrue(L.check_unique(c["band"], c["unique"]))
        self.assertTrue(left_inv_ok(L.C, len(L.F), c["D"], c["s"]))
        self.assertTrue(L.well_formed())

    def test_agrees_with_trilateration(self):
        L, band = self.L, self.L.certs["band"]
        rng = random.Random(2)
        for _ in range(400):
            x = [rng.randint(*v.wbox) for v in L.vars]
            p = trilaterate(*x)
            for j in range(3):
                self.assertTrue(band[j][0] <= p[j] <= band[j][1], (x, p))

    def test_band_is_tight_against_corner_builds(self):
        """Every corner build, solved by trilateration, lies in the band, and
        each band end is the extreme corner's closure rounded outward to the
        micrometre: the tightest integer band there is."""
        L, band = self.L, self.L.certs["band"]
        lo = [math.inf] * 3
        hi = [-math.inf] * 3
        for x in itertools.product(*[(v.lo, v.hi) for v in L.vars]):
            p = trilaterate(*x)
            for j in range(3):
                self.assertTrue(band[j][0] <= p[j] <= band[j][1], (x, p))
                lo[j], hi[j] = min(lo[j], p[j]), max(hi[j], p[j])
        for j in range(3):
            self.assertEqual(band[j][0], math.floor(lo[j]), j)
            self.assertEqual(band[j][1], math.ceil(hi[j]), j)

    def test_residuals_vanish_at_trilateration(self):
        L = self.L
        x = [v.lo for v in L.vars]
        p = trilaterate(*x)
        fs, _ = L._fns()
        for f in fs:
            self.assertLess(abs(f(x + p)), 1e-3 * (L.vars[-1].hi ** 2))

    def test_miranda_boxes_hold_the_closure(self):
        L, band = self.L, self.L.certs["band"]
        for j, side, w, _, mb, cs in L.certs["witness"]:
            self.assertIsNotNone(mb)
            self.assertTrue(L.check_faces(w, mb, cs))
            p = trilaterate(*w)
            for k in range(3):
                self.assertTrue(mb[k][0] <= p[k] <= mb[k][1], (j, side, k, p, mb))
            near = mb[j][1] - band[j][0] if side == "lo" else band[j][1] - mb[j][0]
            self.assertLessEqual(near, 1, (j, side))

    def test_narrower_band_has_no_certificate(self):
        """Pull one band end inside a real closure: the search must fail."""
        L, band = self.L, list(self.L.certs["band"])
        p = trilaterate(*[v.hi if k in (0, 2, 4) else v.lo for k, v in enumerate(L.vars)])
        b = [tuple(t) for t in band]
        b[0] = (b[0][0], math.floor(p[0]) - 1)
        self.assertIsNone(L.find_exclusion(b, max_leaves=1500))

    def test_preconditioning_is_needed(self):
        """Without C the raw slope matrix is far from dominant on the band."""
        L = coupledn.parse_coupled_n(json.loads((EX / "seat_coupledn.json").read_text()))
        L.C = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
        L.__dict__.pop("_S", None)
        self.assertFalse(L.dom_leaf(L.pair_box(self.L.certs["band"])))

    @unittest.skipIf(os.environ.get("PLUMBCERT_MUTATING"), "mutation testing")
    def test_numbers_match_lean(self):
        src = (ROOT / "TolStack" / "CoupledNExamples.lean").read_text()
        b = ", ".join(f"⟨{lo}, {hi}⟩" for lo, hi in self.L.certs["band"])
        self.assertIn(f"def seat3Band : List Iv := [{b}]", src)
        self.assertIn("theorem seat3_facts : seat3.Facts seat3Band", src)


# ---------------------------------------------------------------------------
# Worked example 2: a plate located on three pins
# ---------------------------------------------------------------------------


class Plate(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.L = load("plate_coupledn.json")

    def _pose(self, x):
        return plate_pose(*x)

    def _raw(self, pose):
        u = self.L.unknowns
        return [pose[0], pose[1], u[2].scale * math.tan(pose[2] / 2)]

    def test_certificates_check(self):
        L, c = self.L, self.L.certs
        self.assertTrue(L.check_exclusion(c["band"], c["exclusion"]))
        self.assertTrue(L.check_unique(c["band"], c["unique"]))
        self.assertTrue(left_inv_ok(L.C, len(L.F), c["D"], c["s"]))

    def test_agrees_with_closed_form(self):
        L, band = self.L, self.L.certs["band"]
        rng = random.Random(4)
        builds = [[rng.randint(*v.wbox) for v in L.vars] for _ in range(300)]
        builds += [list(x) for x in itertools.product(*[(v.lo, v.hi) for v in L.vars])]
        lo = [math.inf] * 3
        hi = [-math.inf] * 3
        for x in builds:
            y = self._raw(self._pose(x))
            for j in range(3):
                self.assertTrue(band[j][0] <= y[j] <= band[j][1], (x, y))
                lo[j], hi[j] = min(lo[j], y[j]), max(hi[j], y[j])
        for j in range(3):
            self.assertEqual(band[j][0], math.floor(lo[j]), j)
            self.assertEqual(band[j][1], math.ceil(hi[j]), j)

    def test_miranda_boxes_hold_the_closure(self):
        L = self.L
        for j, side, w, _, mb, cs in L.certs["witness"]:
            self.assertIsNotNone(mb)
            self.assertTrue(L.check_faces(w, mb, cs))
            y = self._raw(self._pose(w))
            for k in range(3):
                self.assertTrue(mb[k][0] <= y[k] <= mb[k][1], (j, side, k, y, mb))
            band = L.certs["band"]
            near = mb[j][1] - band[j][0] if side == "lo" else band[j][1] - mb[j][0]
            self.assertLessEqual(near, 1, (j, side))

    @unittest.skipIf(os.environ.get("PLUMBCERT_MUTATING"), "mutation testing")
    def test_numbers_match_lean(self):
        src = (ROOT / "TolStack" / "CoupledNExamples.lean").read_text()
        b = ", ".join(f"⟨{lo}, {hi}⟩" for lo, hi in self.L.certs["band"])
        self.assertIn(f"def plate3Band : List Iv := [{b}]", src)


class TwoUnknowns(unittest.TestCase):
    def test_general_checker_reproduces_stage_1i(self):
        """The Stage 1I four-bar, read as a loop with n = 2 and certified by
        the general checker (diagonal dominance, no determinant): the same
        bands as Stage 1I's 2 by 2 determinant certificate, to the unit."""
        from tolstack import coupled
        data = json.loads((EX / "fourbar_coupled.json").read_text())
        two = coupled.parse_coupled(json.loads(json.dumps(data)))
        two.certify()
        data["type"] = "coupled_loop_n"
        L = coupledn.parse_coupled_n(data)
        c = L.certify()
        self.assertTrue(L.check_exclusion(c["band"], c["exclusion"]))
        self.assertTrue(L.check_unique(c["band"], c["unique"]))
        self.assertTrue(left_inv_ok(L.C, len(L.F), c["D"], c["s"]))
        self.assertEqual([t for b in c["band"] for t in b], list(two.certs["band"]))


class Cli(unittest.TestCase):
    def test_exit_code(self):
        for f in ("seat_coupledn.json", "plate_coupledn.json"):
            r = subprocess.run([sys.executable, "-m", "tolstack", "--quiet", str(EX / f)],
                               cwd=ROOT / "python", capture_output=True)
            self.assertEqual(r.returncode, 0, f)


if __name__ == "__main__":
    unittest.main()
