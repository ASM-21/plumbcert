"""Tests for Stage 1K, a part located by a datum reference frame on fixed pins
(tolstack.frame).

Parity: the region checker, the expressions and the plain-arithmetic
functions are the same as TolStack/Region.lean and TolStack/Frame.lean, so a
tree accepted here is accepted by the kernel, and the exact evaluations match
the closed forms Lean proves (`eval_gB`, `eval_gC₁`, `eval_target`, ...).
Properties: the rotation is rigid; placing and reading back a point inverts;
every pose a conforming bracket can take is in the region.
Cross-check: an independent float pose model (the frame origin anywhere in
hole B's clearance, the rotation range solved by bisection from the slot, not
the closed form the search uses) agrees with the certified bound at random
builds and at the corner builds, reaches it to within the attained margin,
and confirms the stud verdicts.
"""

from __future__ import annotations

import json
import math
import random
import unittest
from pathlib import Path

from tolstack import frame
from tolstack.loop import eval_s

ROOT = Path(__file__).resolve().parents[2]
EX = ROOT / "examples"

_CACHE: dict[str, frame.Bracket] = {}


def bracket() -> frame.Bracket:
    if "b" not in _CACHE:
        br = frame.parse_frame(json.loads((EX / "bracket_frame.json").read_text()))
        br.certify()
        _CACHE["b"] = br
    return _CACHE["b"]


# --- an independent float model, in units of 10 nm ---------------------------


def slot_offset(br: frame.Bracket, tx: float, ty: float, th: float) -> float:
    """The diamond pin's centre (L, 0), read in the part's frame: its y."""
    px, py = br.L - tx, -ty
    return -math.sin(th) * px + math.cos(th) * py


def theta_range(br: frame.Bracket, tx: float, ty: float, wC: float) -> tuple[float, float] | None:
    """Rotations within the branch where the slot (width wC) still takes its
    pin, by bisection on the slot offset (decreasing in theta here)."""
    c = (wC - br.pC) / 2
    lim = math.radians(br.branch_deg)

    def solve(level: float) -> float:
        lo, hi = -lim, lim
        f = lambda th: slot_offset(br, tx, ty, th) - level  # noqa: E731
        if f(lo) < 0:
            return lo
        if f(hi) > 0:
            return hi
        for _ in range(200):
            m = (lo + hi) / 2
            if f(m) > 0:
                lo = m
            else:
                hi = m
        return (lo + hi) / 2

    a, b = solve(c), solve(-c)
    if a > b:
        return None
    return a, b


def move(a: float, b: float, tx: float, ty: float, th: float) -> tuple[float, float]:
    c, s = math.cos(th), math.sin(th)
    return c * a - s * b + tx - a, s * a + c * b + ty - b


def max_move(br: frame.Bracket, h: frame.Hole, dB: float, wC: float, n_phi: int = 7200) -> float:
    """Largest move of basic point h over the poses, scanning hole B's
    clearance circle (the worst pose is on it) and a few inner rings, and the
    whole rotation range at each origin."""
    best = 0.0
    for ring in (1.0, 0.999, 0.99, 0.9, 0.5, 0.0):
        r = (dB - br.pB) / 2 * ring
        for k in range(n_phi if ring > 0.98 else 360):
            phi = 2 * math.pi * k / (n_phi if ring > 0.98 else 360)
            tx, ty = r * math.cos(phi), r * math.sin(phi)
            rng = theta_range(br, tx, ty, wC)
            if rng is None:
                continue
            for j in range(5):
                th = rng[0] + (rng[1] - rng[0]) * j / 4
                best = max(best, math.hypot(*move(h.a, h.b, tx, ty, th)))
    return best


class TestRegionChecker(unittest.TestCase):
    def test_weights_admissible(self):
        self.assertTrue(frame.w_ok((1, 0, -3, 0), 3))
        self.assertFalse(frame.w_ok((1, 0, 3, 0), 3))      # a constraint weight above 0
        self.assertFalse(frame.w_ok((-1, 0, 0, 0), 3))     # target weight below 0
        self.assertFalse(frame.w_ok((1, 0, 0), 3))         # one weight short

    def test_certified_trees_check(self):
        br = bracket()
        for e in br.certs["holes"]:
            self.assertIsNotNone(e["cert"])
            self.assertTrue(br.region.check(frame.target(br.S, e["hole"].a, e["hole"].b, e["Z"]), e["cert"]))

    def test_trees_do_not_prove_the_attained_level(self):
        """Soundness in practice: the tree for Z does not certify the level the
        witness pose exceeds."""
        br = bracket()
        for e in br.certs["holes"]:
            T = frame.target(br.S, e["hole"].a, e["hole"].b, e["attained"])
            self.assertFalse(br.region.check(T, e["cert"]))

    def test_leaf_with_positive_weight_rejected(self):
        br = bracket()
        e = br.certs["holes"][0]
        T = frame.target(br.S, e["hole"].a, e["hole"].b, e["Z"])
        self.assertFalse(br.region.lag_leaf(T, (1, 1, 0, 0), br.region.bx))


class TestExactArithmetic(unittest.TestCase):
    def setUp(self):
        self.rng = random.Random(1)
        self.br = bracket()

    def test_evaluations_match_closed_forms(self):
        br, rng = self.br, self.rng
        S, L, kB, kC = br.S, br.L, br.kB, br.kC
        for _ in range(200):
            q = rng.randint(1, 50)
            x, y = rng.randint(-kB * q, kB * q), rng.randint(-kB * q, kB * q)
            t = rng.randint(-br.T1 * q, br.T1 * q)
            n = [x, y, t]
            D = br.Dq(q, t)
            self.assertEqual(eval_s(frame.eD(S), q, n), D)
            self.assertEqual(eval_s(frame.eP(S, L), q, n), br.Pq(q, x, y, t))
            self.assertEqual(eval_s(frame.gB(kB), q, n), kB * kB * q * q - 4 * (x * x + y * y))
            self.assertEqual(eval_s(frame.gC1(S, L, kC), q, n), kC * D * q - 2 * br.Pq(q, x, y, t))
            self.assertEqual(eval_s(frame.gC2(S, L, kC), q, n), kC * D * q + 2 * br.Pq(q, x, y, t))
            for h in br.holes:
                a, b, Z = h.a, h.b, 4410
                wx = -2 * a * t * t * q - 2 * S * b * t * q * q + x * D
                wy = 2 * S * a * t * q * q - 2 * b * t * t * q + y * D
                self.assertEqual(eval_s(frame.eWx(S, a, b), q, n), wx)
                self.assertEqual(eval_s(frame.eWy(S, a, b), q, n), wy)
                self.assertEqual(eval_s(frame.target(S, a, b, Z), q, n),
                                 Z * Z * D * D * q * q - 4 * (wx * wx + wy * wy))
                ox, oy = br.off(h, q, x, y, t, 0, 0)
                self.assertEqual((ox, oy), (wx, wy))  # offX_eq, offY_eq with u = 0

    def test_rotation_rigid_and_inverse(self):
        br, rng = self.br, self.rng
        for _ in range(200):
            q, t = rng.randint(1, 99), rng.randint(-10 ** 9, 10 ** 9)
            C, Sn, D = br.Cq(q, t), br.Snq(q, t), br.Dq(q, t)
            self.assertEqual(C * C + Sn * Sn, D * D)                  # rot_norm
            x, y, hx, hy = (rng.randint(-10 ** 6, 10 ** 6) for _ in range(4))
            px, py = C * hx - Sn * hy + x * D, Sn * hx + C * hy + y * D
            X, Y = x * D, y * D
            self.assertEqual(C * (px - X) + Sn * (py - Y), D * D * hx)  # body_place
            self.assertEqual(-(Sn * (px - X)) + C * (py - Y), D * D * hy)

    def test_fitting_poses_are_in_region(self):
        """`feasible_of_fits` on random rational poses that fit."""
        br, rng = self.br, self.rng
        R = br.region
        hits = 0
        for _ in range(3000):
            q = rng.randint(1, 20)
            dB = rng.randint(br.dB[0], br.dB[1])
            wC = rng.randint(br.wC[0], br.wC[1])
            x, y = rng.randint(-br.kB * q, br.kB * q), rng.randint(-br.kB * q, br.kB * q)
            t = rng.randint(-br.T1 * q, br.T1 * q) // 40
            if not (br.b_fits(dB, q, x, y) and br.c_fits(wC, q, x, y, t)):
                continue
            hits += 1
            n = [x, y, t]
            for i, (lo, hi) in enumerate(R.bx):
                self.assertTrue(lo * q <= n[i] <= hi * q)
            for g in R.cons:
                self.assertGreaterEqual(eval_s(g, q, n), 0)
        self.assertGreater(hits, 100)


class TestIndependentPoseModel(unittest.TestCase):
    def test_corner_builds_bound_and_attained(self):
        """At the largest B and slot (the corner build that moves the frame
        most), the float model's largest move lies in (attained, Z] / 2."""
        br = bracket()
        for e in br.certs["holes"]:
            m = max_move(br, e["hole"], br.dB[1], br.wC[1])
            self.assertLessEqual(2 * m, e["Z"] + 1e-6, e["hole"].label)
            self.assertGreater(2 * m, e["attained"], e["hole"].label)

    def test_smaller_corners_move_less(self):
        br = bracket()
        e = br.certs["holes"][1]
        full = max_move(br, e["hole"], br.dB[1], br.wC[1], 1440)
        for dB, wC in [(br.dB[0], br.wC[0]), (br.dB[0], br.wC[1]), (br.dB[1], br.wC[0])]:
            self.assertLess(max_move(br, e["hole"], dB, wC, 1440), full)

    def test_random_builds_within_bound(self):
        br = bracket()
        rng = random.Random(7)
        for _ in range(4000):
            dB = rng.uniform(*br.dB)
            wC = rng.uniform(*br.wC)
            r = (dB - br.pB) / 2 * math.sqrt(rng.random())
            phi = rng.uniform(0, 2 * math.pi)
            tx, ty = r * math.cos(phi), r * math.sin(phi)
            rng_th = theta_range(br, tx, ty, wC)
            self.assertIsNotNone(rng_th)
            th = rng.uniform(*rng_th)
            for e in br.certs["holes"]:
                self.assertLess(2 * math.hypot(*move(e["hole"].a, e["hole"].b, tx, ty, th)), e["Z"])

    def test_linear_add_conservative_and_b_only_short(self):
        br = bracket()
        for e in br.certs["holes"]:
            self.assertLess(e["Z"], br.linear(e["hole"]))
            self.assertGreater(e["attained"], br.b_only())


class TestStuds(unittest.TestCase):
    def test_verdicts(self):
        br = bracket()
        v = {ds: ok for ds, ok, _ in br.studs_verdict()}
        self.assertEqual(v, {635500: True, 637000: False})
        # the margin: worst Z plus the stud against the virtual condition
        Zmax = max(e["Z"] for e in br.certs["holes"])
        self.assertEqual(br.vc - 635500 - Zmax, 90)
        # and the B-only datum-shift rule would pass both
        for ds in (635500, 637000):
            self.assertLessEqual(br.b_only() + ds, br.vc)

    def test_small_stud_enters_float(self):
        br = bracket()
        rng = random.Random(3)
        ds = 635500
        for _ in range(3000):
            dB, wC = rng.uniform(*br.dB), rng.uniform(*br.wC)
            r = (dB - br.pB) / 2 * math.sqrt(rng.random())
            phi = rng.uniform(0, 2 * math.pi)
            tx, ty = r * math.cos(phi), r * math.sin(phi)
            th = rng.uniform(*theta_range(br, tx, ty, wC))
            d = rng.uniform(*br.size)
            z = br.tp + d - br.size[0]
            ru, pu = z / 2 * math.sqrt(rng.random()), rng.uniform(0, 2 * math.pi)
            ux, uy = ru * math.cos(pu), ru * math.sin(pu)
            c, s = math.cos(th), math.sin(th)
            for h in br.holes:
                mx, my = move(h.a, h.b, tx, ty, th)
                ox, oy = mx + c * ux - s * uy, my + s * ux + c * uy
                self.assertLessEqual(math.hypot(ox, oy), (d - ds) / 2)

    def test_large_stud_blocked_exact_and_float(self):
        br = bracket()
        (_, _, blk), = [v for v in br.studs_verdict() if v[0] == 637000]
        h, (q, x, y, t, d, ux, uy) = blk
        self.assertTrue(br.b_fits(br.dB[1], q, x, y))
        self.assertTrue(br.c_fits(br.wC[1], q, x, y, t))
        self.assertTrue(br.in_branch(q, t))
        self.assertTrue(br.hole_ok(d, q, ux, uy))
        self.assertFalse(br.stud_enters(h, 637000, d, q, x, y, t, ux, uy))
        th = 2 * math.atan2(t / q, br.S)
        mx, my = move(h.a, h.b, x / q, y / q, th)
        c, s = math.cos(th), math.sin(th)
        ox, oy = mx + c * ux / q - s * uy / q, my + s * ux / q + c * uy / q
        self.assertGreater(math.hypot(ox, oy), (d - 637000) / 2)
        # the float model agrees the pose fits
        self.assertLessEqual(abs(slot_offset(br, x / q, y / q, th)), (br.wC[1] - br.pC) / 2 + 1e-9)


class TestCodegenAndCli(unittest.TestCase):
    def test_modules(self):
        br = bracket()
        mods = frame.example_modules([("bracket", br, "doc")])
        self.assertEqual(sorted(mods), ["FrameCerts", "FrameCheck1", "FrameCheck2", "FrameCheck3",
                                        "FrameCheck4", "FrameExamples"])
        self.assertIn("import TolStack.FrameCheck4", mods["FrameExamples"])
        self.assertIn("import TolStack.FrameCheck3", mods["FrameCheck4"])
        self.assertNotIn("decide +kernel", mods["FrameExamples"])
        one = frame.example_modules([("bracket", br, "doc")], check_prefix=None)
        self.assertEqual(sorted(one), ["FrameCerts", "FrameExamples"])

    def test_report(self):
        rep = frame.report(bracket())
        self.assertIn("stud 6.355 at basic: PASS", rep)
        self.assertIn("stud 6.370 at basic: FAIL   (B-only rule PASS)", rep)
        self.assertIn("verdict        : PASS", rep)

    def test_parse_rejects_oversize_pin(self):
        data = json.loads((EX / "bracket_frame.json").read_text())
        data["datum_B"]["pin"] = 10.001
        with self.assertRaises(ValueError):
            frame.parse_frame(data)


if __name__ == "__main__":
    unittest.main()
