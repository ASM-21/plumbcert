"""Tests for Stage 1I loops with two coupled unknowns (tolstack.coupled).

Parity: the exclusion checker, the slope-determinant leaf test and the
expressions they use are the same functions as TolStack/Coupled.lean, so a
tree accepted here is accepted by the kernel. Properties: the two-step slope
identity holds exactly; the worked example agrees with an independent
geometry solve (atan2), with the single-residual Stage 1H certificate for the
same linkage, and with the Poincaré–Miranda paper step (the geometric closure
of each witness build lies in its Miranda box).
"""

from __future__ import annotations

import json
import math
import os
import random
import subprocess
import sys
import unittest
from pathlib import Path

from tolstack import coupled, implicit
from tolstack.coupled import box_in, lincomb
from tolstack.implicit import dd, eval_int, subst
from tolstack.loop import const, var

ROOT = Path(__file__).resolve().parents[2]
EX = ROOT / "examples"


def geometry(a, b, c, d, th2):
    """Coupler and rocker angles of the open branch, in degrees."""
    ax, ay = a * math.cos(th2), a * math.sin(th2)
    dx, dy = ax - d, ay
    L = math.hypot(dx, dy)
    g = math.acos((c * c + L * L - b * b) / (2 * c * L))
    t4 = math.atan2(dy, dx) - g
    bx, by = d + c * math.cos(t4), c * math.sin(t4)
    t3 = math.atan2(by - ay, bx - ax)
    return math.degrees(t3) % 360, math.degrees(t4) % 360


class Algebra(unittest.TestCase):
    def test_two_step_slopes(self):
        """f(y') - f(y) = h1 * G1 + h2 * G2 at the one point holding both."""
        rng = random.Random(1)
        for _ in range(200):
            x, y1, y2 = var(0), var(1), var(2)
            e = rng.choice([x * y1 * y2 + 3, y1 * y1 - x * y2, (y1 + y2) * (y1 - 2 * y2) * x])
            L = 3
            g1 = dd(e, 1, L)
            g2 = dd(subst(e, 1, L), 2, L + 1)
            m = [rng.randint(-9, 9) for _ in range(5)]
            n1 = m[:3]
            n2 = [m[0], m[3], m[4]]
            lhs = eval_int(e, n2) - eval_int(e, n1)
            self.assertEqual(lhs, (m[3] - m[1]) * eval_int(g1, m) + (m[4] - m[2]) * eval_int(g2, m))

    def test_lincomb_vanishes(self):
        f1, f2 = var(0) - 3, var(1) * var(0) - 6
        self.assertEqual(eval_int(lincomb(5, f1, -7, f2), [3, 2]), 0)

    def test_box_in(self):
        self.assertTrue(box_in([(1, 2), (3, 4)], [(0, 2), (3, 5)]))
        self.assertFalse(box_in([(1, 2), (3, 6)], [(0, 2), (3, 5)]))
        self.assertFalse(box_in([(1, 2)], [(0, 2), (3, 5)]))  # past the end reads [0, 0]


class FourBar(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.L = coupled.parse_coupled(json.loads((EX / "fourbar_coupled.json").read_text()))
        cls.L.certify()

    def test_certificates_check(self):
        c = self.L.certs
        self.assertIsNotNone(c["exclusion"])
        self.assertIsNotNone(c["unique"])
        self.assertTrue(self.L.check_exclusion(c["band"], c["exclusion"]))
        self.assertTrue(self.L.check_unique(c["band"], c["unique"]))

    def test_agrees_with_geometry(self):
        L = self.L
        lo1, hi1, lo2, hi2 = L.certs["band"]
        S = 1000000
        rng = random.Random(2)
        for _ in range(300):
            x = [rng.randint(*v.wbox) for v in L.vars]
            t3, t4 = geometry(*x[:4], 2 * math.atan(x[4] / S))
            y1 = S * math.tan(math.radians(t3) / 2)
            y2 = S * math.tan(math.radians(t4) / 2)
            self.assertTrue(lo1 <= y1 <= hi1 and lo2 <= y2 <= hi2, (x, y1, y2))

    def test_rocker_band_matches_stage_1h(self):
        """The same linkage certified by one residual (Stage 1H) and by two
        (Stage 1I): the rocker bands agree to within the slack."""
        one = implicit.parse_implicit(json.loads((EX / "fourbar_implicit.json").read_text()))
        one.certify()
        lo, hi, _ = one.certs["band"]
        _, _, lo2, hi2 = self.L.certs["band"]
        self.assertLessEqual(abs(lo - lo2), 2)
        self.assertLessEqual(abs(hi - hi2), 2)

    def test_miranda_boxes_hold_the_closure(self):
        """The paper step, checked numerically: each witness build's closure,
        solved by geometry, lies in its Miranda box, and each box touches the
        band end it stands for."""
        L = self.L
        band = L.certs["band"]
        S = 1000000
        for j, side, w, _, mb in L.certs["witness"]:
            self.assertIsNotNone(mb)
            t3, t4 = geometry(*w[:4], 2 * math.atan(w[4] / S))
            y = [S * math.tan(math.radians(t3) / 2), S * math.tan(math.radians(t4) / 2)]
            self.assertTrue(mb[0] <= y[0] <= mb[1] and mb[2] <= y[1] <= mb[3], (j, side))
            end = band[2 * j] if side == "lo" else band[2 * j + 1]
            near = mb[2 * j + 1] - end if side == "lo" else end - mb[2 * j]
            self.assertLessEqual(near, 4, (j, side))

    @unittest.skipIf(os.environ.get("PLUMBCERT_MUTATING"), "mutation testing")
    def test_numbers_match_lean(self):
        src = (ROOT / "TolStack" / "CoupledExamples.lean").read_text()
        b = " ".join(f"({v})" for v in self.L.certs["band"])
        self.assertIn(f"theorem fourbar2_facts : fourbar2.Facts {b}", src)


class Cli(unittest.TestCase):
    def test_exit_code(self):
        r = subprocess.run([sys.executable, "-m", "tolstack", "--quiet", str(EX / "fourbar_coupled.json")],
                           cwd=ROOT / "python", capture_output=True)
        self.assertEqual(r.returncode, 0)


if __name__ == "__main__":
    unittest.main()
