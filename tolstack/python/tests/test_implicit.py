"""Tests for Stage 1H implicit loops (tolstack.implicit).

Parity: `subst`, `dd`, the centred bound and the checker are the same
functions as TolStack/Divided.lean, TolStack/Centered.lean and
TolStack/Implicit.lean, so a tree accepted here is accepted by the kernel.
Properties: the divided-difference identity holds exactly, homogenized as in
`dd_identity`; the centred bound is a true lower bound at random rational
points; and the worked examples agree with an independent closed-form
geometry solve (atan2 and square roots), which Lean never sees.
"""

from __future__ import annotations

import json
import math
import random
import subprocess
import sys
import unittest
from fractions import Fraction
from pathlib import Path

from tolstack import implicit
from tolstack.implicit import Centred, centre, dd, eval_int, pset, subst
from tolstack.loop import const, deg, eval_exact, eval_s, var

ROOT = Path(__file__).resolve().parents[2]
EX = ROOT / "examples"


def rand_expr(rng: random.Random, depth: int, nvars: int):
    if depth == 0 or rng.random() < 0.25:
        return var(rng.randrange(nvars)) if rng.random() < 0.6 else const(rng.randint(-5, 5))
    op = rng.choice(["add", "neg", "mul", "mul"])
    a = rand_expr(rng, depth - 1, nvars)
    if op == "neg":
        return -a
    b = rand_expr(rng, depth - 1, nvars)
    return a + b if op == "add" else a * b


def load(name: str) -> implicit.ImplicitLoop:
    return implicit.parse_implicit(json.loads((EX / name).read_text()))


class DividedDifference(unittest.TestCase):
    def test_identity_integer(self):
        rng = random.Random(1)
        for _ in range(300):
            e = rand_expr(rng, 4, 3)
            n = [rng.randint(-9, 9) for _ in range(4)]
            i, j = rng.randrange(3), 3
            lhs = eval_int(subst(e, i, j), n) - eval_int(e, n)
            self.assertEqual(lhs, (n[j] - n[i]) * eval_int(dd(e, i, j), n))

    def test_identity_homogenized(self):
        """`dd_identity`, exactly as stated in Lean."""
        rng = random.Random(2)
        for _ in range(300):
            e = rand_expr(rng, 4, 3)
            q = rng.randint(1, 7)
            m = [rng.randint(-20, 20) for _ in range(4)]
            i, j = rng.randrange(3), 3
            d = dd(e, i, j)
            lhs = (eval_s(subst(e, i, j), q, m) - eval_s(e, q, m)) * q ** (deg(d) + 1)
            rhs = (m[j] - m[i]) * eval_s(d, q, m) * q ** deg(e)
            self.assertEqual(lhs, rhs)

    def test_subst_keeps_degree(self):
        rng = random.Random(3)
        for _ in range(100):
            e = rand_expr(rng, 5, 3)
            self.assertEqual(deg(subst(e, 0, 3)), deg(e))


class CentredBound(unittest.TestCase):
    def test_lower_bound_at_rational_points(self):
        rng = random.Random(4)
        for _ in range(150):
            e = rand_expr(rng, 4, 3)
            box = []
            for _ in range(3):
                a = rng.randint(-30, 30)
                box.append((a, a + rng.randint(0, 12)))
            c = Centred(e, 3)
            if not c.av:
                continue
            lo = c.c_lo(box)
            for _ in range(10):
                q = rng.randint(1, 6)
                n = [rng.randint(q * a, q * b) for a, b in box]
                self.assertGreaterEqual(eval_s(e, q, n), q ** deg(e) * lo)

    def test_centre_inside(self):
        rng = random.Random(5)
        for _ in range(200):
            a = rng.randint(-1000, 1000)
            b = a + rng.randint(0, 50)
            (m,) = centre([(a, b)])
            self.assertTrue(a <= m <= b)

    def test_centred_beats_plain_on_cancellation(self):
        """x * x - 2x + 1 over [99, 101]: plain intervals see a huge spread,
        the centred bound sees the real one."""
        x = var(0)
        e = x * x - 2 * x + 1 - 9000
        c = Centred(e, 1)
        plain = implicit.ieval(e, [(99, 101)])[0]
        self.assertLess(plain, c.c_lo([(99, 101)]))


def fourbar_theta4(a, b, c, d, th2, lo_deg, hi_deg):
    """Rocker angle by direct geometry, the open branch, in degrees."""
    ax, ay = a * math.cos(th2), a * math.sin(th2)
    dx, dy = ax - d, ay
    L = math.hypot(dx, dy)
    g = math.acos((c * c + L * L - b * b) / (2 * c * L))
    base = math.atan2(dy, dx)
    for t in (base - g, base + g):
        deg_ = math.degrees(t) % 360
        if lo_deg <= deg_ <= hi_deg:
            return deg_
    raise AssertionError("no closure on the branch")


def cam_height(R, r, e, s, th):
    return e * math.sin(th) + math.sqrt((R + r) ** 2 - (s - e * math.cos(th)) ** 2)


class WorkedExamples(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.loops = {}
        for name in ("fourbar", "toggle", "cam"):
            L = load(f"{name}_implicit.json")
            L.certify()
            cls.loops[name] = L

    def test_certificates_check(self):
        for name, L in self.loops.items():
            lo, hi, c = L.certs["band"]
            self.assertIsNotNone(c, name)
            self.assertTrue(L.check_band(lo, hi, c), name)

    def test_band_is_tight(self):
        """Raising the low end to the low build's proved bound must be
        impossible: that build has an integer point with -F < 0 in the new
        below-box. Likewise at the top."""
        for name, L in self.loops.items():
            lo, hi, _ = L.certs["band"]
            (wlo, vlo), (whi, vhi) = L.certs["witness"]
            self.assertGreater(eval_int(L.F, pset(wlo, L.y, vlo)), 0)
            self.assertLess(eval_int(L.F, pset(whi, L.y, vhi)), 0)
            self.assertLessEqual(vlo - lo, 3, name)
            self.assertLessEqual(hi - vhi, 3, name)

    def test_fourbar_agrees_with_geometry(self):
        for name in ("fourbar", "toggle"):
            L = self.loops[name]
            lo, hi, _ = L.certs["band"]
            S = L.unknown.scale
            blo, bhi = L.unknown.branch_deg
            rng = random.Random(6)
            for _ in range(200):
                x = [rng.randint(*v.wbox) for v in L.vars]
                th2 = 2 * math.atan(x[4] / S)
                t4 = fourbar_theta4(*x[:4], th2, blo, bhi)
                y = S * math.tan(math.radians(t4) / 2)
                self.assertTrue(lo < y < hi, (name, x, y))
                # and the residual vanishes there, to float precision
                self.assertLess(abs(L._f()(x + [y])) / 1e33, 1e-3)
            (wlo, vlo), (whi, vhi) = L.certs["witness"]
            for w, side in ((wlo, "lo"), (whi, "hi")):
                th2 = 2 * math.atan(w[4] / S)
                y = S * math.tan(math.radians(fourbar_theta4(*w[:4], th2, blo, bhi)) / 2)
                if side == "lo":
                    self.assertTrue(lo < y < vlo, (name, y))
                else:
                    self.assertTrue(vhi < y < hi, (name, y))

    def test_cam_agrees_with_geometry(self):
        L = self.loops["cam"]
        lo, hi, _ = L.certs["band"]
        S = 1000000
        rng = random.Random(7)
        for _ in range(200):
            x = [rng.randint(*v.wbox) for v in L.vars]
            th = 2 * math.atan(x[4] / S)
            y = cam_height(*x[:4], th)
            self.assertTrue(lo < y < hi, (x, y))

    def test_toggle_linearization_misses(self):
        """At the toggle the crank angle drops out of a linearized stack, so
        the linearized top of the band sits below a proved closure."""
        L = self.loops["toggle"]
        _, dh = L.linearized()
        (_, _), (whi, vhi) = L.certs["witness"]
        self.assertLess(math.ceil(dh), vhi)
        S = L.unknown.scale
        th2 = 2 * math.atan(whi[4] / S)
        t4 = fourbar_theta4(*whi[:4], th2, *L.unknown.branch_deg)
        self.assertGreater(t4, L.to_display(dh) + 0.005)
        # the crank angle tolerance contributes almost nothing to first order:
        # under 1% of the band, against a second-order shift that is larger
        x0 = [(v.lo + v.hi) / 2 for v in L.vars]
        from tolstack.loop import derivative
        y0 = L.solve(x0)
        pt = [Fraction(t) for t in x0] + [Fraction(y0)]
        g = float(eval_exact(derivative(L.F, 4), pt)) / float(eval_exact(derivative(L.F, 5), pt))
        lo, hi, _ = L.certs["band"]
        first_order = abs(g) * (L.vars[4].hi - L.vars[4].lo) / 2
        self.assertLess(first_order, 0.01 * (hi - lo))
        self.assertLess(first_order, vhi - math.ceil(dh))

    def test_verdicts(self):
        self.assertTrue(self.loops["fourbar"].ok())
        self.assertTrue(self.loops["cam"].ok())
        self.assertFalse(self.loops["toggle"].ok())
        self.assertIsNotNone(self.loops["toggle"].certs["window_fail"])

    # Under mutation testing this would kill band mutants by reading the source,
    # not by a theorem, so it steps aside and lets the kernel decide.
    @unittest.skipIf(__import__("os").environ.get("PLUMBCERT_MUTATING"), "mutation testing")
    def test_numbers_match_lean(self):
        """The band constants in the generated Lean module are the solver's."""
        src = (ROOT / "TolStack" / "ImplicitExamples.lean").read_text()
        for name, L in self.loops.items():
            lo, hi, _ = L.certs["band"]
            self.assertIn(f"theorem {name}_facts : {name}.Facts ({lo}) ({hi})", src)


class Parsing(unittest.TestCase):
    def test_orientation_flip(self):
        d = json.loads((EX / "cam_implicit.json").read_text())
        d["residual"] = "-(" + d["residual"] + ")"
        L = implicit.parse_implicit(d)
        self.assertTrue(L.flipped)
        L.certify()
        self.assertIsNotNone(L.certs["band"][2])

    def test_unknown_name_clash(self):
        d = json.loads((EX / "cam_implicit.json").read_text())
        d["unknown"]["name"] = "R"
        with self.assertRaises(ValueError):
            implicit.parse_implicit(d)

    def test_no_sign_change(self):
        d = json.loads((EX / "cam_implicit.json").read_text())
        d["unknown"]["branch"] = {"lo": 45000, "hi": 50000}
        with self.assertRaises(ValueError):
            implicit.parse_implicit(d).certify()


class Cli(unittest.TestCase):
    def run_cli(self, f: str) -> int:
        return subprocess.run([sys.executable, "-m", "tolstack", "--quiet", str(EX / f)],
                              cwd=ROOT / "python", capture_output=True).returncode

    def test_exit_codes(self):
        self.assertEqual(self.run_cli("fourbar_implicit.json"), 0)
        self.assertEqual(self.run_cli("cam_implicit.json"), 0)
        self.assertEqual(self.run_cli("toggle_implicit.json"), 1)


if __name__ == "__main__":
    unittest.main()
