"""Tests for Stage 1F vector loops (tolstack.loop).

Parity: the integer interval evaluator and the checker are the same functions
as TolStack/Interval.lean, so a tree accepted here is accepted by the kernel;
the round-trip test proves it on a generated module. Properties: interval
evaluation encloses exact values at random rational points, the homogenized
evaluation behaves as the Lean lemmas `evalS_one` and `evalS_scale` say, the
angle boxes contain (outer) and stay inside (inner) the stated range, and the
worked examples' numbers match the theorems in TolStack/LoopExamples.lean.
"""

from __future__ import annotations

import json
import math
import random
import subprocess
import tempfile
import unittest
from fractions import Fraction
from pathlib import Path

from tolstack import loop
from tolstack.loop import (
    LEAF,
    Cert,
    check,
    const,
    deg,
    eval_exact,
    eval_s,
    find_cert,
    ieval,
    parse_expr,
    sub,
    var,
)

ROOT = Path(__file__).resolve().parents[2]
EX = ROOT / "examples"


def load(name: str) -> loop.Loop:
    L = loop.parse_loop(json.loads((EX / name).read_text()))
    L.certify()
    return L


def rand_expr(rng: random.Random, nvars: int, depth: int) -> loop.Expr:
    if depth == 0 or rng.random() < 0.25:
        return var(rng.randrange(nvars)) if rng.random() < 0.6 else const(rng.randint(-5, 5))
    op = rng.choice(["add", "neg", "mul", "mul", "sub"])
    if op == "neg":
        return -rand_expr(rng, nvars, depth - 1)
    a, b = rand_expr(rng, nvars, depth - 1), rand_expr(rng, nvars, depth - 1)
    return {"add": a + b, "mul": a * b, "sub": sub(a, b)}[op]


class TestInterval(unittest.TestCase):
    def test_enclosure_at_random_rational_points(self):
        rng = random.Random(1)
        for _ in range(400):
            n = rng.randint(1, 3)
            e = rand_expr(rng, n, 4)
            box = []
            for _ in range(n):
                a = rng.randint(-6, 6)
                box.append((a, a + rng.randint(0, 6)))
            lo, hi = ieval(e, box)
            for _ in range(5):
                q = rng.randint(1, 7)
                pt = [rng.randint(q * a, q * b) for a, b in box]
                v = eval_s(e, q, pt)
                d = deg(e)
                self.assertLessEqual(q**d * lo, v)
                self.assertLessEqual(v, q**d * hi)
                # evalS is q^deg times the value at n / q.
                self.assertEqual(Fraction(v, q**d), eval_exact(e, [Fraction(t, q) for t in pt]))

    def test_evalS_one_and_scale(self):
        rng = random.Random(2)
        for _ in range(200):
            e = rand_expr(rng, 2, 4)
            pt = [rng.randint(-9, 9), rng.randint(-9, 9)]
            self.assertEqual(eval_s(e, 1, pt), eval_exact(e, [Fraction(t) for t in pt]))
            k, q = rng.randint(1, 5), rng.randint(1, 5)
            self.assertEqual(eval_s(e, k * q, [k * t for t in pt]), k ** deg(e) * eval_s(e, q, pt))

    def test_found_certificates_check_and_are_sound(self):
        rng = random.Random(3)
        found = 0
        for _ in range(150):
            e = rand_expr(rng, 2, 3)
            box = [(-3, 3), (0, 4)]
            # Shift so the minimum over the grid is zero: true but not trivially so.
            m = min(eval_exact(e, [Fraction(a, 2), Fraction(b, 2)]) for a in range(-6, 7) for b in range(0, 9))
            if m.denominator != 1:
                continue
            g = sub(e, const(int(m) - 1))
            c = find_cert(g, box, max_leaves=512)
            if c is None:
                continue
            found += 1
            self.assertTrue(check(g, box, c))
            for a in range(-6, 7):
                for b in range(0, 9):
                    self.assertGreaterEqual(eval_exact(g, [Fraction(a, 2), Fraction(b, 2)]), 0)
        self.assertGreater(found, 20)

    def test_false_bound_has_no_certificate(self):
        x = var(0)
        e = sub(x * x, const(4))  # negative at x = 0
        self.assertIsNone(find_cert(e, [(-5, 5)]))

    def test_split_points_are_free(self):
        # Any split is sound: the checker accepts a tree whose cut lies outside the interval.
        x = var(0)
        e = x * x
        c = Cert((0, 100), LEAF, LEAF)
        self.assertEqual(check(e, [(1, 3)], c), check(e, [(1, 3)], LEAF))

    def test_parser_rejects_division_and_calls(self):
        for bad in ("a / 2", "f(a)", "a ** 9", "1.5 * a"):
            with self.assertRaises(ValueError):
                parse_expr(bad, {"a": 0}, {})


class TestAngles(unittest.TestCase):
    def test_outer_contains_inner_inside(self):
        for lo, hi in [(44.75, 45.25), (-1, 1), (6.5, 7.5), (0, 30)]:
            (ol, oh), (il, ih) = loop.half_tan_box(lo, hi, 10**6)
            tl = 10**6 * math.tan(math.radians(lo) / 2)
            th = 10**6 * math.tan(math.radians(hi) / 2)
            self.assertLess(ol, tl)
            self.assertGreater(oh, th)
            self.assertGreater(il, tl)
            self.assertLess(ih, th)


class TestExamples(unittest.TestCase):
    """Numbers pinned by TolStack/LoopExamples.lean and LoopFindings.lean."""

    def test_clutch(self):
        L = load("clutch_loop.json")
        tlo, thi, _, _ = L.certs["tight"]
        self.assertEqual((tlo, thi), (Fraction(991887, 10**6), Fraction(993242, 10**6)))
        self.assertTrue(L.ok())
        # cosine window inside the angle window [6.5, 7.5] degrees
        self.assertGreaterEqual(L.window[0], Fraction(math.cos(math.radians(7.5))))
        self.assertLessEqual(L.window[1], Fraction(math.cos(math.radians(6.5))))

    def test_vblock(self):
        L = load("vblock_loop.json")
        tlo, thi, _, _ = L.certs["tight"]
        self.assertEqual((tlo, thi), (24074, 24211))
        self.assertTrue(L.ok())
        dl, dh = L.linearized()
        w = [Fraction(20005), Fraction(411661)]
        self.assertGreater(L.value(w), Fraction(242102, 10))
        self.assertLess(dh, Fraction(242102, 10))  # the linear high misses the build

    def test_tilt_linearized_is_not_a_bound(self):
        L = load("tilt_post.json")
        tlo, thi, _, _ = L.certs["tight"]
        self.assertEqual((tlo, thi), (99974, 100010))
        self.assertFalse(L.ok())
        dl, _ = L.linearized()
        self.assertAlmostEqual(float(dl), 99990.0, places=3)
        w = [Fraction(99990), Fraction(-8725)]
        self.assertLess(L.value(w), 99975)
        self.assertGreaterEqual(dl - L.value(w), 15)

    def test_witnesses_attain_band(self):
        for f in ("clutch_loop.json", "vblock_loop.json", "tilt_post.json"):
            L = load(f)
            tlo, thi, _, _ = L.certs["tight"]
            wlo, whi = L.certs["witness"]
            r = L.resolution
            self.assertLess(L.value([Fraction(t) for t in wlo]), tlo + r, f)
            self.assertGreater(L.value([Fraction(t) for t in whi]), thi - r, f)


class TestGenerated(unittest.TestCase):
    @unittest.skipIf(__import__("os").environ.get("PLUMBCERT_MUTATING"), "mutation testing")
    def test_example_modules_current(self):
        r = subprocess.run(["python3", str(ROOT / "scripts" / "gen_loops.py"), "--check"], capture_output=True, text=True)
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)

    def test_round_trip_through_lean(self):
        if subprocess.run(["which", "lake"], capture_output=True).returncode != 0:
            self.skipTest("lake not on PATH")
        if not (ROOT / ".lake" / "build").exists():
            self.skipTest("TolStack not built; run lake build first")
        with tempfile.TemporaryDirectory() as d:
            for f, tag in (("vblock_loop.json", "vb"), ("tilt_post.json", "tp")):
                src = loop.loop_to_lean(load(f), tag)
                self.assertNotIn("sorry", src)
                out = Path(d) / f"{tag}.lean"
                out.write_text(src)
                r = subprocess.run(["lake", "env", "lean", str(out)], cwd=ROOT, capture_output=True, text=True)
                self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            # A band claimed one micrometre too tight is rejected by the kernel.
            src = loop.loop_to_lean(load("vblock_loop.json"), "vb").replace(
                "vb.Within vbBox (24074) 1", "vb.Within vbBox (24075) 1")
            out = Path(d) / "bad.lean"
            out.write_text(src)
            r = subprocess.run(["lake", "env", "lean", str(out)], cwd=ROOT, capture_output=True, text=True)
            self.assertNotEqual(r.returncode, 0)


if __name__ == "__main__":
    unittest.main()
