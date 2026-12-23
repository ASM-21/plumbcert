"""Tests for Stage 1G floating patterns of any size (tolstack.pattern).

Parity tests pin the verdicts proved in TolStack/PatternExamples.lean. Property
tests check both directions of `Pattern.passes_iff_ok` on random designs with
exact `Fraction` arithmetic: when the check passes, the constructive placement
puts every pin of a random conforming build in its hole; when it fails, the
blocking build conforms and the failing pair's two clearance disks provably do
not meet, so no slide works.
"""

from __future__ import annotations

import json
import random
import subprocess
import tempfile
import unittest
from dataclasses import replace
from pathlib import Path

from tolstack.joints import meet2
from tolstack.pattern import PatternMate, assembled_at, blocking_build, load_pattern, pattern_to_lean, placement
from tolstack.position import Feature, Fit, Part

ROOT = Path(__file__).resolve().parents[2]
EX = ROOT / "examples"


def rand_fit(rng: random.Random) -> Fit:
    hlo = rng.randint(100, 140)
    plo = rng.randint(60, 100)
    hole = Feature("hole", hlo, hlo + rng.randint(0, 20), rng.randint(0, 30), rng.choice(["MMC", "RFS"]))
    pin = Feature("pin", plo, plo + rng.randint(0, 20), rng.randint(0, 30), rng.choice(["MMC", "RFS"]))
    return Fit(hole, pin)


def rand_part(rng: random.Random, f: Feature) -> Part:
    s = rng.randint(f.lo, f.hi)
    z = f.zone(s)
    while True:
        dx, dy = rng.randint(-z, z), rng.randint(-z, z)
        if dx * dx + dy * dy <= z * z:
            return Part(s, dx, dy)


class TestExamples(unittest.TestCase):
    def test_cover(self):
        m = load_pattern(EX / "cover_three_dowels.json")
        self.assertEqual([f.margin for f in m.fits], [-30, 30, 30])
        self.assertTrue(m.ok())
        self.assertFalse(m.ok_per_fit())
        self.assertEqual(m.slack, 0)

    def test_cover_looser_fails(self):
        m = load_pattern(EX / "cover_three_dowels.json")
        f2 = m.fits[1]
        looser = PatternMate((m.fits[0], replace(f2, pin=replace(f2.pin, tol=41)), m.fits[2]))
        self.assertFalse(looser.ok())
        self.assertEqual(looser.failing_pair(), (0, 1))


class TestProperties(unittest.TestCase):
    def test_passing_designs_always_assemble(self):
        rng = random.Random(7)
        checked = 0
        while checked < 300:
            m = PatternMate(tuple(rand_fit(rng) for _ in range(rng.randint(1, 5))))
            if not m.ok():
                continue
            checked += 1
            for _ in range(5):
                build = [(rand_part(rng, f.hole), rand_part(rng, f.pin)) for f in m.fits]
                t = placement(m, build)
                self.assertIsNotNone(t)
                self.assertTrue(assembled_at(build, t), (m, build, t))

    def test_failing_designs_have_a_blocking_build(self):
        rng = random.Random(8)
        checked = 0
        while checked < 300:
            m = PatternMate(tuple(rand_fit(rng) for _ in range(rng.randint(2, 5))))
            if m.ok():
                continue
            checked += 1
            build = blocking_build(m)
            for f, (h, p) in zip(m.fits, build):
                self.assertTrue(f.hole.accepts(h) and f.pin.accepts(p))
            if not m.sizes_ok():
                self.assertTrue(any(p.size > h.size for h, p in build))
                continue
            i, j = m.failing_pair()
            (h1, p1), (h2, p2) = build[i], build[j]
            # Any slide must lie in both clearance disks; they do not meet.
            self.assertIsNone(meet2((h1.dx - p1.dx, h1.dy - p1.dy), h1.size - p1.size,
                                    (h2.dx - p2.dx, h2.dy - p2.dy), h2.size - p2.size))

    def test_per_fit_rule_is_sufficient_not_necessary(self):
        rng = random.Random(9)
        strictly = 0
        for _ in range(2000):
            m = PatternMate(tuple(rand_fit(rng) for _ in range(3)))
            if m.ok_per_fit():
                self.assertTrue(m.ok())
            elif m.ok():
                strictly += 1
        self.assertGreater(strictly, 0)


class TestLean(unittest.TestCase):
    def test_round_trip(self):
        if subprocess.run(["which", "lake"], capture_output=True).returncode != 0:
            self.skipTest("lake not on PATH")
        if not (ROOT / ".lake" / "build").exists():
            self.skipTest("TolStack not built; run lake build first")
        m = load_pattern(EX / "cover_three_dowels.json")
        f2 = m.fits[1]
        bad = PatternMate((m.fits[0], replace(f2, pin=replace(f2.pin, tol=41)), m.fits[2]), "bad")
        with tempfile.TemporaryDirectory() as d:
            for tag, pm in (("ok", m), ("bad", bad)):
                out = Path(d) / f"{tag}.lean"
                src = pattern_to_lean(pm)
                self.assertNotIn("sorry", src)
                out.write_text(src)
                r = subprocess.run(["lake", "env", "lean", str(out)], cwd=ROOT, capture_output=True, text=True)
                self.assertEqual(r.returncode, 0, r.stdout + r.stderr)


if __name__ == "__main__":
    unittest.main()
