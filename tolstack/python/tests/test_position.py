"""Tests for the position-tolerance checker (Stage 1C).

Same two kinds as test_tolstack.py: parity tests pinned to values the Lean
kernel proved in TolStack/PositionExamples.lean, and property tests that check
the statements of TolStack/Position.lean on random and exhaustively enumerated
small cases.
"""

from __future__ import annotations

import itertools
import json
import random
import subprocess
import unittest
from dataclasses import replace
from pathlib import Path

from tolstack.position import (
    Feature,
    Fit,
    Part,
    assembles,
    fit_to_lean,
    load_fit,
    nsq,
    parse_fit,
    report,
)

ROOT = Path(__file__).resolve().parents[2]
EXAMPLE = ROOT / "examples" / "dowel_fit.json"
GOLDEN = Path(__file__).parent / "golden" / "dowel_fit_report.txt"


def conforming_parts(f: Feature, step: int = 1):
    """Every conforming part of `f` on an integer grid. Small features only."""
    for s in range(f.lo, f.hi + 1, step):
        z = f.zone(s)
        for dx in range(-z, z + 1):
            for dy in range(-z, z + 1):
                p = Part(s, dx, dy)
                if f.accepts(p):
                    yield p


def random_feature(rng: random.Random, kind: str, scale: int = 1000) -> Feature:
    lo = rng.randint(0, scale)
    return Feature(
        kind=kind,  # type: ignore[arg-type]
        lo=lo,
        hi=lo + rng.randint(0, scale // 10),
        tol=rng.randint(0, scale // 10),
        mod=rng.choice(["MMC", "RFS"]),
    )


def random_conforming(rng: random.Random, f: Feature) -> Part:
    while True:
        s = rng.randint(f.lo, f.hi)
        z = f.zone(s)
        p = Part(s, rng.randint(-z, z), rng.randint(-z, z))
        if f.accepts(p):
            return p


class TestParityWithLean(unittest.TestCase):
    """Values proved in TolStack/PositionExamples.lean by kernel computation."""

    def setUp(self) -> None:
        self.fit = load_fit(EXAMPLE)

    def test_virtual_conditions(self) -> None:
        # dowelFit_vc
        self.assertEqual(self.fit.hole.vc, 8050)
        self.assertEqual(self.fit.pin.vc, 8050)
        self.assertEqual(self.fit.margin, 0)
        self.assertTrue(self.fit.ok())

    def test_one_micrometre_more_fails(self) -> None:
        # dowelFit_is_tight
        self.assertFalse(replace(self.fit, hole=replace(self.fit.hole, tol=51)).ok())
        self.assertFalse(replace(self.fit, pin=replace(self.fit.pin, tol=51)).ok())

    def test_loose_witness(self) -> None:
        # dowelFit_loose_witness
        loose = replace(self.fit.hole, tol=51)
        h, p = Part(8100, -51, 0), Part(8000, 50, 0)
        self.assertTrue(loose.accepts(h))
        self.assertTrue(self.fit.pin.accepts(p))
        self.assertFalse(assembles(h, p))

    def test_rfs_rejects_assembling_part(self) -> None:
        # rfs_rejects_assembling_part
        off = Part(8140, 60, 60)
        self.assertFalse(self.fit.hole.with_mod("RFS").accepts(off))
        self.assertTrue(self.fit.hole.with_mod("MMC").accepts(off))

    def test_report_matches_lean_output(self) -> None:
        self.assertEqual(report(self.fit), GOLDEN.read_text())


class TestProperties(unittest.TestCase):
    """Randomized and exhaustive checks of the statements proved in Lean."""

    def test_ok_iff_every_pair_assembles_exhaustive(self) -> None:
        # Fit.ok_iff, checked by brute force over every conforming part on a
        # small integer grid, for every small design.
        checked = 0
        for hlo, hw, ht, plo, pw, pt, hm, pm in itertools.product(
            range(6, 10), range(0, 2), range(0, 3), range(3, 7), range(0, 2), range(0, 3),
            ["MMC", "RFS"], ["MMC", "RFS"],
        ):
            fit = Fit(
                Feature("hole", hlo, hlo + hw, ht, hm),  # type: ignore[arg-type]
                Feature("pin", plo, plo + pw, pt, pm),  # type: ignore[arg-type]
            )
            every = all(
                assembles(h, p)
                for h in conforming_parts(fit.hole)
                for p in conforming_parts(fit.pin)
            )
            self.assertEqual(fit.ok(), every, fit)
            checked += 1
        self.assertGreater(checked, 500)

    def test_ok_design_assembles_random(self) -> None:
        # Fit.assembles_of_ok
        rng = random.Random(1)
        n = 0
        while n < 300:
            fit = Fit(random_feature(rng, "hole"), random_feature(rng, "pin"))
            if not fit.ok():
                continue
            n += 1
            for _ in range(20):
                self.assertTrue(
                    assembles(random_conforming(rng, fit.hole), random_conforming(rng, fit.pin))
                )

    def test_failing_design_has_witness(self) -> None:
        # Fit.exists_interference_of_not_ok, with the same witness
        rng = random.Random(2)
        n = 0
        while n < 300:
            fit = Fit(random_feature(rng, "hole"), random_feature(rng, "pin"))
            if fit.ok():
                continue
            n += 1
            h, p = fit.interfering_pair()
            self.assertTrue(fit.hole.accepts(h))
            self.assertTrue(fit.pin.accepts(p))
            self.assertFalse(assembles(h, p))

    def test_mmc_accepts_whatever_rfs_accepts(self) -> None:
        # Feature.mmc_accepts_of_rfs_accepts
        rng = random.Random(3)
        for _ in range(2000):
            f = random_feature(rng, rng.choice(["hole", "pin"]), scale=200)
            s = rng.randint(f.lo, f.hi)
            p = Part(s, rng.randint(-60, 60), rng.randint(-60, 60))
            if f.with_mod("RFS").accepts(p):
                self.assertTrue(f.with_mod("MMC").accepts(p))

    def test_modifier_never_changes_the_verdict(self) -> None:
        # Fit.ok_withMod
        rng = random.Random(4)
        for _ in range(500):
            fit = Fit(random_feature(rng, "hole"), random_feature(rng, "pin"))
            for hm, pm in itertools.product(["MMC", "RFS"], repeat=2):
                other = Fit(fit.hole.with_mod(hm), fit.pin.with_mod(pm))  # type: ignore[arg-type]
                self.assertEqual(other.ok(), fit.ok())

    def test_floating_fastener_at_true_position(self) -> None:
        # floating_assembles_of_ok
        rng = random.Random(5)
        for _ in range(300):
            hole = random_feature(rng, "hole")
            f_max = hole.vc - rng.randint(0, 50)
            h = random_conforming(rng, hole)
            f = f_max - rng.randint(0, 50)
            self.assertTrue(assembles(h, Part(f, 0, 0)))

    def test_coordinate_box_in_round_zone(self) -> None:
        # coordinate_box_in_zone, coordinate_corner_outside_zone
        for w in range(0, 30):
            for dx in range(-w, w + 1):
                for dy in range(-w, w + 1):
                    self.assertLessEqual(nsq(dx, dy), 2 * w * w)
            if w > 0:
                self.assertLess(w * w, nsq(w, w))


class TestJson(unittest.TestCase):
    def _data(self) -> dict:
        return json.loads(EXAMPLE.read_text())

    def test_rejects_inverted_band(self) -> None:
        d = self._data()
        d["hole"]["lo"], d["hole"]["hi"] = 9000, 8000
        with self.assertRaises(ValueError):
            parse_fit(d)

    def test_rejects_negative_tolerance(self) -> None:
        d = self._data()
        d["pin"]["tol"] = -1
        with self.assertRaises(ValueError):
            parse_fit(d)

    def test_rejects_unknown_modifier(self) -> None:
        d = self._data()
        d["pin"]["modifier"] = "LMC"
        with self.assertRaises(ValueError):
            parse_fit(d)

    def test_rejects_unknown_units(self) -> None:
        d = self._data()
        d["units"] = "in"
        with self.assertRaises(ValueError):
            parse_fit(d)

    def test_codegen_carries_the_computed_numbers(self) -> None:
        src = fit_to_lean(load_fit(EXAMPLE))
        self.assertIn("dowelFitHole.vc = 8050 ∧ dowelFitPin.vc = 8050 ∧ dowelFit.margin = 0", src)
        self.assertIn("Fit.assembles_of_ok", src)
        self.assertNotIn("sorry", src)


class TestGeneratedLeanCompiles(unittest.TestCase):
    """End-to-end: JSON -> Lean -> kernel check. Skipped when Lean is absent."""

    def _check(self, fit: Fit, path: str) -> None:
        if subprocess.run(["which", "lake"], capture_output=True).returncode != 0:
            self.skipTest("lake not on PATH")
        if not (ROOT / ".lake" / "build").exists():
            self.skipTest("TolStack not built; run lake build first")
        out = Path(path)
        out.write_text(fit_to_lean(fit))
        r = subprocess.run(
            ["lake", "env", "lean", str(out)], cwd=ROOT, capture_output=True, text=True
        )
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        self.assertNotIn("sorry", r.stdout)

    def test_passing_fit_typechecks(self) -> None:
        self._check(load_fit(EXAMPLE), "/tmp/tolstack_gen_fit_ok.lean")

    def test_failing_fit_typechecks(self) -> None:
        fit = load_fit(EXAMPLE)
        bad = replace(fit, name="dowel fit loose", pin=replace(fit.pin, tol=80, mod="RFS"))
        self.assertFalse(bad.ok())
        self._check(bad, "/tmp/tolstack_gen_fit_bad.lean")


if __name__ == "__main__":
    unittest.main()
