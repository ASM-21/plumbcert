"""Tests for floating parts, datum feature shift and composite frames (Stage 1D).

Parity tests pin the verdicts the Lean kernel proved in
TolStack/DatumExamples.lean. Property tests check the statements of
TolStack/Float.lean and TolStack/Datum.lean on random designs, using exact
`Fraction` arithmetic: every claimed placement is checked by substitution, and
every claimed blocking configuration is checked against a brute-force search
that does not use the closed-form rule.
"""

from __future__ import annotations

import itertools
import json
import random
import subprocess
import unittest
from dataclasses import replace
from fractions import Fraction
from pathlib import Path

from tolstack.joints import (
    Composite,
    CompositeMate,
    DatumJoint,
    DatumRef,
    FloatFit,
    FloatPattern2,
    Mate2,
    bolt_position,
    composite_accepts2,
    datum_joint_placement,
    datum_pattern_placement,
    dfs_accepts_single,
    dfs_conforms,
    fits_at,
    in_disk,
    joint_to_lean,
    load_joint,
    mate_placement,
    meet2,
    parse_joint,
    report_joint,
    plate_placement,
    spacing_ok,
)
from tolstack.position import Feature, Fit, Part, nsq

from tests.test_position import random_conforming, random_feature

ROOT = Path(__file__).resolve().parents[2]
EX = ROOT / "examples"


def grid_points(lo: int, hi: int, den: int):
    """Rational grid for brute-force searches that ignore the closed-form rule."""
    for i in range(lo * den, hi * den + 1):
        for j in range(lo * den, hi * den + 1):
            yield Fraction(i, den), Fraction(j, den)


def random_shift(rng: random.Random, r: int) -> tuple[Fraction, Fraction]:
    """An integer point in the closed disk of radius r about the origin.

    Integer, because a measured axis is an integer and a zero-width zone pins
    the axis to the shift itself.
    """
    while True:
        x, y = rng.randint(-r, r), rng.randint(-r, r)
        if x * x + y * y <= r * r:
            return Fraction(x), Fraction(y)


def conforming_about(rng: random.Random, f: Feature, centre) -> Part:
    """A conforming integer part whose axis lies in its zone about `centre`."""
    while True:
        s = rng.randint(f.lo, f.hi)
        z = f.zone(s)
        cx, cy = int(centre[0]), int(centre[1])
        p = Part(s, cx + rng.randint(-z, z), cy + rng.randint(-z, z))
        if in_disk((Fraction(p.dx), Fraction(p.dy)), centre, z):
            return p


class TestParityWithLean(unittest.TestCase):
    """Verdicts proved by `decide` in TolStack/DatumExamples.lean."""

    def test_m10(self) -> None:
        j = load_joint(EX / "m10_float.json")
        self.assertIsInstance(j, FloatFit)
        self.assertEqual((j.ok_per_hole(), j.ok(), j.slack), (False, True, 0))  # m10_verdicts
        self.assertFalse(replace(j, hole_a=replace(j.hole_a, tol=1401)).ok())  # m10_is_tight

    def test_m8_joint(self) -> None:
        h = lambda tol: Feature("hole", 9000, 9100, tol)  # noqa: E731
        b1, b2 = FloatFit(h(1200), h(1000), 8000), FloatFit(h(800), h(1000), 8000)
        self.assertEqual((b1.ok(), b2.ok(), FloatPattern2(b1, b2).ok()), (False, True, True))
        self.assertFalse(FloatPattern2(replace(b1, hole_a=h(1201)), b2).ok())

    def test_cover(self) -> None:
        m = load_joint(EX / "cover_composite.json")
        self.assertIsInstance(m, CompositeMate)
        self.assertTrue(m.ok())
        self.assertEqual(m.upper_mate.fit1.margin, -900)
        self.assertEqual((m.lower_mate.fit1.margin, m.lower_mate.fit2.margin), (0, 0))
        self.assertFalse(replace(m, hole1=replace(m.hole1, frtz=61)).ok())
        # cover_inspection
        self.assertTrue(composite_accepts2(m.hole1, m.hole2, Part(6100, 300, 0), Part(6100, 300, 60)))
        self.assertFalse(composite_accepts2(m.hole1, m.hole2, Part(6100, 300, 0), Part(6100, -300, 0)))
        self.assertTrue(composite_accepts2(m.hole1, m.hole2, Part(6100, 300, 0), Part(6100, 180, 0)))
        self.assertFalse(composite_accepts2(m.hole1, m.hole2, Part(6100, 300, 0), Part(6100, 179, 0)))

    def test_flange_dfs(self) -> None:
        bore = DatumRef("hole", 20000, 20033, 20000)
        hole = Feature("hole", 6600, 6700, 200)
        self.assertTrue(dfs_accepts_single(bore, 20033, hole, Part(6650, 283, 0)))
        self.assertFalse(dfs_accepts_single(bore, 20000, hole, Part(6650, 283, 0)))
        self.assertFalse(dfs_accepts_single(bore, 20033, hole, Part(6650, 284, 0)))
        # flange_shift_is_shared: each alone passes, together the spacing fails
        a, b = Part(6600, 220, 0), Part(6600, -220, 0)
        self.assertTrue(dfs_accepts_single(bore, 20033, hole, a))
        self.assertTrue(dfs_accepts_single(bore, 20033, hole, b))
        self.assertFalse(spacing_ok(hole, a, hole, b))

    def test_flange_joint(self) -> None:
        j = load_joint(EX / "flange_datum.json")
        self.assertIsInstance(j, DatumJoint)
        self.assertEqual((j.fit.ok(), j.fit.margin, j.ok()), (False, -20, True))
        self.assertFalse(replace(j, fit=replace(j.fit, pin=replace(j.fit.pin, tol=421))).ok())


class TestMeet2(unittest.TestCase):
    def test_witness_lies_in_both_disks(self) -> None:
        rng = random.Random(10)
        hits = 0
        for _ in range(3000):
            d1 = (rng.randint(-50, 50), rng.randint(-50, 50))
            d2 = (rng.randint(-50, 50), rng.randint(-50, 50))
            c1, c2 = rng.randint(0, 60), rng.randint(0, 60)
            t = meet2(d1, c1, d2, c2)
            close = nsq(d1[0] - d2[0], d1[1] - d2[1]) <= (c1 + c2) ** 2
            self.assertEqual(t is not None, close)
            if t is not None:
                hits += 1
                self.assertTrue(in_disk(t, d1, c1) and in_disk(t, d2, c2))
        self.assertGreater(hits, 300)

    def test_far_disks_share_no_grid_point(self) -> None:
        # Independent of the closed form: search a fine rational grid.
        for d1, c1, d2, c2 in [((0, 0), 2, (5, 0), 2), ((0, 0), 1, (2, 2), 1), ((-3, 1), 0, (0, 1), 2)]:
            self.assertIsNone(meet2(d1, c1, d2, c2))
            self.assertFalse(any(in_disk(p, d1, c1) and in_disk(p, d2, c2)
                                 for p in grid_points(-6, 6, 4)))


class TestFloatFit(unittest.TestCase):
    def test_ok_design_always_passes(self) -> None:
        rng = random.Random(11)
        n = 0
        while n < 300:
            ff = FloatFit(random_feature(rng, "hole"), random_feature(rng, "hole"), rng.randint(0, 1100))
            if not ff.ok():
                continue
            n += 1
            for _ in range(15):
                a, b = random_conforming(rng, ff.hole_a), random_conforming(rng, ff.hole_b)
                t = bolt_position(ff.f, a, b)
                self.assertIsNotNone(t)
                self.assertTrue(in_disk(t, (a.dx, a.dy), a.size - ff.f))
                self.assertTrue(in_disk(t, (b.dx, b.dy), b.size - ff.f))

    def test_per_hole_rule_is_sufficient(self) -> None:
        rng = random.Random(12)
        for _ in range(2000):
            ff = FloatFit(random_feature(rng, "hole"), random_feature(rng, "hole"), rng.randint(0, 1100))
            if ff.ok_per_hole():
                self.assertTrue(ff.ok())

    def test_failing_design_blocked_by_search(self) -> None:
        # Small designs so a rational grid search is exhaustive enough to matter.
        checked = 0
        for la, ta, lb, tb, f in itertools.product(range(4, 7), range(0, 3), range(4, 7), range(0, 3), range(3, 6)):
            ff = FloatFit(Feature("hole", la, la + 1, ta), Feature("hole", lb, lb + 1, tb), f)
            if ff.ok():
                continue
            a, b = ff.blocking_pair()
            self.assertTrue(ff.hole_a.accepts(a) and ff.hole_b.accepts(b))
            self.assertIsNone(bolt_position(f, a, b))
            if f <= a.size and f <= b.size:
                self.assertFalse(any(in_disk(p, (a.dx, a.dy), a.size - f) and in_disk(p, (b.dx, b.dy), b.size - f)
                                     for p in grid_points(-4, 4, 3)))
            checked += 1
        self.assertGreater(checked, 50)


class TestFloatPattern2(unittest.TestCase):
    def test_ok_pattern_aligns(self) -> None:
        rng = random.Random(13)
        n = 0
        while n < 200:
            f1, f2 = rng.randint(0, 1100), rng.randint(0, 1100)
            fp = FloatPattern2(FloatFit(random_feature(rng, "hole"), random_feature(rng, "hole"), f1),
                               FloatFit(random_feature(rng, "hole"), random_feature(rng, "hole"), f2))
            if not fp.ok():
                continue
            n += 1
            for _ in range(10):
                a1, b1 = random_conforming(rng, fp.bolt1.hole_a), random_conforming(rng, fp.bolt1.hole_b)
                a2, b2 = random_conforming(rng, fp.bolt2.hole_a), random_conforming(rng, fp.bolt2.hole_b)
                t = plate_placement(f1, f2, a1, b1, a2, b2)
                self.assertIsNotNone(t)
                for a, b, f in ((a1, b1, f1), (a2, b2, f2)):
                    # With plate B moved by t, each bolt's two holes overlap by a bolt.
                    gap = (a.size - f) + (b.size - f)
                    self.assertTrue(in_disk((b.dx + t[0], b.dy + t[1]), (a.dx, a.dy), gap))

    def test_failing_pattern_blocked(self) -> None:
        rng = random.Random(14)
        n = 0
        while n < 200:
            fp = FloatPattern2(FloatFit(random_feature(rng, "hole"), random_feature(rng, "hole"), rng.randint(0, 1100)),
                               FloatFit(random_feature(rng, "hole"), random_feature(rng, "hole"), rng.randint(0, 1100)))
            if fp.ok() or not fp.wf:
                continue
            n += 1
            a1, b1, a2, b2 = fp.blocking_parts()
            for f, p in ((fp.bolt1.hole_a, a1), (fp.bolt1.hole_b, b1), (fp.bolt2.hole_a, a2), (fp.bolt2.hole_b, b2)):
                self.assertTrue(f.accepts(p))
            self.assertIsNone(plate_placement(fp.bolt1.f, fp.bolt2.f, a1, b1, a2, b2))


class TestMate2AndComposite(unittest.TestCase):
    def _random_mate(self, rng: random.Random) -> Mate2:
        return Mate2(Fit(random_feature(rng, "hole"), random_feature(rng, "pin")),
                     Fit(random_feature(rng, "hole"), random_feature(rng, "pin")))

    def test_ok_mate_assembles_with_group_shifts(self) -> None:
        rng = random.Random(15)
        n = 0
        while n < 300:
            m = self._random_mate(rng)
            if not m.ok():
                continue
            n += 1
            for _ in range(10):
                th, tp = random_shift(rng, 400), random_shift(rng, 400)
                h1, h2 = conforming_about(rng, m.fit1.hole, th), conforming_about(rng, m.fit2.hole, th)
                p1, p2 = conforming_about(rng, m.fit1.pin, tp), conforming_about(rng, m.fit2.pin, tp)
                t = mate_placement(h1, p1, h2, p2)
                self.assertIsNotNone(t)
                self.assertTrue(fits_at(h1, p1, t) and fits_at(h2, p2, t))

    def test_pairwise_rule_is_sufficient_not_necessary(self) -> None:
        rng = random.Random(16)
        traded = 0
        for _ in range(3000):
            m = self._random_mate(rng)
            if m.fit1.ok() and m.fit2.ok():
                self.assertTrue(m.ok())
            if m.ok() and not (m.fit1.ok() and m.fit2.ok()):
                traded += 1
        self.assertGreater(traded, 0)

    def test_failing_mate_blocked(self) -> None:
        rng = random.Random(17)
        n = 0
        while n < 300:
            m = self._random_mate(rng)
            if m.ok():
                continue
            n += 1
            h1, p1, h2, p2 = m.blocking_parts()
            self.assertTrue(m.fit1.hole.accepts(h1) and m.fit1.pin.accepts(p1))
            self.assertTrue(m.fit2.hole.accepts(h2) and m.fit2.pin.accepts(p2))
            self.assertIsNone(mate_placement(h1, p1, h2, p2))

    def test_upper_segment_never_changes_verdict(self) -> None:
        rng = random.Random(18)
        for _ in range(500):
            cs = []
            for kind in ("hole", "hole", "pin", "pin"):
                f = random_feature(rng, kind)
                cs.append(Composite(f, rng.randint(0, f.tol)))
            m = CompositeMate(*cs)
            bumped = CompositeMate(*[replace(c, feature=replace(c.feature, tol=c.feature.tol + rng.randint(0, 900)))
                                     for c in cs])
            self.assertEqual(m.ok(), bumped.ok())

    def test_accepts2_matches_a_shared_shift(self) -> None:
        rng = random.Random(19)
        for _ in range(1500):
            f = random_feature(rng, "hole", scale=200)
            c = Composite(f, rng.randint(0, f.tol))
            p1, p2 = random_conforming(rng, f), random_conforming(rng, f)
            ok = composite_accepts2(c, c, p1, p2)
            lo = c.lower
            t = meet2((p1.dx, p1.dy), lo.zone(p1.size), (p2.dx, p2.dy), lo.zone(p2.size))
            self.assertEqual(ok, t is not None)  # both parts already pass the upper zone


class TestDatumShift(unittest.TestCase):
    def _datum(self, rng: random.Random, kind: str) -> DatumRef:
        lo = rng.randint(2000, 3000)
        hi = lo + rng.randint(0, 60)
        mmb = lo - rng.randint(0, 30) if kind == "hole" else hi + rng.randint(0, 30)
        return DatumRef(kind, lo, hi, mmb)  # type: ignore[arg-type]

    def test_single_feature_dfs_is_a_bonus(self) -> None:
        rng = random.Random(20)
        for _ in range(1500):
            d = self._datum(rng, rng.choice(["hole", "pin"]))
            f = random_feature(rng, rng.choice(["hole", "pin"]), scale=300)
            ds = rng.randint(d.lo, d.hi)
            s = rng.randint(f.lo, f.hi)
            r = d.shift(ds) + f.zone(s) + 20
            p = Part(s, rng.randint(-r, r), rng.randint(-r, r))
            ok = dfs_accepts_single(d, ds, f, p)
            shift = meet2((0, 0), d.shift(ds), (p.dx, p.dy), f.zone(s))
            self.assertEqual(ok, shift is not None)
            if shift is not None:
                self.assertTrue(dfs_conforms(d, ds, shift, [(f, p)]))

    def test_datum_pattern_assembles_any_size(self) -> None:
        # datum_pattern_assembles: three located fits, explicit placement.
        rng = random.Random(21)
        n = 0
        while n < 150:
            da, db = self._datum(rng, "hole"), self._datum(rng, "pin")
            if db.mmb > da.mmb:
                continue
            fits = [Fit(random_feature(rng, "hole"), random_feature(rng, "pin")) for _ in range(3)]
            if not all(f.ok() for f in fits):
                continue
            n += 1
            dsa, dsb = rng.randint(da.lo, da.hi), rng.randint(db.lo, db.hi)
            sa, sb = random_shift(rng, da.shift(dsa)), random_shift(rng, db.shift(dsb))
            holes = [conforming_about(rng, f.hole, sa) for f in fits]
            pins = [conforming_about(rng, f.pin, sb) for f in fits]
            self.assertTrue(dfs_conforms(da, dsa, sa, list(zip([f.hole for f in fits], holes))))
            self.assertTrue(dfs_conforms(db, dsb, sb, list(zip([f.pin for f in fits], pins))))
            t = datum_pattern_placement(sa, sb)
            self.assertTrue(fits_at(Part(dsa), Part(dsb), t))
            for h, p in zip(holes, pins):
                self.assertTrue(fits_at(h, p, t))

    def test_datum_joint_exact(self) -> None:
        rng = random.Random(22)
        seen = {True: 0, False: 0}
        while min(seen.values()) < 150:
            j = DatumJoint(self._datum(rng, "hole"), self._datum(rng, "pin"),
                           Fit(random_feature(rng, "hole"), random_feature(rng, "pin")))
            if not j.wf:
                continue
            ok = j.ok()
            seen[ok] += 1
            if ok:
                dsa, dsb = rng.randint(j.datum_a.lo, j.datum_a.hi), rng.randint(j.datum_b.lo, j.datum_b.hi)
                sa, sb = random_shift(rng, j.datum_a.shift(dsa)), random_shift(rng, j.datum_b.shift(dsb))
                h, p = conforming_about(rng, j.fit.hole, sa), conforming_about(rng, j.fit.pin, sb)
                t = datum_joint_placement(dsa, dsb, h, p)
                self.assertIsNotNone(t)
                self.assertTrue(fits_at(Part(dsa), Part(dsb), t) and fits_at(h, p, t))
            else:
                dsa, dsb, h, p = j.blocking_parts()
                self.assertTrue(dfs_accepts_single(j.datum_a, dsa, j.fit.hole, h))
                self.assertTrue(dfs_accepts_single(j.datum_b, dsb, j.fit.pin, p))
                self.assertIsNone(datum_joint_placement(dsa, dsb, h, p))


class TestJson(unittest.TestCase):
    def test_rejects_bad_input(self) -> None:
        d = json.loads((EX / "cover_composite.json").read_text())
        d["hole1"]["frtz"] = 600
        with self.assertRaises(ValueError):
            parse_joint(d)
        d = json.loads((EX / "flange_datum.json").read_text())
        d["datum_hole"]["mmb"] = 20010
        with self.assertRaises(ValueError):
            parse_joint(d)
        with self.assertRaises(ValueError):
            parse_joint({"type": "mystery"})


class TestGeneratedLeanCompiles(unittest.TestCase):
    """JSON -> Lean -> kernel check, passing and failing. Skipped without Lean."""

    def _check(self, j, path: str) -> None:
        if subprocess.run(["which", "lake"], capture_output=True).returncode != 0:
            self.skipTest("lake not on PATH")
        if not (ROOT / ".lake" / "build").exists():
            self.skipTest("TolStack not built; run lake build first")
        src = joint_to_lean(j)
        self.assertNotIn("sorry", src)
        out = Path(path)
        out.write_text(src)
        r = subprocess.run(["lake", "env", "lean", str(out)], cwd=ROOT, capture_output=True, text=True)
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)

    def test_examples_and_failing_variants(self) -> None:
        m10 = load_joint(EX / "m10_float.json")
        cover = load_joint(EX / "cover_composite.json")
        flange = load_joint(EX / "flange_datum.json")
        cases = [
            (m10, "m10_ok"), (replace(m10, hole_a=replace(m10.hole_a, tol=1401)), "m10_bad"),
            (cover, "cover_ok"), (replace(cover, hole1=replace(cover.hole1, frtz=61)), "cover_bad"),
            (flange, "flange_ok"),
            (replace(flange, fit=replace(flange.fit, pin=replace(flange.fit.pin, tol=421))), "flange_bad"),
        ]
        for j, tag in cases:
            with self.subTest(tag):
                self._check(j, f"/tmp/tolstack_gen_{tag}.lean")


if __name__ == "__main__":
    unittest.main()


class TestRotation(unittest.TestCase):
    """Stage 1E, TolStack/Rigid.lean and TolStack/RigidExamples.lean."""

    @staticmethod
    def _triples(n: int):
        """Rational rotations (a, b, c), a^2 + b^2 = c^2, from Euclid's formula, all quadrants."""
        out = []
        for m in range(1, n):
            for k in range(0, m):
                a, b, c = m * m - k * k, 2 * m * k, m * m + k * k
                for sa, sb in ((1, 1), (1, -1), (-1, 1), (-1, -1)):
                    out.append((sa * a, sb * b, c))
                    out.append((sb * b, sa * a, c))
        return out

    def test_blocked_mate_stays_blocked_when_turned(self) -> None:
        # Search over turns and a translation grid, independent of the gap lemma.
        rng = random.Random(41)
        rots = self._triples(8)
        n = 0
        while n < 40:
            m = TestMate2AndComposite._random_mate(None, rng)  # type: ignore[arg-type]
            if m.ok():
                continue
            h1, p1, h2, p2 = m.blocking_parts()
            L = m.fit1.pin.tol + m.fit2.pin.tol + rng.randint(0, 3000)
            holes = [(Fraction(h1.dx), Fraction(h1.dy)), (Fraction(L + h2.dx), Fraction(h2.dy))]
            pins = [(Fraction(p1.dx), Fraction(p1.dy)), (Fraction(L + p2.dx), Fraction(p2.dy))]
            radii = [h1.size - p1.size, h2.size - p2.size]
            if min(radii) < 0:
                continue  # a size failure blocks outright; nothing to turn
            n += 1
            for a, b, c in rots:
                turned = [(Fraction(a * x - b * y, c), Fraction(b * x + a * y, c)) for x, y in pins]
                # pin 1 must sit within r1 of hole 1, so the translation is near that offset
                t0 = (holes[0][0] - turned[0][0], holes[0][1] - turned[0][1])
                for dx in range(-radii[0], radii[0] + 1, max(1, radii[0] // 4)):
                    for dy in range(-radii[0], radii[0] + 1, max(1, radii[0] // 4)):
                        t = (t0[0] + dx, t0[1] + dy)
                        fits = all(in_disk((q[0] + t[0], q[1] + t[1]), hc, r)
                                   for q, hc, r in zip(turned, holes, radii))
                        self.assertFalse(fits)

    def test_rotation_example_parity(self) -> None:
        a, b, c = 19998, 400, 20002
        self.assertEqual(a * a + b * b, c * c)
        sites = [((0, 0), (0, 0)), ((20002, 0), (-4, -400)), ((0, 20002), (400, -4))]
        pin_f = Feature("pin", 5990, 6000, 401)
        for (x, y), (dx, dy) in sites:
            self.assertTrue(pin_f.accepts(Part(6000, dx, dy)))
            u, v = x + dx, y + dy
            self.assertEqual((a * u - b * v, b * u + a * v), (c * x, c * y))
        self.assertFalse(replace(pin_f, tol=400).accepts(Part(6000, -4, -400)))
        # Translation alone: t within 10 of each (hole - pin) offset; sites 1 and 2 already disagree.
        self.assertIsNone(meet2((0, 0), 10, (4, 400), 10))

    def test_report_names_the_rotation_condition(self) -> None:
        data = json.loads((EX / "flange_datum.json").read_text())
        data["pin"]["tol"] += 1
        out = report_joint(parse_joint(data))
        self.assertIn("with rotation           : FAIL (features at least 0.211 apart)", out)
        ok = report_joint(load_joint(EX / "cover_composite.json"))
        self.assertIn("with rotation               : PASS", ok)
