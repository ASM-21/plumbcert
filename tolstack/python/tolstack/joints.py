"""Floating parts, datum feature shift and composite frames (Stage 1D).

Mirrors TolStack/Float.lean and TolStack/Datum.lean. All lengths are integer
micrometres with diametral offsets, as in `position.py`. Placements are
rational: every function that claims a placement exists also returns it, as an
exact `Fraction` pair, so a test can check the claim with no rounding at all.

Design checks (all exact, i.e. sound and complete, proved in Lean):

* `FloatFit.ok`        one fastener through holes in two located plates
* `FloatPattern2.ok`   two fasteners, two plates located only by the fasteners
* `Mate2.ok`           two pins into two holes, both parts floating
* `CompositeMate.ok`   the same with composite callouts (only the lower segment
                       matters)
* `DatumJoint.ok`      datum boss in datum bore plus one located pin in one
                       located hole, both located at MMB

`datum_pattern_placement` is the sufficient, any-size construction behind
`Datum.datum_pattern_assembles`.
"""

from __future__ import annotations

import json
from dataclasses import dataclass, replace
from fractions import Fraction
from pathlib import Path
from typing import Any, Literal

from .model import mm
from .position import Feature, Fit, Part, nsq, _parse_feature

Point = tuple[Fraction, Fraction]


# --- two disks ----------------------------------------------------------------


def meet2(d1: tuple[int, int], c1: int, d2: tuple[int, int], c2: int) -> Point | None:
    """A point in both closed disks, or None. Mirrors `Float.meet2_iff`.

    The witness is the one the Lean proof uses: `(c2*d1 + c1*d2) / (c1 + c2)`.
    """
    if c1 < 0 or c2 < 0:
        return None
    s = c1 + c2
    if nsq(d1[0] - d2[0], d1[1] - d2[1]) > s * s:
        return None
    if s == 0:
        return Fraction(d1[0]), Fraction(d1[1])
    return (Fraction(c2 * d1[0] + c1 * d2[0], s), Fraction(c2 * d1[1] + c1 * d2[1], s))


def in_disk(p: Point, centre: tuple[Fraction | int, Fraction | int], r: Fraction | int) -> bool:
    """Exact rational test ‖p − centre‖ ≤ r with r ≥ 0."""
    dx, dy = p[0] - centre[0], p[1] - centre[1]
    return r >= 0 and dx * dx + dy * dy <= Fraction(r) * r


def fits_at(hole: Part, pin: Part, t: Point) -> bool:
    """Pin part translated by `t` enters the hole. Mirrors `Assembles` on the
    scaled scene."""
    return pin.size <= hole.size and in_disk((pin.dx + t[0], pin.dy + t[1]), (hole.dx, hole.dy),
                                             hole.size - pin.size)


# --- one floating fastener ------------------------------------------------------


def bolt_position(f: int, a: Part, b: Part) -> Point | None:
    """Where a fastener of size `f` can sit to pass holes `a` and `b`, or None."""
    if f > a.size or f > b.size:
        return None
    return meet2((a.dx, a.dy), a.size - f, (b.dx, b.dy), b.size - f)


@dataclass(frozen=True)
class FloatFit:
    hole_a: Feature
    hole_b: Feature
    f: int
    name: str = ""

    @property
    def wf(self) -> bool:
        return (self.hole_a.wf and self.hole_b.wf
                and self.hole_a.kind == "hole" and self.hole_b.kind == "hole")

    @property
    def slack(self) -> int:
        return (self.hole_a.vc - self.f) + (self.hole_b.vc - self.f)

    def ok(self) -> bool:
        return self.f <= self.hole_a.lo and self.f <= self.hole_b.lo and self.slack >= 0

    def ok_per_hole(self) -> bool:
        return self.f <= self.hole_a.vc and self.f <= self.hole_b.vc

    def blocking_pair(self) -> tuple[Part, Part]:
        """`FloatFit.exists_blocked_of_not_ok`'s witness."""
        return Part(self.hole_a.lo, -self.hole_a.tol, 0), Part(self.hole_b.lo, self.hole_b.tol, 0)


# --- two fasteners, two floating plates -------------------------------------------


@dataclass(frozen=True)
class FloatPattern2:
    bolt1: FloatFit
    bolt2: FloatFit
    name: str = ""

    @property
    def wf(self) -> bool:
        return self.bolt1.wf and self.bolt2.wf

    def ok(self) -> bool:
        b1, b2 = self.bolt1, self.bolt2
        return (b1.f <= b1.hole_a.lo and b1.f <= b1.hole_b.lo and b2.f <= b2.hole_a.lo
                and b2.f <= b2.hole_b.lo and b1.slack + b2.slack >= 0)

    def blocking_parts(self) -> tuple[Part, Part, Part, Part]:
        b1, b2 = self.bolt1, self.bolt2
        return (Part(b1.hole_a.lo, -b1.hole_a.tol, 0), Part(b1.hole_b.lo, b1.hole_b.tol, 0),
                Part(b2.hole_a.lo, b2.hole_a.tol, 0), Part(b2.hole_b.lo, -b2.hole_b.tol, 0))


def plate_placement(f1: int, f2: int, a1: Part, b1: Part, a2: Part, b2: Part) -> Point | None:
    """Translation of plate B under which both bolts pass, or None. Mirrors
    `Float.platesAlign_iff`."""
    if f1 > min(a1.size, b1.size) or f2 > min(a2.size, b2.size):
        return None
    c1 = (a1.size - f1) + (b1.size - f1)
    c2 = (a2.size - f2) + (b2.size - f2)
    return meet2((a1.dx - b1.dx, a1.dy - b1.dy), c1, (a2.dx - b2.dx, a2.dy - b2.dy), c2)


# --- mating patterns ----------------------------------------------------------------


@dataclass(frozen=True)
class Mate2:
    fit1: Fit
    fit2: Fit
    name: str = ""

    @property
    def wf(self) -> bool:
        return self.fit1.wf and self.fit2.wf

    def ok(self) -> bool:
        return (self.fit1.pin.hi <= self.fit1.hole.lo and self.fit2.pin.hi <= self.fit2.hole.lo
                and self.fit1.margin + self.fit2.margin >= 0)

    def blocking_parts(self) -> tuple[Part, Part, Part, Part]:
        """(h1, p1, h2, p2) from `Mate2.exists_blocked_of_not_ok`."""
        f1, f2 = self.fit1, self.fit2
        return (Part(f1.hole.lo, -f1.hole.tol, 0), Part(f1.pin.hi, f1.pin.tol, 0),
                Part(f2.hole.lo, f2.hole.tol, 0), Part(f2.pin.hi, -f2.pin.tol, 0))


def mate_placement(h1: Part, p1: Part, h2: Part, p2: Part) -> Point | None:
    """Translation of the pin part under which both pins enter, or None.
    Mirrors `Mate2.assembled_iff`."""
    if p1.size > h1.size or p2.size > h2.size:
        return None
    return meet2((h1.dx - p1.dx, h1.dy - p1.dy), h1.size - p1.size,
                 (h2.dx - p2.dx, h2.dy - p2.dy), h2.size - p2.size)


def spacing_ok(f1: Feature, p1: Part, f2: Feature, p2: Part) -> bool:
    """Two features conform to a shared group (lower-segment) tolerance.
    Mirrors `Float.lower2_iff`."""
    if not (f1.lo <= p1.size <= f1.hi and f2.lo <= p2.size <= f2.hi):
        return False
    z = f1.zone(p1.size) + f2.zone(p2.size)
    return nsq(p1.dx - p2.dx, p1.dy - p2.dy) <= z * z


# --- composite callouts -------------------------------------------------------------


@dataclass(frozen=True)
class Composite:
    feature: Feature
    frtz: int

    @property
    def wf(self) -> bool:
        return self.feature.wf and 0 <= self.frtz <= self.feature.tol

    @property
    def lower(self) -> Feature:
        return replace(self.feature, tol=self.frtz)


def composite_accepts2(c1: Composite, c2: Composite, p1: Part, p2: Part) -> bool:
    """Mirrors `Datum.Composite.accepts2`."""
    return (c1.feature.accepts(p1) and c2.feature.accepts(p2)
            and spacing_ok(c1.lower, p1, c2.lower, p2))


@dataclass(frozen=True)
class CompositeMate:
    hole1: Composite
    hole2: Composite
    pin1: Composite
    pin2: Composite
    name: str = ""

    @property
    def wf(self) -> bool:
        return (all(c.wf for c in (self.hole1, self.hole2, self.pin1, self.pin2))
                and self.hole1.feature.kind == "hole" and self.hole2.feature.kind == "hole"
                and self.pin1.feature.kind == "pin" and self.pin2.feature.kind == "pin")

    @property
    def lower_mate(self) -> Mate2:
        return Mate2(Fit(self.hole1.lower, self.pin1.lower), Fit(self.hole2.lower, self.pin2.lower),
                     self.name)

    @property
    def upper_mate(self) -> Mate2:
        return Mate2(Fit(self.hole1.feature, self.pin1.feature),
                     Fit(self.hole2.feature, self.pin2.feature), self.name)

    def ok(self) -> bool:
        return self.lower_mate.ok()


# --- datum feature shift -----------------------------------------------------------


@dataclass(frozen=True)
class DatumRef:
    kind: Literal["hole", "pin"]
    lo: int
    hi: int
    mmb: int
    label: str = ""

    def shift(self, s: int) -> int:
        return s - self.mmb if self.kind == "hole" else self.mmb - s

    @property
    def wf(self) -> bool:
        return self.lo <= self.hi and self.shift(self.lo) >= 0 and self.shift(self.hi) >= 0


def dfs_accepts_single(d: DatumRef, ds: int, f: Feature, p: Part) -> bool:
    """Mirrors `Datum.dfs_single_iff`: DFS acts as an extra bonus."""
    if not (d.lo <= ds <= d.hi and f.lo <= p.size <= f.hi):
        return False
    r = d.shift(ds) + f.zone(p.size)
    return nsq(p.dx, p.dy) <= r * r


def dfs_conforms(d: DatumRef, ds: int, shift: Point, parts: list[tuple[Feature, Part]]) -> bool:
    """A given shift is admissible and puts every feature in its zone."""
    if not d.lo <= ds <= d.hi or not in_disk(shift, (0, 0), d.shift(ds)):
        return False
    return all(f.lo <= p.size <= f.hi and in_disk((p.dx, p.dy), shift, f.zone(p.size))
               for f, p in parts)


def datum_pattern_placement(shift_a: Point, shift_b: Point) -> Point:
    """`Datum.datum_pattern_assembles`'s placement: align the two shifted datum
    frames."""
    return shift_a[0] - shift_b[0], shift_a[1] - shift_b[1]


@dataclass(frozen=True)
class DatumJoint:
    datum_a: DatumRef
    datum_b: DatumRef
    fit: Fit
    name: str = ""

    @property
    def wf(self) -> bool:
        return (self.datum_a.wf and self.datum_b.wf and self.datum_a.kind == "hole"
                and self.datum_b.kind == "pin" and self.fit.wf)

    def ok(self) -> bool:
        return (self.datum_b.hi <= self.datum_a.lo and self.fit.pin.hi <= self.fit.hole.lo
                and self.fit.margin + (self.datum_a.mmb - self.datum_b.mmb) >= 0)

    def blocking_parts(self) -> tuple[int, int, Part, Part]:
        """(dsA, dsB, hole, pin) from `DatumJoint.exists_blocked_of_not_ok`."""
        a, b, fit = self.datum_a, self.datum_b, self.fit
        return (a.lo, b.hi, Part(fit.hole.lo, a.shift(a.lo) + fit.hole.tol, 0),
                Part(fit.pin.hi, -(b.shift(b.hi) + fit.pin.tol), 0))


def datum_joint_placement(dsa: int, dsb: int, h: Part, p: Part) -> Point | None:
    """Placement of part B with the boss in the bore and the pin in its hole."""
    if dsb > dsa or p.size > h.size:
        return None
    return meet2((0, 0), dsa - dsb, (h.dx - p.dx, h.dy - p.dy), h.size - p.size)


# --- reports ------------------------------------------------------------------------


def _verdict(ok: bool) -> str:
    return "PASS" if ok else "FAIL"


def _blocking(rows: list[tuple[str, Part]]) -> list[str]:
    """Render a blocking configuration: each conforming part the checker names."""
    out = ["  blocking parts (size; axis offset x, y as a CMM reports position):"]
    out += [f"    {label}: {mm(p.size)}; {mm(p.dx)}, {mm(p.dy)}" for label, p in rows]
    return out


def _rotation(ok: bool, need: int) -> str:
    """Stage 1E: a turn never changes a two-feature verdict. A pass stays a pass
    outright; a fail stays a fail once the features are farther apart (centre to
    centre) than the diametral tolerance `need` lets the blocking part wander,
    which is `need / 2`. Mirrors the hypotheses of the `rigid_iff` theorems."""
    if ok:
        return "PASS"
    return f"FAIL (features at least {mm((need + 1) // 2)} apart)"


def report_float_fit(ff: FloatFit) -> str:
    lines = [
        f"Floating fastener report: {ff.name} (all values in mm)",
        f"  fastener max size : {mm(ff.f)}",
        f"  {ff.hole_a.label}: [{mm(ff.hole_a.lo)}, {mm(ff.hole_a.hi)}]  pos dia {mm(ff.hole_a.tol)}  VC {mm(ff.hole_a.vc)}",
        f"  {ff.hole_b.label}: [{mm(ff.hole_b.lo)}, {mm(ff.hole_b.hi)}]  pos dia {mm(ff.hole_b.tol)}  VC {mm(ff.hole_b.vc)}",
        f"  combined slack    : {mm(ff.slack)}",
        f"  per-hole rule     : {_verdict(ff.ok_per_hole())}",
        f"  exact check       : {_verdict(ff.ok())}",
    ]
    if not ff.ok():
        a, b = ff.blocking_pair()
        lines += _blocking([(ff.hole_a.label, a), (ff.hole_b.label, b)])
    return "\n".join(lines)


def report_composite_mate(m: CompositeMate) -> str:
    lm, um = m.lower_mate, m.upper_mate
    lines = [
        f"Composite mating report: {m.name} (all values in mm)",
        f"  pair 1 lower-segment margin : {mm(lm.fit1.margin)}",
        f"  pair 2 lower-segment margin : {mm(lm.fit2.margin)}",
        f"  upper-segment margins       : {mm(um.fit1.margin)}, {mm(um.fit2.margin)} (do not affect assembly)",
        f"  exact check                 : {_verdict(m.ok())}",
        f"  with rotation               : {_rotation(m.ok(), m.pin1.frtz + m.pin2.frtz)}",
    ]
    if not m.ok():
        h1, p1, h2, p2 = lm.blocking_parts()
        lines += _blocking([(m.hole1.feature.label, h1), (m.pin1.feature.label, p1),
                            (m.hole2.feature.label, h2), (m.pin2.feature.label, p2)])
    return "\n".join(lines)


def report_datum_joint(j: DatumJoint) -> str:
    lines = [
        f"Datum joint report: {j.name} (all values in mm)",
        f"  datum fit MMB clearance : {mm(j.datum_a.mmb - j.datum_b.mmb)}",
        f"  pattern fit VC margin   : {mm(j.fit.margin)}",
        f"  combined                : {mm(j.fit.margin + j.datum_a.mmb - j.datum_b.mmb)}",
        f"  pattern fit alone       : {_verdict(j.fit.ok())}",
        f"  exact check             : {_verdict(j.ok())}",
        f"  with rotation           : {_rotation(j.ok(), j.datum_b.mmb - j.datum_b.hi + j.fit.pin.tol)}",
    ]
    if not j.ok():
        dsa, dsb, h, p = j.blocking_parts()
        lines += _blocking([(j.datum_a.label, Part(dsa)), (j.datum_b.label, Part(dsb)),
                            (j.fit.hole.label, h), (j.fit.pin.label, p)])
    return "\n".join(lines)


# --- JSON ---------------------------------------------------------------------------


def _parse_datum(d: dict[str, Any], kind: Literal["hole", "pin"], where: str) -> DatumRef:
    lo, hi = int(d["lo"]), int(d["hi"])
    r = DatumRef(kind=kind, lo=lo, hi=hi, mmb=int(d.get("mmb", lo if kind == "hole" else hi)),
                 label=d.get("label", where))
    if not r.wf:
        raise ValueError(f"{where} ({r.label}): band inverted or MMB inside the size band")
    return r


def _parse_composite(d: dict[str, Any], kind: Literal["hole", "pin"], where: str) -> Composite:
    c = Composite(_parse_feature(d, kind, where), int(d["frtz"]))
    if not c.wf:
        raise ValueError(f"{where}: lower-segment tolerance must be between 0 and the upper")
    return c


def _units(data: dict[str, Any]) -> None:
    if data.get("units", "um") != "um":
        raise ValueError("only micrometre ('um') units are supported")


def parse_joint(data: dict[str, Any]) -> FloatFit | CompositeMate | DatumJoint:
    _units(data)
    t = data.get("type")
    name = data.get("name", t or "joint")
    if t == "float_fit":
        return FloatFit(_parse_feature(data["hole_a"], "hole", "hole_a"),
                        _parse_feature(data["hole_b"], "hole", "hole_b"), int(data["fastener_max"]), name)
    if t == "composite_mate":
        return CompositeMate(_parse_composite(data["hole1"], "hole", "hole1"),
                             _parse_composite(data["hole2"], "hole", "hole2"),
                             _parse_composite(data["pin1"], "pin", "pin1"),
                             _parse_composite(data["pin2"], "pin", "pin2"), name)
    if t == "datum_joint":
        return DatumJoint(_parse_datum(data["datum_hole"], "hole", "datum_hole"),
                          _parse_datum(data["datum_boss"], "pin", "datum_boss"),
                          Fit(_parse_feature(data["hole"], "hole", "hole"),
                              _parse_feature(data["pin"], "pin", "pin"), name), name)
    raise ValueError(f"unknown joint type {t!r}")


def is_joint(data: dict[str, Any]) -> bool:
    return data.get("type") in ("float_fit", "composite_mate", "datum_joint")


def load_joint(path: str | Path) -> FloatFit | CompositeMate | DatumJoint:
    return parse_joint(json.loads(Path(path).read_text()))


def report_joint(j: FloatFit | CompositeMate | DatumJoint) -> str:
    if isinstance(j, FloatFit):
        return report_float_fit(j)
    if isinstance(j, CompositeMate):
        return report_composite_mate(j)
    return report_datum_joint(j)


# --- Lean codegen -------------------------------------------------------------------


def _lean_str(s: str) -> str:
    return s.replace("\\", "\\\\").replace('"', '\\"')


def _feat(f: Feature) -> str:
    return (f'{{ label := "{_lean_str(f.label)}", kind := .{f.kind}, lo := {f.lo}, hi := {f.hi}, '
            f"tol := {f.tol}, mod := .{f.mod.lower()} }}")


def _datum(d: DatumRef) -> str:
    return (f'{{ label := "{_lean_str(d.label)}", kind := .{d.kind}, lo := {d.lo}, hi := {d.hi}, '
            f"mmb := {d.mmb} }}")


def _comp(c: Composite) -> str:
    return f"{{ feature := {_feat(c.feature)}, frtz := {c.frtz} }}"


def joint_to_lean(j: FloatFit | CompositeMate | DatumJoint) -> str:
    """A Lean module whose verdict theorem is a general theorem from
    TolStack.Float / TolStack.Datum applied to decided side conditions."""
    head = ["/-", "Generated by tolstack.joints.joint_to_lean. Do not edit by hand.", "-/",
            "import TolStack", "", "namespace TolStack", "namespace Generated", "",
            "open Position Float Datum", ""]
    if isinstance(j, FloatFit):
        body = ["def joint : FloatFit :=", f'  {{ name := "{_lean_str(j.name)}",',
                f"    holeA := {_feat(j.hole_a)},",
                f"    holeB := {_feat(j.hole_b)}, f := {j.f} }}", "",
                "theorem joint_wf : joint.Wf := by decide", "",
                f"theorem joint_slack : joint.slack = {j.slack} := by decide", ""]
        if j.ok():
            body += ["theorem joint_passes {a b : Part} (ha : joint.holeA.Accepts a) (hb : joint.holeB.Accepts b) :",
                     "    BoltPasses joint.f a b :=",
                     "  FloatFit.passes_of_ok joint_wf (by decide) ha hb (Int.le_refl _)"]
        else:
            body += ["theorem joint_blocked :",
                     "    ∃ a b, joint.holeA.Accepts a ∧ joint.holeB.Accepts b ∧ ¬ BoltPasses joint.f a b :=",
                     "  FloatFit.exists_blocked_of_not_ok joint_wf (by decide)"]
    elif isinstance(j, CompositeMate):
        body = ["def joint : CompositeMate :=", f'  {{ name := "{_lean_str(j.name)}",',
                f"    hole1 := {_comp(j.hole1)},", f"    hole2 := {_comp(j.hole2)},",
                f"    pin1 := {_comp(j.pin1)},", f"    pin2 := {_comp(j.pin2)} }}", "",
                "theorem joint_wf : joint.Wf := by decide", ""]
        if j.ok():
            body += ["theorem joint_assembles {h1 h2 p1 p2 : Part}",
                     "    (hH : Composite.Accepts2 joint.hole1 joint.hole2 h1 h2)",
                     "    (hP : Composite.Accepts2 joint.pin1 joint.pin2 p1 p2) : Mate2.Assembled h1 p1 h2 p2 :=",
                     "  CompositeMate.assembles_of_ok joint_wf (by decide) hH hP"]
        else:
            body += ["theorem joint_blocked : ∃ h1 h2 p1 p2, Composite.Accepts2 joint.hole1 joint.hole2 h1 h2 ∧",
                     "    Composite.Accepts2 joint.pin1 joint.pin2 p1 p2 ∧ ¬ Mate2.Assembled h1 p1 h2 p2 :=",
                     "  CompositeMate.exists_blocked_of_not_ok joint_wf (by decide)"]
    else:
        body = ["def joint : DatumJoint :=", f'  {{ name := "{_lean_str(j.name)}",',
                f"    datumA := {_datum(j.datum_a)},", f"    datumB := {_datum(j.datum_b)},",
                f"    fit := {{ hole := {_feat(j.fit.hole)}, pin := {_feat(j.fit.pin)} }} }}", "",
                "theorem joint_wf : joint.Wf := by decide", ""]
        if j.ok():
            body += ["theorem joint_assembles {dsA dsB : Int} {h p : Part}",
                     "    (hA : DfsAccepts joint.datumA dsA [(joint.fit.hole, h)])",
                     "    (hB : DfsAccepts joint.datumB dsB [(joint.fit.pin, p)]) : DatumJoint.Assembled dsA dsB h p :=",
                     "  DatumJoint.assembles_of_ok joint_wf (by decide) hA hB"]
        else:
            body += ["theorem joint_blocked : ∃ dsA dsB h p, DfsAccepts joint.datumA dsA [(joint.fit.hole, h)] ∧",
                     "    DfsAccepts joint.datumB dsB [(joint.fit.pin, p)] ∧ ¬ DatumJoint.Assembled dsA dsB h p :=",
                     "  DatumJoint.exists_blocked_of_not_ok joint_wf (by decide)"]
    return "\n".join(head + body + ["", "end Generated", "end TolStack", ""])
