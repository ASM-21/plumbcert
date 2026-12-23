"""Stage 1G: the exact design check for a floating pattern of any size.

Mirrors `TolStack/Pattern.lean`. Two parts mate through n pins in n holes, each
pattern located only to itself, and the pin part may slide. The design passes
for every conforming pair of parts iff every pin clears its hole at MMC size and
every two fits' virtual-condition margins sum to at least zero
(`Pattern.passes_iff_ok`).

`placement` is the constructive half of the proof: the least-margin fit's
clearance disk meets the disk of radius max(0, -m) about the best-fit point,
and that common point serves every other fit. `blocking_build` is the other
half: the Stage 1D blocking pair for the failing two fits, every other feature
at true position at MMC.
"""

from __future__ import annotations

import json
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Any

from .joints import Point, fits_at, meet2
from .model import mm
from .position import Feature, Fit, Part, _parse_feature


@dataclass(frozen=True)
class PatternMate:
    fits: tuple[Fit, ...]
    name: str = "pattern"

    @property
    def wf(self) -> bool:
        return all(f.wf for f in self.fits)

    def sizes_ok(self) -> bool:
        return all(f.pin.hi <= f.hole.lo for f in self.fits)

    def failing_pair(self) -> tuple[int, int] | None:
        """First pair of positions (i < j) whose margins sum below zero."""
        ms = [f.margin for f in self.fits]
        for i in range(len(ms)):
            for j in range(i + 1, len(ms)):
                if ms[i] + ms[j] < 0:
                    return i, j
        return None

    def ok(self) -> bool:
        """`Pattern.ok`: exact."""
        return self.sizes_ok() and self.failing_pair() is None

    def ok_per_fit(self) -> bool:
        """`Pattern.okPerFit`: sufficient only."""
        return all(f.ok() for f in self.fits)

    @property
    def slack(self) -> int:
        """Least pairwise margin sum (the single margin when n = 1)."""
        ms = sorted(f.margin for f in self.fits)
        if not ms:
            return 0
        return ms[0] + ms[1] if len(ms) > 1 else ms[0]


def _mmc_build(f: Fit) -> tuple[Part, Part]:
    return Part(f.hole.lo, 0, 0), Part(f.pin.hi, 0, 0)


def blocking_build(m: PatternMate) -> list[tuple[Part, Part]] | None:
    """The build `Pattern.exists_blocked_of_not_ok` constructs, or None if the
    design passes."""
    if m.ok():
        return None
    out = [_mmc_build(f) for f in m.fits]
    if not m.sizes_ok():
        return out
    i, j = m.failing_pair()
    a, b = m.fits[i], m.fits[j]
    out[i] = (Part(a.hole.lo, -a.hole.tol, 0), Part(a.pin.hi, a.pin.tol, 0))
    out[j] = (Part(b.hole.lo, b.hole.tol, 0), Part(b.pin.hi, -b.pin.tol, 0))
    return out


def placement(m: PatternMate, build: list[tuple[Part, Part]]) -> Point | None:
    """A slide of the pin part that puts every pin in its hole, built the way
    `Pattern.common_point` builds it, for a build at true position (no group
    shift). None when the construction does not apply."""
    if not build:
        return Fraction(0), Fraction(0)
    k = min(range(len(build)), key=lambda i: m.fits[i].margin)
    rho = max(0, -m.fits[k].margin)
    h, p = build[k]
    w = (h.dx - p.dx, h.dy - p.dy)
    t = meet2(w, h.size - p.size, (0, 0), rho)
    if t is None:
        return None
    return t


def assembled_at(build: list[tuple[Part, Part]], t: Point) -> bool:
    return all(fits_at(h, p, t) for h, p in build)


def is_pattern(data: dict[str, Any]) -> bool:
    return data.get("type") == "pattern_mate"


def parse_pattern(data: dict[str, Any]) -> PatternMate:
    if data.get("units", "um") != "um":
        raise ValueError("only micrometre ('um') units are supported")
    fits = []
    for i, d in enumerate(data["fits"]):
        fits.append(Fit(hole=_parse_feature(d["hole"], "hole", f"fits[{i}].hole"),
                        pin=_parse_feature(d["pin"], "pin", f"fits[{i}].pin"),
                        name=d.get("name", f"fit {i + 1}")))
    return PatternMate(tuple(fits), data.get("name", "pattern"))


def load_pattern(path: str | Path) -> PatternMate:
    return parse_pattern(json.loads(Path(path).read_text()))


def report(m: PatternMate) -> str:
    lines = [f"Floating pattern: {m.name} ({len(m.fits)} fits, all values in mm)"]
    for f in m.fits:
        lines.append(f"  {f.name:<15}: hole VC {mm(f.hole.vc)}, pin VC {mm(f.pin.vc)}, margin {mm(f.margin)}")
    lines.append(f"  per-fit rule   : {'PASS' if m.ok_per_fit() else 'FAIL'}  (sufficient, not exact)")
    lines.append(f"  least pair sum : {mm(m.slack)}")
    lines.append(f"  exact check    : {'PASS' if m.ok() else 'FAIL'}")
    if not m.ok():
        if not m.sizes_ok():
            bad = next(f for f in m.fits if f.pin.hi > f.hole.lo)
            lines.append(f"  blocked by     : {bad.name}, pin larger than hole at MMC")
        else:
            i, j = m.failing_pair()
            lines.append(f"  blocked by     : {m.fits[i].name} and {m.fits[j].name}, "
                         f"margins sum to {mm(m.fits[i].margin + m.fits[j].margin)}")
    return "\n".join(lines)


# --- Lean codegen -------------------------------------------------------------


def _lean_str(s: str) -> str:
    return s.replace("\\", "\\\\").replace('"', '\\"')


def _feat(f: Feature) -> str:
    mod = ".mmc" if f.mod == "MMC" else ".rfs"
    return (f'{{ label := "{_lean_str(f.label)}", kind := .{f.kind}, lo := {f.lo}, hi := {f.hi}, '
            f"tol := {f.tol}, mod := {mod} }}")


def pattern_to_lean(m: PatternMate) -> str:
    fits = ",\n   ".join(
        f'{{ name := "{_lean_str(f.name)}", hole := {_feat(f.hole)},\n     pin := {_feat(f.pin)} }}'
        for f in m.fits)
    lines = ["/-", "Generated by tolstack.pattern.pattern_to_lean. Do not edit by hand.", "-/",
             "import TolStack", "", "namespace TolStack", "namespace GeneratedPattern", "",
             "open Position Float Pattern", "",
             f"def pattern : List Fit :=\n  [{fits}]", "",
             "theorem pattern_wf : ∀ f ∈ pattern, f.Wf := by decide", ""]
    if m.ok():
        lines += ["/-- Every conforming pair of parts assembles at some slide. -/",
                  "theorem pattern_passes : Passes pattern := (passes_iff_ok pattern_wf).mpr (by decide)", ""]
    else:
        lines += ["/-- Some conforming pair of parts does not assemble at any slide. -/",
                  "theorem pattern_fails : ¬ Passes pattern := fun h =>",
                  "  absurd ((passes_iff_ok pattern_wf).mp h) (by decide)", ""]
    lines += ["end GeneratedPattern", "end TolStack", ""]
    return "\n".join(lines)
