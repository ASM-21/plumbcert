"""Position tolerances with MMC/RFS bonus, mirroring TolStack/Position.lean.

All lengths are integers in micrometres. Axis offsets are *diametral*: twice the
radial displacement from true position, the number a CMM reports as "position".
That keeps every zone diameter an integer and every decision an exact integer
comparison of squares. There is no floating point in any pass/fail decision.
"""

from __future__ import annotations

import json
from dataclasses import dataclass, replace
from pathlib import Path
from typing import Any, Literal

from .model import mm

Kind = Literal["hole", "pin"]
Modifier = Literal["MMC", "RFS"]


def nsq(x: int, y: int) -> int:
    """Squared length of an integer 2D vector. Mirrors `Position.nsq`."""
    return x * x + y * y


@dataclass(frozen=True)
class Part:
    """One manufactured feature: actual size and diametral axis offset."""

    size: int
    dx: int = 0
    dy: int = 0


@dataclass(frozen=True)
class Feature:
    """A feature of size with a size band and a position tolerance."""

    kind: Kind
    lo: int
    hi: int
    tol: int
    mod: Modifier = "MMC"
    label: str = ""

    @property
    def wf(self) -> bool:
        return self.lo <= self.hi and 0 <= self.tol

    @property
    def mmc_size(self) -> int:
        return self.lo if self.kind == "hole" else self.hi

    def bonus(self, s: int) -> int:
        if self.mod == "RFS":
            return 0
        return s - self.lo if self.kind == "hole" else self.hi - s

    def zone(self, s: int) -> int:
        """Zone diameter that applies at actual size `s`."""
        return self.tol + self.bonus(s)

    @property
    def vc(self) -> int:
        """Virtual condition. Independent of the modifier."""
        return self.lo - self.tol if self.kind == "hole" else self.hi + self.tol

    def accepts(self, p: Part) -> bool:
        z = self.zone(p.size)
        return self.lo <= p.size <= self.hi and nsq(p.dx, p.dy) <= z * z

    def with_mod(self, mod: Modifier) -> "Feature":
        return replace(self, mod=mod)


def assembles(hole: Part, pin: Part) -> bool:
    """Pin circle lies inside hole circle. Mirrors `Position.Assembles`."""
    c = hole.size - pin.size
    return pin.size <= hole.size and nsq(hole.dx - pin.dx, hole.dy - pin.dy) <= c * c


@dataclass(frozen=True)
class Fit:
    hole: Feature
    pin: Feature
    name: str = ""

    @property
    def wf(self) -> bool:
        return self.hole.wf and self.pin.wf and self.hole.kind == "hole" and self.pin.kind == "pin"

    @property
    def margin(self) -> int:
        return self.hole.vc - self.pin.vc

    def ok(self) -> bool:
        """Design check. Sound and complete (`Fit.ok_iff` in Lean)."""
        return self.pin.vc <= self.hole.vc

    def interfering_pair(self) -> tuple[Part, Part]:
        """The witness `exists_interference_of_not_ok` uses: both features at
        MMC, displaced the full stated tolerance in opposite directions."""
        return Part(self.hole.lo, -self.hole.tol, 0), Part(self.pin.hi, self.pin.tol, 0)


def _feature_report(f: Feature) -> str:
    return (
        f"  {f.label}: [{mm(f.lo)}, {mm(f.hi)}]  position dia {mm(f.tol)} at {f.mod}"
        f"  VC {mm(f.vc)}"
    )


def report(fit: Fit) -> str:
    """Byte-for-byte the same report `PositionExamples.Fit.report` produces."""
    verdict = "PASS" if fit.ok() else "FAIL"
    return (
        f"Position fit report: {fit.name} (all values in mm)\n"
        + _feature_report(fit.hole)
        + "\n"
        + _feature_report(fit.pin)
        + "\n"
        + f"  VC margin      : {mm(fit.margin)}\n"
        + f"  assembly test  : {verdict}"
    )


# --- JSON -------------------------------------------------------------------


def _parse_feature(d: dict[str, Any], kind: Kind, where: str) -> Feature:
    mod = d.get("modifier", "MMC").upper()
    if mod not in ("MMC", "RFS"):
        raise ValueError(f"{where}: modifier must be 'MMC' or 'RFS', got {mod!r}")
    f = Feature(
        kind=kind,
        lo=int(d["lo"]),
        hi=int(d["hi"]),
        tol=int(d["tol"]),
        mod=mod,  # type: ignore[arg-type]
        label=d.get("label", where),
    )
    if f.lo > f.hi:
        raise ValueError(f"{where} ({f.label}): inverted size band")
    if f.tol < 0:
        raise ValueError(f"{where} ({f.label}): negative position tolerance")
    return f


def parse_fit(data: dict[str, Any]) -> Fit:
    if data.get("units", "um") != "um":
        raise ValueError("only micrometre ('um') units are supported")
    return Fit(
        hole=_parse_feature(data["hole"], "hole", "hole"),
        pin=_parse_feature(data["pin"], "pin", "pin"),
        name=data.get("name", "fit"),
    )


def load_fit(path: str | Path) -> Fit:
    return parse_fit(json.loads(Path(path).read_text()))


def is_position_fit(data: dict[str, Any]) -> bool:
    return data.get("type") == "position_fit"


# --- Lean codegen -----------------------------------------------------------


def _ident(name: str) -> str:
    out = "".join(c if c.isalnum() else " " for c in name).split()
    if not out:
        return "fit"
    head, *rest = out
    ident = head.lower() + "".join(w.capitalize() for w in rest)
    return ident if ident[0].isalpha() else "fit" + ident


def _lean_str(s: str) -> str:
    return s.replace("\\", "\\\\").replace('"', '\\"')


def _feature_lean(name: str, f: Feature) -> str:
    return (
        f"def {name} : Feature :=\n"
        f'  {{ label := "{_lean_str(f.label)}", kind := .{f.kind}, lo := {f.lo}, hi := {f.hi}, '
        f"tol := {f.tol}, mod := .{f.mod.lower()} }}\n"
    )


def fit_to_lean(fit: Fit, module: str | None = None) -> str:
    """Emit a Lean module asserting this fit's virtual conditions and verdict.

    Every numeric claim is closed by `decide`; the verdict is then a general
    theorem from TolStack/Position.lean applied to it, so `lake build` on the
    result is a kernel check of the same numbers this module reports.
    """
    ident = _ident(fit.name)
    module = module or f"TolStack.Generated.{ident[0].upper()}{ident[1:]}"
    lines = [
        "/-",
        f"# {module}",
        "",
        "Generated by tolstack.position.fit_to_lean. Do not edit by hand:",
        "regenerate from the JSON fit definition instead.",
        "-/",
        "import TolStack",
        "",
        "namespace TolStack",
        "namespace Generated",
        "",
        "open Position",
        "",
        _feature_lean(f"{ident}Hole", fit.hole),
        _feature_lean(f"{ident}Pin", fit.pin),
        f'def {ident} : Fit := {{ name := "{_lean_str(fit.name)}", hole := {ident}Hole, '
        f"pin := {ident}Pin }}\n",
        f"theorem {ident}_wf : {ident}.Wf := by decide\n",
        f"theorem {ident}_vc : {ident}Hole.vc = {fit.hole.vc} ∧ {ident}Pin.vc = {fit.pin.vc} "
        f"∧ {ident}.margin = {fit.margin} := by decide\n",
    ]
    if fit.ok():
        lines.append(
            "/-- Every conforming pin enters every conforming hole. -/\n"
            f"theorem {ident}_assembles {{h p : Part}} (hh : {ident}Hole.Accepts h)\n"
            f"    (hp : {ident}Pin.Accepts p) : Assembles h p :=\n"
            f"  Fit.assembles_of_ok {ident}_wf (by decide) hh hp\n"
        )
    else:
        lines.append(
            "/-- Some conforming pin and hole interfere. -/\n"
            f"theorem {ident}_interferes :\n"
            f"    ∃ h p, {ident}Hole.Accepts h ∧ {ident}Pin.Accepts p ∧ ¬ Assembles h p :=\n"
            f"  Fit.exists_interference_of_not_ok {ident}_wf (by decide)\n"
        )
    lines += ["end Generated", "end TolStack", ""]
    return "\n".join(lines)
