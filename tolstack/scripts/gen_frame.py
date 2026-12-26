#!/usr/bin/env python3
"""Regenerate the Stage 1K modules: TolStack/FrameCerts.lean (the trees),
TolStack/FrameCheck1.lean to FrameCheck4.lean (one hole's kernel check each,
built one at a time), and TolStack/FrameExamples.lean (the claims).

    python3 scripts/gen_frame.py            # write every module
    python3 scripts/gen_frame.py --check    # exit 1 if any is stale
"""
from __future__ import annotations

import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "python"))

from tolstack import frame  # noqa: E402

EXAMPLES = [
    ("bracket", "bracket_frame.json",
     "A bracket datumed `A|B|C` (`B` a 10.000 to 10.018 mm hole, `C` a 6.000 to 6.012 mm "
     "slot 80 mm from `B`), on a fixed 9.990 mm round pin and a 5.990 mm diamond pin. "
     "Fields: `S`, the pin spacing `L`, the largest clearances `k_B` and `k_C`, and the "
     "branch `T₁` (rotation within ±0.5°). Units of 10 nm. Illustrative numbers."),
]


def build() -> dict[str, str]:
    exs = []
    for ident, f, doc in EXAMPLES:
        br = frame.parse_frame(json.loads((ROOT / "examples" / f).read_text()))
        br.certify()
        exs.append((ident, br, doc))
    return frame.example_modules(exs)


def main() -> int:
    mods = build()
    targets = {ROOT / "TolStack" / f"{name}.lean": text for name, text in mods.items()}
    if "--check" in sys.argv:
        stale = [p.name for p, t in targets.items() if not p.exists() or p.read_text() != t]
        extra = sorted(p.name for p in (ROOT / "TolStack").glob("FrameCheck*.lean") if p not in targets)
        if stale or extra:
            print("stale: " + ", ".join(stale + extra) + " (run python3 scripts/gen_frame.py)")
            return 1
        print("    datum-frame modules current")
        return 0
    for p in (ROOT / "TolStack").glob("FrameCheck*.lean"):
        if p not in targets:
            p.unlink()
    for p, t in targets.items():
        p.write_text(t)
        print(f"wrote {p.relative_to(ROOT)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
