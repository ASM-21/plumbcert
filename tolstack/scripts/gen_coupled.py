#!/usr/bin/env python3
"""Regenerate TolStack/CoupledCerts.lean and TolStack/CoupledExamples.lean.

    python3 scripts/gen_coupled.py            # write both modules
    python3 scripts/gen_coupled.py --check    # exit 1 if either is stale
"""
from __future__ import annotations

import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "python"))

from tolstack import coupled  # noqa: E402

EXAMPLES = [
    ("fourbar2", "fourbar_coupled.json",
     "Crank-rocker four-bar, crank at 90°, with the coupler angle θ₃ and the rocker "
     "angle θ₄ both unknown: the two components of the loop, in half-angle tangents "
     "`t = S tan(θ/2)`, `S = 10⁶`. Variables a, b, c, d (µm), t₂, then t₃ and t₄. "
     "Illustrative numbers."),
]


def build() -> tuple[str, str]:
    exs = []
    for ident, f, doc in EXAMPLES:
        L = coupled.parse_coupled(json.loads((ROOT / "examples" / f).read_text()))
        L.certify()
        exs.append((ident, L, doc))
    return coupled.example_modules(exs)


def main() -> int:
    certs, ex = build()
    targets = {ROOT / "TolStack" / "CoupledCerts.lean": certs, ROOT / "TolStack" / "CoupledExamples.lean": ex}
    if "--check" in sys.argv:
        stale = [p.name for p, t in targets.items() if not p.exists() or p.read_text() != t]
        if stale:
            print("stale: " + ", ".join(stale) + " (run python3 scripts/gen_coupled.py)")
            return 1
        print("    coupled-loop modules current")
        return 0
    for p, t in targets.items():
        p.write_text(t)
        print(f"wrote {p.relative_to(ROOT)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
