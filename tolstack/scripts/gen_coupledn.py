#!/usr/bin/env python3
"""Regenerate TolStack/CoupledNCerts.lean and TolStack/CoupledNExamples.lean.

    python3 scripts/gen_coupledn.py            # write both modules
    python3 scripts/gen_coupledn.py --check    # exit 1 if either is stale
"""
from __future__ import annotations

import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "python"))

from tolstack import coupledn  # noqa: E402

EXAMPLES = [
    ("seat3", "seat_coupledn.json",
     "A 25 mm ball seated on three 10 mm balls that sit in bored pockets of a flat "
     "plate, on a 15 mm pitch circle. Unknowns: the seated ball's centre `(x, y, z)`, "
     "`z` above the plate. Each contact closes `|c - pᵢ|² = (R + rᵢ)²` with lower "
     "ball centre `pᵢ = (Xᵢ, Yᵢ, rᵢ)`. Variables X₁, Y₁, X₂, Y₂, X₃, Y₃, r₁, r₂, r₃, "
     "R (µm), then x, y, z. Illustrative numbers."),
    ("plate3", "plate_coupledn.json",
     "A rectangular plate pushed into a 3-2-1 nest: its bottom edge rests on pins A "
     "and B, its left edge on pin C. Unknowns: the plate corner `(x, y)` and its "
     "rotation θ, as `t = S tan(θ/2)`, `S = 10⁶`. A pin of radius `r` at `P` touches "
     "the bottom edge when `-s (Pₓ - x) + c (P_y - y) + r (S² + t²) = 0`, with "
     "`c = S² - t²`, `s = 2 S t`; pin C touches the left edge when "
     "`c (Cₓ - x) + s (C_y - y) + r_C (S² + t²) = 0`. Variables Aₓ, A_y, r_A, Bₓ, B_y, "
     "r_B, Cₓ, C_y, r_C (µm), then x, y, t. Illustrative numbers."),
]


def build() -> tuple[str, str]:
    exs = []
    for ident, f, doc in EXAMPLES:
        L = coupledn.parse_coupled_n(json.loads((ROOT / "examples" / f).read_text()))
        L.certify()
        exs.append((ident, L, doc))
    return coupledn.example_modules(exs)


def main() -> int:
    certs, ex = build()
    targets = {ROOT / "TolStack" / "CoupledNCerts.lean": certs, ROOT / "TolStack" / "CoupledNExamples.lean": ex}
    if "--check" in sys.argv:
        stale = [p.name for p, t in targets.items() if not p.exists() or p.read_text() != t]
        if stale:
            print("stale: " + ", ".join(stale) + " (run python3 scripts/gen_coupledn.py)")
            return 1
        print("    n-unknown loop modules current")
        return 0
    for p, t in targets.items():
        p.write_text(t)
        print(f"wrote {p.relative_to(ROOT)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
