#!/usr/bin/env python3
"""Regenerate TolStack/ImplicitCerts.lean and TolStack/ImplicitExamples.lean.

    python3 scripts/gen_implicit.py            # write both modules
    python3 scripts/gen_implicit.py --check    # exit 1 if either is stale
"""
from __future__ import annotations

import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "python"))

from tolstack import implicit  # noqa: E402

EXAMPLES = [
    ("fourbar", "fourbar_implicit.json",
     "Crank-rocker four-bar, crank at 90°: the Freudenstein closure in half-angle "
     "tangents `t = S tan(θ/2)`, `S = 10⁶`, cleared by `(S² + t₂²)(S² + t₄²)`. "
     "Variables a, b, c, d (µm), t₂, then the unknown t₄. Illustrative numbers."),
    ("toggle", "toggle_implicit.json",
     "The same four-bar with the crank where the rocker reaches its lowest "
     "position, so the rocker does not move to first order with the crank."),
    ("cam", "cam_implicit.json",
     "Roller follower on an eccentric disc cam: `(s - e cos θ)² + (y - e sin θ)² = (R + r)²`, "
     "θ through `t = S tan(θ/2)`, cleared by `(S² + t²)²`. Variables R, r, e, s (µm), t, then "
     "the unknown height y (µm). Illustrative numbers."),
]


def build() -> tuple[str, str]:
    exs = []
    for ident, f, doc in EXAMPLES:
        L = implicit.parse_implicit(json.loads((ROOT / "examples" / f).read_text()))
        L.certify()
        exs.append((ident, L, doc))
    return implicit.example_modules(exs)


def main() -> int:
    certs, ex = build()
    targets = {ROOT / "TolStack" / "ImplicitCerts.lean": certs, ROOT / "TolStack" / "ImplicitExamples.lean": ex}
    if "--check" in sys.argv:
        stale = [p.name for p, t in targets.items() if not p.exists() or p.read_text() != t]
        if stale:
            print("stale: " + ", ".join(stale) + " (run python3 scripts/gen_implicit.py)")
            return 1
        print("    implicit-loop modules current")
        return 0
    for p, t in targets.items():
        p.write_text(t)
        print(f"wrote {p.relative_to(ROOT)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
