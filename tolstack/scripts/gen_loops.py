#!/usr/bin/env python3
"""Regenerate TolStack/LoopCerts.lean and TolStack/LoopExamples.lean.

    python3 scripts/gen_loops.py            # write both modules
    python3 scripts/gen_loops.py --check    # exit 1 if either is stale
"""
from __future__ import annotations

import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "python"))

from tolstack import loop  # noqa: E402

EXAMPLES = [
    ("clutch", "clutch_loop.json",
     "One-way roller clutch: `cos φ = (2a + c) / (e - c)` for hub flat `a`, roller "
     "diameter `c` and ring bore `e`, in µm. Illustrative numbers."),
    ("vblock", "vblock_loop.json",
     "Cylinder of diameter `d` in a V of half-angle α: the top sits at "
     "`d (S + T)² / (4 S T)` above the vertex, `T = S tan(α/2)`, `S = 10⁶`."),
    ("tilt", "tilt_post.json",
     "Post of length `L` tilted by θ: the top sits at `L (S² - T²) / (S² + T²)`, "
     "`T = S tan(θ/2)`, `S = 10⁶`."),
]


def build() -> tuple[str, str]:
    exs = []
    for ident, f, doc in EXAMPLES:
        L = loop.parse_loop(json.loads((ROOT / "examples" / f).read_text()))
        L.certify()
        exs.append((ident, L, doc))
    return loop.example_modules(exs)


def main() -> int:
    certs, ex = build()
    targets = {ROOT / "TolStack" / "LoopCerts.lean": certs, ROOT / "TolStack" / "LoopExamples.lean": ex}
    if "--check" in sys.argv:
        stale = [p.name for p, t in targets.items() if not p.exists() or p.read_text() != t]
        if stale:
            print("stale: " + ", ".join(stale) + " (run python3 scripts/gen_loops.py)")
            return 1
        print("    loop modules current")
        return 0
    for p, t in targets.items():
        p.write_text(t)
        print(f"wrote {p.relative_to(ROOT)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
