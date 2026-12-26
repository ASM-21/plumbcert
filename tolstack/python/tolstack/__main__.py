"""CLI: report on a stack, or generate its Lean proof obligation.

    python -m tolstack examples/axial_gap.json
    python -m tolstack examples/axial_gap.json --lean out/Generated.lean
    python -m tolstack examples/dowel_fit.json        # position fit (2D, MMC/RFS)
    python -m tolstack examples/m10_float.json        # floating fastener, exact
    python -m tolstack examples/cover_composite.json  # composite callouts, floating parts
    python -m tolstack examples/flange_datum.json     # datum feature shift at MMB
    python -m tolstack examples/vblock_loop.json      # 2D vector loop with an angle
    python -m tolstack examples/cover_three_dowels.json  # floating pattern, any size, exact
    python -m tolstack examples/fourbar_implicit.json    # loop with no closed-form closure
    python -m tolstack examples/fourbar_coupled.json     # loop with two coupled unknowns
    python -m tolstack examples/seat_coupledn.json       # loop with any number of coupled unknowns
    python -m tolstack examples/bracket_frame.json       # part on fixed pins, datum frame A|B|C

Exit code is 1 when the worst-case check fails, so this drops straight into CI
on a drawing change. A JSON file with "type": "position_fit" is checked as a
pin-in-hole position fit instead of a 1D stack; "float_fit", "composite_mate"
and "datum_joint" are the Stage 1D joint checks; "vector_loop" is the Stage 1F
nonlinear loop check, certified by interval splitting; "pattern_mate" is the
Stage 1G exact check for a floating pattern of any size; "implicit_loop" is the
Stage 1H check for a loop closed by a residual with no closed-form solution;
"coupled_loop" is the Stage 1I check for a loop with two coupled unknowns;
"coupled_loop_n" is the Stage 1J check for a loop with any number of them;
"datum_frame" is the Stage 1K check for a part located A|B|C on a fixed round
pin and diamond pin, where the frame itself moves with the datum sizes.
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

from .io import load_stack, stack_to_lean
from .model import mm, report
from . import coupled, coupledn, frame, implicit, joints, loop, pattern, position


def main(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser(prog="tolstack", description=__doc__)
    p.add_argument("stack", help="JSON stack definition")
    p.add_argument("--lean", metavar="PATH", help="write a Lean module for this stack")
    p.add_argument("--quiet", action="store_true", help="verdict only")
    p.add_argument("--tighten", action="store_true",
                   help="coupled_loop_n: search for the tightest band and print it as a band_hint")
    args = p.parse_args(argv)

    data = json.loads(Path(args.stack).read_text())
    if position.is_position_fit(data):
        return _main_fit(position.parse_fit(data), args)
    if joints.is_joint(data):
        return _main_joint(joints.parse_joint(data), args)
    if loop.is_loop(data):
        return _main_loop(loop.parse_loop(data), args)
    if pattern.is_pattern(data):
        return _main_pattern(pattern.parse_pattern(data), args)
    if implicit.is_implicit(data):
        return _main_implicit(implicit.parse_implicit(data), args)
    if coupled.is_coupled(data):
        return _main_coupled(coupled.parse_coupled(data), args)
    if coupledn.is_coupled_n(data):
        return _main_coupled_n(coupledn.parse_coupled_n(data), args)
    if frame.is_frame(data):
        return _main_frame(frame.parse_frame(data), args)

    s, lo, hi = load_stack(args.stack)
    ok = s.fits_within(lo, hi)

    if args.lean:
        out = Path(args.lean)
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(stack_to_lean(s, lo, hi))
        print(f"wrote {out}")

    if args.quiet:
        print("PASS" if ok else "FAIL")
        return 0 if ok else 1

    print(report(s, lo, hi))
    if not ok:
        low_side = s.wc_lo < lo
        build = s.arg_lo if low_side else s.arg_hi
        gap = s.eval(build)
        print()
        print(f"  offending build : {', '.join(mm(x) for x in build)}")
        print(f"  resulting gap   : {mm(gap)}  ({'below' if low_side else 'above'} window)")
        print(f"  slack (lo, hi)  : {mm(s.slack_lo(lo))}, {mm(s.slack_hi(hi))}")
        budget = s.budget_remaining(lo, hi)
        if budget < 0:
            print(f"  infeasible      : component bands exceed the window by {mm(-budget)}")
        else:
            print(f"  budget left     : {mm(budget)} (window is wide enough; shift the nominal)")
    return 0 if ok else 1


def _main_fit(fit: position.Fit, args: argparse.Namespace) -> int:
    ok = fit.ok()
    if args.lean:
        out = Path(args.lean)
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(position.fit_to_lean(fit))
        print(f"wrote {out}")
    if args.quiet:
        print("PASS" if ok else "FAIL")
        return 0 if ok else 1
    print(position.report(fit))
    if not ok:
        h, q = fit.interfering_pair()
        print()
        print(f"  interfering pair: hole {mm(h.size)} offset {mm(h.dx)}, pin {mm(q.size)} offset {mm(q.dx)}")
        print(f"  short by        : {mm(-fit.margin)} of combined position tolerance")
    return 0 if ok else 1


def _main_joint(j, args: argparse.Namespace) -> int:
    ok = j.ok()
    if args.lean:
        out = Path(args.lean)
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(joints.joint_to_lean(j))
        print(f"wrote {out}")
    if args.quiet:
        print("PASS" if ok else "FAIL")
        return 0 if ok else 1
    print(joints.report_joint(j))
    return 0 if ok else 1


def _main_pattern(m: "pattern.PatternMate", args: argparse.Namespace) -> int:
    ok = m.ok()
    if args.lean:
        out = Path(args.lean)
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(pattern.pattern_to_lean(m))
        print(f"wrote {out}")
    if args.quiet:
        print("PASS" if ok else "FAIL")
        return 0 if ok else 1
    print(pattern.report(m))
    return 0 if ok else 1


def _main_loop(L: "loop.Loop", args: argparse.Namespace) -> int:
    L.certify()
    ok = L.ok()
    if args.lean:
        out = Path(args.lean)
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(loop.loop_to_lean(L))
        print(f"wrote {out}")
    if args.quiet:
        print("PASS" if ok else "FAIL")
        return 0 if ok else 1
    print(loop.report(L))
    return 0 if ok else 1


def _main_implicit(L: "implicit.ImplicitLoop", args: argparse.Namespace) -> int:
    L.certify()
    ok = L.ok()
    if args.lean:
        out = Path(args.lean)
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(implicit.implicit_to_lean(L))
        print(f"wrote {out}")
    if args.quiet:
        print("PASS" if ok else "FAIL")
        return 0 if ok else 1
    print(implicit.report(L))
    return 0 if ok else 1


def _main_coupled(L: "coupled.CoupledLoop", args: argparse.Namespace) -> int:
    L.certify()
    c = L.certs
    ok = c["exclusion"] is not None and c["unique"] is not None
    if args.lean:
        out = Path(args.lean)
        out.parent.mkdir(parents=True, exist_ok=True)
        certs, ex = coupled.example_modules([("loop", L, L.name)], "GeneratedCoupledCerts", "GeneratedCoupled")
        out.write_text(certs.rstrip() + "\n\n" + ex.split("import TolStack.GeneratedCoupledCerts", 1)[1].lstrip())
        print(f"wrote {out}")
    if args.quiet:
        print("PASS" if ok else "FAIL")
        return 0 if ok else 1
    print(coupled.report(L))
    return 0 if ok else 1


def _main_coupled_n(L: "coupledn.CoupledLoopN", args: argparse.Namespace) -> int:
    c = L.certify(tighten=args.tighten)
    if args.tighten and c["exclusion"] is not None:
        print('"band_hint": ' + json.dumps([list(b) for b in c["band"]]))
    ok = (c["exclusion"] is not None and c["unique"] is not None
          and coupledn.left_inv_ok(L.C, len(L.F), c["D"], c["s"]))
    if args.lean:
        out = Path(args.lean)
        out.parent.mkdir(parents=True, exist_ok=True)
        certs, ex = coupledn.example_modules([("loop", L, L.name)], "GeneratedCoupledNCerts", "GeneratedCoupledN")
        out.write_text(certs.rstrip() + "\n\n" + ex.split("import TolStack.GeneratedCoupledNCerts", 1)[1].lstrip())
        print(f"wrote {out}")
    if args.quiet:
        print("PASS" if ok else "FAIL")
        return 0 if ok else 1
    print(coupledn.report(L))
    return 0 if ok else 1


def _main_frame(br: "frame.Bracket", args: argparse.Namespace) -> int:
    br.certify()
    ok = frame.ok(br)
    if args.lean:
        out = Path(args.lean)
        out.parent.mkdir(parents=True, exist_ok=True)
        mods = frame.example_modules([("part", br, br.name)], "GeneratedFrameCerts", "GeneratedFrame",
                                     check_prefix=None, source=str(args.stack))
        # one file: the Frame import first, then the trees, then the claims (all
        # kernel pieces in one process, so allow about 13 GB, or use gen_frame.py's split)
        certs = mods["GeneratedFrameCerts"].replace("import TolStack.Region\n", "", 1)
        body = mods["GeneratedFrame"].split("import TolStack.Frame\n", 1)[1]
        out.write_text("import TolStack.Frame\n\n" + certs.rstrip() + "\n\n" + body.lstrip())
        print(f"wrote {out}")
    if args.quiet:
        print("PASS" if ok else "FAIL")
        return 0 if ok else 1
    print(frame.report(br))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
