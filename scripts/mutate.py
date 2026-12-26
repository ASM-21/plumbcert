#!/usr/bin/env python3
"""Mutation testing for certificates.

The claim this repo makes is that the numbers in its generated modules are
actually checked. A `sorry` audit cannot establish that: a proof can be complete
and still assert something weaker than intended, because a mutated constant may
yield a different statement that happens to remain true.

So mutate and see what survives. Each run perturbs one integer literal in a
generated module and re-runs that project's full gate. A mutant that survives
names a constant the gate does not pin. Those are either a real gap or a
documented slack constant, and this script's job is to make the distinction
explicit rather than assumed.

Literals inside comments and string labels are skipped: they are prose, guarded
by the regeneration diff in each project's verify.sh, not by a theorem.

    python3 scripts/mutate.py            # sample, fast, what CI runs
    python3 scripts/mutate.py --full     # every code literal, slow

Exit code is 1 if any unexpected mutant survives.
"""
from __future__ import annotations
import argparse, os, random, re, subprocess, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TARGETS = [
    ("tolstack", "TolStack/Examples.lean"),
    ("tolstack", "TolStack/PositionExamples.lean"),
    ("tolstack", "TolStack/DatumExamples.lean"),
    ("tolstack", "TolStack/RigidExamples.lean"),
    ("tolstack", "TolStack/LoopExamples.lean"),
    ("tolstack", "TolStack/LoopFindings.lean"),
    ("tolstack", "TolStack/PatternExamples.lean"),
    ("tolstack", "TolStack/ImplicitExamples.lean"),
    ("tolstack", "TolStack/CoupledExamples.lean"),
    ("tolstack", "TolStack/CoupledNExamples.lean"),
    ("tolstack", "TolStack/FrameExamples.lean"),
    ("dimcert", "DimCert/Formulas.lean"),
    ("lyapcert", "LyapCert/Examples.lean"),
    ("carbonsched", "CarbonSched/Examples.lean"),
    ("gridcert", "GridCert/Examples.lean"),
]

# Constants known not to be pinned by any theorem, with the reason. A slack
# constant is one with genuine margin: perturbing it leaves a true statement
# because the claim was never tight there. Anything not on this list that
# survives is a finding. Keys are `project:line` for each project's first
# target (kept for compatibility) and `project:file:line` for any other target.
EXPECTED_SURVIVORS: dict[str, str] = {
    # Design-window bounds in tolstack/TolStack/Examples.lean. These are the
    # customer's requirement, not a derived quantity: the stack reaches
    # [320, 590] and the window is [250, 600], so both ends have real margin and
    # widening either leaves a true (weaker) statement. The reachable interval
    # itself IS pinned exactly, by `axialGap_interval_is_exact`, so the
    # engineering content is checked even though the requirement has slack.
    # tolstack/TolStack/Examples.lean:68, `axialGap_tight_window_fails`. An
    # existential is inherently a weak statement: the stack reaches [320, 590],
    # so SOME in-tolerance build falls outside any window narrower than that, in
    # either direction. These two constants therefore have real slack and no
    # mutation can kill them.
    #
    # The engineering content is pinned elsewhere and IS mutation-tested:
    # `axialGap_interval_is_exact` fixes the reachable interval at exactly
    # [320, 590] by showing that narrowing either end by one micrometre fails.
    # That is the claim a reader should rely on.
    "tolstack:68": "existential over a window strictly inside [320, 590]; "
                   "tightness is carried by axialGap_interval_is_exact",
    # tolstack/TolStack/RigidExamples.lean, `turned_fits`: the translation after
    # the turn. The holes have 0.010 of clearance, so a small extra slide still
    # fits and the zero translation has real slack. The exact landing is pinned
    # by `turned_exact`, which has no translation in it.
    "tolstack:TolStack/RigidExamples.lean:58": "slide inside the clearance after the turn; "
                   "the exact landing is pinned by turned_exact",
    # tolstack/TolStack/LoopExamples.lean, `tilt_window_fails`: the window's
    # upper bound. The post fails its window at the low end, so raising the
    # upper bound leaves a true (still failing) statement. The band itself,
    # both ends, is pinned by `tilt_band` with `tilt_lo_attained` and
    # `tilt_hi_attained`.
    "tolstack:TolStack/LoopExamples.lean:152": "the window fails at its low end, so its upper "
                   "bound has slack; the band is pinned by tilt_band and its witnesses",
    # tolstack/TolStack/ImplicitExamples.lean, `cam_window`: the requirement's
    # upper limit, 42.420 mm against a certified top of 42.373 mm. Raising it
    # leaves a true, weaker statement. The band is pinned by `cam_facts` and
    # both ends by `cam_lo_attained` and `cam_hi_attained`.
    "tolstack:TolStack/ImplicitExamples.lean:556": "the cam window's upper limit has real margin "
                   "over the band; the band is pinned by cam_facts and its witnesses",
    # tolstack/TolStack/FrameExamples.lean, the Stage 1K witnesses
    # (`bracket_holeN_attained`, `bracket_stud637000_blocked`). Each is an
    # existential with a concrete pose, and a literal that appears more than
    # once can be changed at one place while the statement stays true: the
    # rotation `t` inside the scale `Dq = S^2 q^2 + t^2` (t^2 is about 1e-8 of
    # S^2 q^2 here, so even a tripled t moves the scale by about 1e-7, inside
    # the 0.1 um rounding of the attained level), the
    # hole's own `b` and `y` inside `offY` (a bigger move still beats the
    # level), and the hole offset inside `StudEnters` (pinned where it occurs
    # in `HoleOk`). Every other occurrence is pinned, and every literal of the
    # universal claims (moves, lands, studs) is killed; the stud diameter is
    # pinned to the unit (635590 checks, 635591 fails).
    "tolstack:TolStack/FrameExamples.lean:41": "hole 1 witness: t in the Dq scale; one occurrence of a repeated witness literal",
    "tolstack:TolStack/FrameExamples.lean:42": "hole 1 witness: t in the Dq scale; one occurrence of a repeated witness literal",
    "tolstack:TolStack/FrameExamples.lean:69": "hole 2 witness: t in the Dq scale; one occurrence of a repeated witness literal",
    "tolstack:TolStack/FrameExamples.lean:70": "hole 2 witness: t in the Dq scale; one occurrence of a repeated witness literal",
    "tolstack:TolStack/FrameExamples.lean:71": "hole 2 witness: t in the Dq scale; one occurrence of a repeated witness literal",
    "tolstack:TolStack/FrameExamples.lean:97": "hole 3 witness: t in the Dq scale; one occurrence of a repeated witness literal",
    "tolstack:TolStack/FrameExamples.lean:99": "hole 3 witness: b and y inside offY; one occurrence of a repeated witness literal",
    "tolstack:TolStack/FrameExamples.lean:125": "hole 4 witness: t in the Dq scale; one occurrence of a repeated witness literal",
    "tolstack:TolStack/FrameExamples.lean:127": "hole 4 witness: b inside offY; one occurrence of a repeated witness literal",
    "tolstack:TolStack/FrameExamples.lean:183": "6.370 blocked witness: t in the Dq scale; one occurrence of a repeated witness literal",
    "tolstack:TolStack/FrameExamples.lean:184": "6.370 blocked witness: hole offset inside StudEnters; one occurrence of a repeated witness literal",
}


def masked_spans(src: str) -> list[tuple[int, int]]:
    out = [(m.start(), m.end()) for m in re.finditer(r"/-.*?-/", src, re.S)]
    out += [(m.start(), m.end()) for m in re.finditer(r"--[^\n]*", src)]
    out += [(m.start(), m.end()) for m in re.finditer(r'"[^"\n]*"', src)]
    # Piece theorems of a split certificate (`private theorem name_N : ...`,
    # checkPosC in Stage 1H, checkX in Stage 1I). Each restates one sub-box
    # only so the kernel can check the tree in pieces. The claim is the
    # composite theorem built from them with the split lemma, whose statement
    # fixes the real box and is checked by the kernel. A piece whose sub-box is
    # perturbed still closes, because both sides of the unification reduce to
    # `true`, so its split points are search hints like the trees in the
    # *Certs modules, not pinned claims.
    out += [(m.start(), m.end()) for m in re.finditer(
        r"private theorem \w+_\d+ :.*?:= by decide \+kernel", src, re.S)]
    return out


def code_literals(src: str):
    spans = masked_spans(src)
    for m in re.finditer(r"(?<![A-Za-z0-9_.])-?\d+(?![0-9.])", src):
        if not any(a <= m.start() < b for a, b in spans):
            yield m.start(), m.end(), m.group(0)


def gate(project: str, env) -> bool:
    r = subprocess.run(["./scripts/verify.sh"], cwd=ROOT / project,
                       capture_output=True, text=True, env=env)
    return r.returncode == 0


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--full", action="store_true", help="test every literal")
    ap.add_argument("--sample", type=int, default=10, help="literals per project")
    ap.add_argument("--project", help="restrict to one project")
    ap.add_argument("--target", help="restrict to one module, e.g. TolStack/ImplicitExamples.lean")
    args = ap.parse_args()

    env = dict(os.environ)
    # A generated module also fails its project's "regenerated and unchanged"
    # check, and gridcert's and carbonsched's gates regenerate the module over
    # the mutant before building it. Either way every mutant would die there,
    # whatever the theorems say. Tell the gates to skip that step, so a kill
    # means a theorem caught it.
    env["PLUMBCERT_MUTATING"] = "1"
    targets = [t for t in TARGETS if (not args.project or t[0] == args.project)
               and (not args.target or t[1] == args.target)]

    total = survived = 0
    findings: list[str] = []

    for project, rel in targets:
        path = ROOT / project / rel
        original = path.read_text()
        spots = list(code_literals(original))
        chosen = spots if args.full or len(spots) <= args.sample else \
            random.Random(0).sample(spots, args.sample)

        alive = []
        try:
            for start, end, token in chosen:
                # Several directions. A constant is pinned if ANY wrong value is
                # caught; it is genuinely free only if every wrong value passes.
                # One-directional mutation is not enough: raising a constant
                # inside a `= false` assertion often keeps it false, which would
                # report a checked constant as unpinned.
                v = int(token)
                candidates = [v * 3 + 7919, v - 7919, v + 1, v - 1, -v - 1]
                killed = False
                for cand in candidates:
                    if cand == v:
                        continue
                    path.write_text(original[:start] + str(cand) + original[end:])
                    if not gate(project, env):
                        killed = True
                        break
                if not killed:
                    line = original[:start].count("\n") + 1
                    alive.append((line, token))
        finally:
            path.write_text(original)

        total += len(chosen)
        first = next(r for p, r in TARGETS if p == project) == rel
        def key(l: int) -> str:
            return f"{project}:{l}" if first else f"{project}:{rel}:{l}"
        unexpected = [(l, t) for l, t in alive if key(l) not in EXPECTED_SURVIVORS]
        survived += len(unexpected)
        status = "all killed" if not alive else f"{len(alive)} survived"
        print(f"{project:12s} {len(chosen):3d}/{len(spots):3d} literals  {status}")
        for line, token in unexpected:
            msg = f"{project} {rel}:{line} literal {token} is not pinned by any theorem"
            findings.append(msg)
            print(f"      NOT PINNED  line {line}: {token}")

    print(f"\n{total} mutants, {survived} unexpectedly survived")
    if findings:
        print("\nEach finding is a constant the gate does not check. Either pin it "
              "with a theorem, or add it to EXPECTED_SURVIVORS with the reason it "
              "has slack.")
        return 1
    print("every tested constant is load-bearing")
    return 0


if __name__ == "__main__":
    sys.exit(main())
