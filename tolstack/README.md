# TolStack

A machine-checked 1D worst-case tolerance stack-up verifier: Lean 4 for the
proofs, Python for the working tool, one JSON file as the source of truth for
both.

This is Stage 1(A) of the Lean-for-mechanical-engineering research brief. It is
the greenfield-but-elementary project, chosen to validate the whole workflow end
to end before anything harder gets attempted.

## Try it

```bash
cd python && python3 -m tolstack ../examples/axial_gap.json
```
```
worst-case     : [0.320, 0.590]  (spread 0.270)
design window  : [0.250, 0.600]
worst-case test: PASS
RSS test       : pass   (statistical estimate only, not a bound)
```
Exit code is 1 when the stack fails, so a drawing change that breaks an assembly fails CI. Add `--lean out/MyStack.lean` to get a kernel-checked certificate for your own stack.

## What is actually proved

Every claim below is a Lean theorem with no `sorry` and no axioms beyond the
three standard ones (`propext`, `Classical.choice`, `Quot.sound`). The build
fails if that ever stops being true: `TolStack/Audit.lean` pins each result's
axiom footprint with `#guard_msgs`.

| Claim | Theorem |
| --- | --- |
| Every assembly built from in-tolerance parts lands inside the computed interval | `Stack.eval_mem_worstCase` |
| Both endpoints of that interval are actually reachable, so it is exact rather than conservative | `Stack.wcLo_attained`, `Stack.wcHi_attained` |
| The checker never passes a stack that can go out of spec | `Stack.fitsWithin_sound` |
| The checker never rejects a stack that cannot, and hands back the offending build when it does reject | `Stack.fitsWithin_complete` |
| A passing clearance check means the gap never closes to interference | `Stack.noInterference_sound` |
| The worst-case spread is exactly the sum of the component bands, for any mix of directions | `Stack.wcHi_sub_wcLo` |
| RSS is never more conservative than worst-case | `Stack.rssSq_le_wcWidth_sq` |
| **RSS is not a bound.** Concrete counterexample: a stack that passes RSS and still has a legal build outside the window | `Stack.rss_check_unsound` |
| Tightening any tolerance can never turn a passing stack into a failing one | `Stack.refines_fitsWithin` |
| A stack can only pass if the summed component bands fit the window, independent of where nominal sits | `Stack.fitsWithin_budget` |
| A chain of bilateral tolerances contains its own nominal | `Stack.nominal_mem_worstCase` |
| The worked example's limits are 0.320 to 0.590 mm and it passes a 0.250 to 0.600 mm window | `Examples.axialGap_bounds`, `Examples.axialGap_in_window` |

Those were 55 theorems and 43 definitions at Stage 1(A); the whole project,
including Stage 1C below, is now 97 theorems. No dependencies. Not even mathlib.

## Stage 1C: position tolerances (2D, MMC and RFS)

The first step past 1D. A position tolerance bounds where a hole's or pin's
axis may sit, which is a 2D question, and an MMC modifier lets that zone grow as
the feature departs from its maximum-material size. `TolStack/Position.lean`
covers pin-in-hole fits, the case behind most bolted and doweled joints.

```bash
cd python && python3 -m tolstack ../examples/dowel_fit.json
```
```
Position fit report: dowel fit (all values in mm)
  plate B clearance hole: [8.100, 8.150]  position dia 0.050 at MMC  VC 8.050
  plate A dowel: [7.985, 8.000]  position dia 0.050 at MMC  VC 8.050
  VC margin      : 0.000
  assembly test  : PASS
```
Same exit-code convention, and the same `--lean` flag emits a kernel-checked
certificate for your own fit.

| Claim | Theorem |
| --- | --- |
| If the pin's virtual condition fits inside the hole's, every conforming pin goes into every conforming hole, under any mix of MMC and RFS | `Fit.assembles_of_ok` |
| If it does not, there is a conforming pair that interferes, and the checker names it (both at MMC, displaced in opposite directions) | `Fit.exists_interference_of_not_ok` |
| So the virtual-condition check decides assembly exactly, not conservatively | `Fit.ok_iff` |
| The modifier never changes the design verdict | `Fit.ok_withMod` |
| The MMC bonus only ever accepts more parts than RFS | `Feature.mmc_accepts_of_rfs_accepts` |
| RFS rejects parts that provably assemble: a hole at 8.140 mm with its axis 0.085 mm off fails RFS, passes MMC, and fits every conforming dowel | `PositionExamples.rfs_rejects_assembling_part` |
| A pattern of fits on one datum frame assembles exactly when each fit does | `Pattern.assembles_of_ok`, `Pattern.exists_interference_of_not_ok` |
| Floating fastener: if each hole's virtual condition clears the fastener, the fastener at true position passes through every hole | `floating_all_assemble` |
| A square coordinate zone sits inside the round zone √2 times its width, and its corners fall outside the round zone of the same width | `coordinate_box_in_zone`, `coordinate_corner_outside_zone` |
| The worked dowel fit is designed to exactly zero margin: one more micrometre on either tolerance breaks it | `PositionExamples.dowelFit_is_tight` |

**How it stays in integers.** Axis offsets are recorded as diametral offsets,
twice the radial displacement, which is the number a CMM reports as position.
Every zone diameter is then an integer and every test compares squares. The one
step that needs more than linear arithmetic is the triangle inequality, proved
in squared form from the 2D Lagrange identity (`nsq_sub_le`). Still no
dependencies.

**Prior art.** The fixed- and floating-fastener formulas are standard textbook
results (Fischer covers both), and so is the rule that the MMC bonus costs
nothing at assembly. As with RSS, the contribution is the machine-checked
statement and the exact counterexamples, not the engineering insight. No fresh
literature search was run for this stage.

**What it does not model.** One cross-section perpendicular to the axes, with
perfect circles. The result applies at every cross-section of a real joint only
if each section of each part conforms on its own, so orientation through the
depth, projected tolerance zones, form error and datum feature shift are not
modeled. The floating-fastener result is the per-hole rule, which is sufficient
but not necessary: two holes can trade margin against each other, and proving
that exactly needs rational coordinates. No LMC, no composite or pattern-locating
frames, no datum reference frame beyond "both features share one".

## Prior art: first formalization, long-known result

No formalization of worst-case tolerance stack-up, GD&T or ASME Y14.5 in a proof
assistant was found, so the Lean development here appears to be first of its
kind.

The engineering content is not new. That RSS is not a conservative bound is
**known in the tolerance literature** and has been for decades: it is stated in
Fischer's *Mechanical Tolerance Stackup and Analysis*, Drake's *Dimensioning and
Tolerancing Handbook*, and Creveling's *Tolerance Design*, and it is the routine
reason worst-case and statistical methods are quoted side by side. The
contribution here is a machine-checked counterexample, not the insight. See
[../docs/RELATED-WORK.md](../docs/RELATED-WORK.md).

## What is not proved

The honest boundary, since this is the part that decides whether the exercise
was worth anything:

- **Definition fidelity.** Lean guarantees the theorems follow from the
  definitions in `TolStack/Basic.lean`. It does not guarantee those definitions
  model your drawing. A stack chain that omits a contributor is still provably
  correct about the chain it was given.
- **The stack itself is 1D.** Stage 1C adds position tolerances with MMC and
  RFS for pin-in-hole fits, but there are still no 2D vector loops, no angular
  contributions, no LMC, and no datum reference frames beyond a shared one.
  ASME Y14.5 proper is a much larger effort and is deliberately out of scope.
- **The RSS test is spread-only.** It compares RSS spread to window width and
  ignores where nominal sits, matching common practice. Its unsoundness is
  proved, not hand-waved, so nothing here should be read as endorsing it.
- **No process-capability modeling.** No Cp/Cpk, no drift, no correlated
  variation between features.

## Design decisions worth knowing

**Integers, not reals.** Every length is an `Int` in micrometres. This is the
choice that makes the whole thing tractable without mathlib: all the arithmetic
is linear over `Int`, so `omega` discharges it, and the theorems are about the
exact arithmetic the checker performs rather than about an idealized real-number
model the implementation only approximates. There is no floating point anywhere
in the decision path.

**Zero dependencies.** The brief suggested leaning on LeanCert for interval
bounds. Exact integer arithmetic removes the need, and the result builds in
about ten seconds against plain Lean 4.22.0 with nothing pinned but the
toolchain. Given that mathlib version churn breaking downstream libraries was
called out as a maintenance risk, and that several libraries named in the brief
could not be verified as accessible, no-dependencies looked like the better
trade for a project this size.

**RSS handled by squaring.** Comparing `Σ wᵢ²` against `W²` is exactly
equivalent to comparing `sqrt(Σ wᵢ²)` against `W` for non-negative `W`, and it
stays in `Int`. No irrational arithmetic, no rounding, no `native_decide`.

## Layout

```
TolStack/Basic.lean      model, worst-case interval, sound + complete checker
TolStack/Analysis.lean   spread, RSS, RSS-is-not-a-bound counterexample
TolStack/Design.lean     slack, tolerance budget, refinement monotonicity
TolStack/Examples.lean   worked axial stack, report renderer
TolStack/Position.lean   2D position tolerances, MMC/RFS, fixed and floating fasteners
TolStack/PositionExamples.lean  worked dowel fit, RFS counterexample, bolt pattern
TolStack/Audit.lean      axiom footprint gate (CI)
python/tolstack/         same model as a working tool, plus JSON -> Lean codegen
python/tests/            parity tests against the proved numbers, property tests
examples/axial_gap.json  the worked example
examples/dowel_fit.json  the worked position fit
scripts/verify.sh        everything above, in one command
```

## Use

```bash
lake build                                        # proofs + axiom audit
cd python && python3 -m tolstack ../examples/axial_gap.json
./scripts/verify.sh                               # full gate
```

Exit code is 1 when the worst-case check fails, so a drawing change that breaks
an assembly fails CI.

To get a kernel-checked certificate for your own stack:

```bash
python3 -m tolstack my_stack.json --lean TolStack/Generated/MyStack.lean
lake env lean TolStack/Generated/MyStack.lean
```

The generated module states your stack's limits and verdict and closes them by
`decide`, so the numbers the Python tool prints and the numbers the Lean kernel
signs off on are generated from the same JSON and cannot drift.

## Worked example

Bearing and spacer retained by a snap ring in a counterbored housing. The
closing dimension is the axial gap left for the ring.

```
gap = bore depth - bearing width - spacer length - ring thickness
```

Nominal 0.400 mm, worst-case 0.320 to 0.590 mm, spread 0.270 mm, passes a 0.250
to 0.600 mm window. Tighten the window to 0.350 to 0.550 and the tool reports
the exact offending build (bore at low limit, everything inside at high limit)
and notes the stack is infeasible by 0.070 mm no matter where the nominal is
placed. That last verdict is `fitsWithin_budget`, and it is the difference
between "move the nominal" and "you need tighter parts".

## Next

The brief's Stage 1(B) is the dimensional-consistency checker, which reuses this
same shape: a decidable predicate, a soundness theorem, a Python companion.
Stage 2 (Lyapunov envelope) is the first one that needs mathlib and an external
library, and should not start until that library is confirmed to exist and
build.
