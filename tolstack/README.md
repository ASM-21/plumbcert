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
including Stages 1C to 1K below, is now 484 theorems. No dependencies. Not even
mathlib.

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
depth, projected tolerance zones and form error are not modeled. The
floating-fastener result in this stage is the per-hole rule, which is sufficient
but not necessary: two holes can trade margin against each other. Stage 1D below
proves the exact condition, along with datum feature shift and composite frames.
No LMC.

## Stage 1D: floating parts, datum feature shift, composite frames

Stage 1C fixed every part to one shared datum frame. Real joints float: a bolt
finds its own way through two clearance holes, a plate shifts on its bolts until
it seats, a part located by an oversized bore rattles on its pilot before the
pattern engages. Each of those freedoms changes which designs assemble, and the
textbook rules for them are conservative. This stage proves the exact
conditions. [TUTORIAL.md](TUTORIAL.md) walks through all three worked examples
from the command line and in Lean.

```bash
cd python && python3 -m tolstack ../examples/m10_float.json
```
```
Floating fastener report: M10 through two plates (all values in mm)
  fastener max size : 10.000
  plate A M10 clearance hole: [11.000, 11.200]  pos dia 1.400  VC 9.600
  plate B M10 clearance hole: [11.000, 11.200]  pos dia 0.600  VC 10.400
  combined slack    : 0.000
  per-hole rule     : FAIL
  exact check       : PASS
```
The per-hole rule rejects this design because plate A's hole has a virtual
condition below the bolt. The bolt is not at true position, though: it floats,
and plate B's hole has exactly the 0.400 of spare room plate A's needs.

| Claim | Theorem |
| --- | --- |
| Two closed disks share a point exactly when their centres are no farther apart than the sum of the radii, with the shared point given explicitly and rationally | `Float.meet2_iff` |
| One floating fastener passes every conforming pair of holes exactly when it clears each hole's smallest size and the two holes' spare virtual condition sums to at least zero | `FloatFit.passes_iff_ok` |
| The per-hole rule implies the exact one, and the worked M10 joint shows the converse fails | `FloatFit.ok_of_okPerHole`, `DatumExamples.m10_verdicts` |
| Two plates joined by two floating bolts can be shifted into line for every conforming set of holes exactly when the two bolts' slacks sum to at least zero (each bolt still clearing each hole's smallest size): one bolt's spare room covers the other's shortfall | `FloatPattern2.aligns_iff_ok` |
| Two parts that both float, a two-hole part on a two-pin part, assemble for every conforming pair exactly when each pin is no larger than its hole and the two virtual-condition margins sum to at least zero | `Mate2.assembles_of_ok`, `Mate2.exists_blocked_of_not_ok` |
| A pattern of any size assembles when every fit's margin is at least zero, with the placement given explicitly | `Float.pattern_assembles_of_group` |
| For a composite frame on floating parts, only the lower segment decides assembly: the upper segment cannot change the verdict, whatever it is | `CompositeMate.ok_upper_independent`, `CompositeMate.assembles_iff_ok` |
| Two features under a composite frame pass the lower segment exactly when their axes are close enough to share one shift of the pattern | `Composite.accepts2_iff` |
| Datum feature shift on a single feature is exactly an extra MMC-style bonus equal to the datum's departure from its MMB size | `Datum.dfs_single_iff` |
| The shift is shared by the pattern: two holes can each pass alone and still be rejected together | `DatumExamples.flange_shift_is_shared` |
| A part located by a datum bore on a datum boss, plus one located fit, assembles for every conforming pair exactly when the sizes clear and the fit's margin plus the datum clearance at MMB is at least zero | `DatumJoint.assembles_iff_ok` |
| A datum-located pattern of any size assembles when the datums clear at MMB and every fit does, with the placement given explicitly | `Datum.datum_pattern_assembles` |
| Every worked example sits at exactly zero margin: one more micrometre on any tolerance breaks it | `DatumExamples.*_is_tight` |

**Exact versus sufficient.** The two-feature results are exact: the checker
accepts a design if and only if every conforming set of parts goes together, and
when it rejects, it names the conforming parts that do not. The any-size pattern
results are sufficient only. With three or more features this stage checks
every fit on its own, which can reject a design that always goes together. Stage
1G below gives the exact condition for slides.

**How it stays in integers.** A floating part ends up at a rational position,
the point where two zones meet, and that point is generally not a whole number
of micrometres. Instead of introducing rationals, each placement is written as
an integer numerator over a positive integer denominator, and the whole scene is
scaled by that denominator before testing (`Float.assembles_place_iff`). The
witnesses are explicit, so every existence claim comes with the placement the
kernel checked.

**What it does not model.** Placements are translation only in this stage: a
floating part may slide but not rotate. Stage 1E below removes that limit for
the two-feature results and shows where it still matters. Datum references are one feature of size
each (a bore on a boss), with the datum simulator at a fixed MMB size; no
datum reference frame built from a plane and two features, and no secondary or
tertiary datum shift. Every Stage 1C scope limit still applies: one
cross-section, perfect circles, no LMC.

## Stage 1E: floating parts that turn

A real floating part can rotate as well as slide. Stage 1E proves that for every
two-feature result above, rotation changes no verdict, and gives a kernel-checked
three-feature part that only goes together after a turn.

| Claim | Theorem |
|---|---|
| A two-hole part on a two-pin part: exact under any slide and any turn | `Rigid.Mate2.rigid_iff` |
| Two floating bolts between floating plates: exact with plate B free to turn | `Rigid.FloatPattern2.rigid_iff` |
| A datum-located joint: exact with part B free to turn on its datum | `Rigid.DatumJoint.rigid_iff` |
| Composite frames on floating parts: exact under rotation, upper segment still irrelevant | `Rigid.CompositeMate.rigid_iff` |
| A rational rotation keeps every distance | `Rigid.Rot.nsq_apply` |
| Any translation fit is a rotation fit | `Rigid.rotAssembled_of_trans` |
| A three-pin part fits after a 1.15° turn and by no slide at all | `RotationExample.rotation_rescues` |

**Why two features cannot be rescued.** A rigid placement keeps the distance
between the part's own two features. The blocking parts the checker names have
their holes spread and their pins pulled together along the line through both
features, so the two spacings differ by more than the two clearances allow, and
no placement of any kind closes that (`Rigid.gap`). This needs the features to
be farther apart than the pins are allowed to wander, which any real pattern is:
the theorems take it as a hypothesis, `L` at least the pins' summed position
tolerance, and the tool prints the figure next to a failing verdict.

**How rotation is represented.** For two features a rigid placement is given by
where the two features land, at any rational points that keep their spacing, so
every angle is covered, rational or not. For larger patterns a rotation is a
Pythagorean triple `(a, b, c)`, cosine `a/c` and sine `b/c`; those angles are
dense, and the example only needs one.

**Where rotation does matter.** Three Ø6.010 holes at true position on a right
angle with 10.001 mm legs; three Ø6.000 pins, pin 1 at true position, pins 2 and
3 each 0.200 off sideways in the same rotational sense, inside a Ø0.401 position
tolerance. Pin 1 holds any slide to within 0.005, and pin 2 is then 0.200 out.
Turned by the angle with cosine 19998/20002, every pin lands exactly on its
hole. So for three or more features the Stage 1D any-size checks remain
sufficient conditions, and the translation-only model is conservative.

```bash
cd python && python3 -m tolstack ../examples/cover_composite.json
```
```
  exact check                 : PASS
  with rotation               : PASS
```

A failing two-feature joint prints the spacing its verdict needs, for example
`with rotation : FAIL (features at least 0.211 apart)`.

## Stage 1F: 2D vector loops with angles

A loop that closes through an angle is nonlinear, so the 1D sum stops being the
answer. Stage 1F certifies the output band of such a loop over its whole
tolerance box, angles included, and shows where the linearized estimate that
most tolerance tools report falls short.

```bash
cd python && python3 -m tolstack ../examples/tilt_post.json
```
```
  certified     : [99.9740 mm, 100.0100 mm]
  linearized    : [99.9900 mm, 100.0100 mm]  (estimate, not a bound)
  window        : [99.9800 mm, 100.0100 mm]
  verdict       : FAIL
  low build     : [99990, -8725] -> 99.9748 mm
```

| Claim | Theorem |
|---|---|
| Interval evaluation encloses a polynomial at every rational point of a box | `Interval.ieval_sound` |
| A split tree that checks proves the polynomial non-negative (or positive) on the box; split points are free | `Interval.check_sound`, `Interval.checkPos_sound` |
| The cleared-denominator evaluation is ordinary evaluation at integer points, and does not depend on how a rational point is written | `Expr.evalS_one`, `Expr.evalS_scale` |
| A checked certificate proves a loop output's band at every rational point | `Loop.Ratio.within_of_check` |
| The same band, restated at integer points in plain arithmetic | `Loop.Ratio.Within.int` |
| One-way roller clutch: contact angle cosine certified in [0.991887, 0.993242], both ends attained to 1e-6, inside the 6.5° to 7.5° window | `LoopExamples.clutch_band`, `clutch_lo_attained`, `clutch_hi_attained`, `clutch_window` |
| Cylinder in a V-block with a ±0.25° half-angle: top height certified in [24.074, 24.211] mm, both ends attained to 1 µm | `LoopExamples.vblock_band`, `vblock_lo_attained`, `vblock_hi_attained`, `vblock_window` |
| Tilted post, ±1°: height certified in [99.974, 100.010] mm, and a 99.980 mm requirement is not met | `LoopExamples.tilt_band`, `tilt_window_fails` |
| **A linearized worst case is not a bound.** The post's loop is even in the tilt, so linearizing at square gives the angle no effect and reports 99.990 mm; an in-tolerance post sits 15 µm lower | `LoopFindings.tilt_even`, `LoopFindings.tilt_linearized_misses` |
| Away from a stationary point the miss is second order but still a miss: an in-range V-block build beats the linearized high | `LoopFindings.vblock_beats_linear` |

**How angles get in without trigonometry.** Each angle θ is written through
`t = tan(θ/2)`, so `cos θ = (1 − t²)/(1 + t²)` and `sin θ = 2t/(1 + t²)`. A
solved loop is then a ratio of polynomials in lengths and these tangents, and
a bound on it is a polynomial sign condition once the denominator is cleared.
Tangents are scaled by 10⁶ to integers. Turning a tolerance in degrees into a
tangent box needs `tan`, which Lean does not have here, so the Python bridge
does it, **rounded outward for the proved box and inward for the witnesses**,
and prints both boxes. That is the one step in this stage Lean does not check.
A spec angle (the clutch window) becomes a cosine bound the same way, rounded
inward.

**Rational points, no rational numbers.** The bound is proved at every rational
point of the box, not only integer micrometres, without a rational library: a
point `n/q` is carried as integer numerators and one denominator, and the
expression is evaluated homogenized, `q^deg · e(n/q)`. Real points follow by
continuity, which is a paper step.

**Sound, not complete.** Interval splitting can only fail to find a proof, never
prove something false, and the split points are untrusted search hints. Because
it is not complete, exactness is shown separately: each certified band comes with
in-tolerance builds that land within one resolution step (1 µm, or 1e-6 on a
cosine) of each end.

**Prior art.** The vector-loop method and its linearization (the direct
linearization method, DLM) are standard; that linearization error grows with
nonlinearity is known there too. Certified interval bounds in proof assistants
are also established. What is new is the combination: a machine-checked band for
a tolerance loop with angular inputs, and a machine-checked case of a linearized
worst case missing a real build. See [../docs/RELATED-WORK.md](../docs/RELATED-WORK.md).

**What it does not model.** One closed-form output per loop: the user (or the
JSON) supplies the solved closure as `num / den`, so loops that need an
iterative solve, or have several coupled outputs, are not covered. Inputs are
independent and anywhere in their bands; no statistics. The V-block and post
are idealized contacts. The clutch is the classic example's geometry with
illustrative numbers.

## Stage 1G: floating patterns of any size, exact

Two parts mate through any number of pins in holes, each pattern located only to
itself, and the pin part slides to wherever it fits. Stage 1D settled two
features exactly and left larger patterns with the per-fit rule, which is
sufficient but too strict. Stage 1G proves the exact rule for any size: **every
pin clears its hole at MMC, and every two fits' virtual-condition margins sum to
at least zero.** So at most one fit may run a negative margin, and every other
fit must cover it.

```bash
cd python && python3 -m tolstack ../examples/cover_three_dowels.json
```
```
  dowel 1        : hole VC 8.040, pin VC 8.070, margin -0.030
  dowel 2        : hole VC 8.070, pin VC 8.040, margin 0.030
  dowel 3        : hole VC 8.070, pin VC 8.040, margin 0.030
  per-fit rule   : FAIL  (sufficient, not exact)
  least pair sum : 0.000
  exact check    : PASS
```

| Claim | Theorem |
|---|---|
| A floating pattern of any size assembles for every conforming pair of parts iff every pin clears its hole and every two margins sum to at least zero | `Pattern.passes_iff_ok` |
| No false pass: an explicit rational slide puts every pin in its hole | `Pattern.assembled_of_ok` |
| No false fail: a build with every feature conforming at its own true position that no slide assembles | `Pattern.exists_blocked_of_not_ok` |
| Many clearance disks share a point when every two margins cover each other | `Pattern.common_point` |
| The per-fit rule is sufficient | `Pattern.ok_of_okPerFit` |
| A three-dowel cover the per-fit rule rejects always goes on, with no slack: one micrometre more on dowel 2 and a conforming cover and base do not go together | `PatternExamples.cover_passes`, `cover_perFit_rejects`, `coverLooser_fails`, `coverLooser_blocked` |

**Why pairs are enough.** Every pair is necessary, by the Stage 1D blocking parts
for that pair with every other feature at true position. For sufficiency, take
the fit with the least margin `m`. Every other fit's clearance disk contains the
whole disk of radius `max(0, −m)` about the best-fit slide, because its margin
covers `−m`, so it is enough to meet the least fit's disk and that one small
disk, which two disks always do when their centres are close enough. The slide is
explicit and rational, and no Helly-type argument is needed.

**What it does not model.** Placements are translations here. Two features are
exact under rotation too (Stage 1E), which suggests the pairwise rule stays
exact under rotation for any size: a turn cannot rescue a blocked pair whose
features are far enough apart, and any slide is also a rigid placement. That
argument is on paper only; the any-size statement with rotation is not
mechanized, and Stage 1E's three-pin example shows that a turn can rescue a
particular build. Every Stage 1C and 1D scope limit
still applies.

## Stage 1H: loops with no closed-form closure

Stage 1F needs the loop's output written as a ratio of polynomials. Most real
loops cannot be written that way. A four-bar linkage's rocker angle is a root of
a quadratic, and so is the height of a follower riding an eccentric cam: both
involve a square root. What they do have is a closure residual, a polynomial
`F(x, y)` in the toleranced inputs `x` and the unknown output `y` that is zero
exactly when the parts go together. Stage 1H certifies the band of `y` from `F`
alone, with no solved form.

```bash
cd python && python3 -m tolstack ../examples/toggle_implicit.json
```
```
  certified     : [74.0349 deg, 74.3197 deg], one closure per build
  linearized    : [74.0344 deg, 74.3121 deg]  (estimate, not a bound)
  attained      : low build closes below 74.0350 deg, high build above 74.3197 deg
  window        : [74 deg, 74.315 deg]
  verdict       : FAIL
```

| Claim | Theorem |
|---|---|
| The divided difference of a polynomial, built structurally like a derivative, satisfies `e[i := j] − e = (xⱼ − xᵢ) · dd e` exactly, at every rational point | `Expr.dd_identity` |
| **Centred interval bound.** The value at the box centre plus a divided-difference bound for each coordinate is a lower bound at every rational point of the box; its error is second order in the box width | `Interval.centred_sound`, `Interval.checkPosC_sound` |
| Every closure on the assembly's branch lies strictly inside the certified band | `Implicit.Loop.closure_mem_band` |
| A build has at most one closure on the branch, so the assembly has one configuration there | `Implicit.Loop.closure_unique` |
| For every build the residual changes sign across the band, so a closure exists there (by the intermediate value theorem, a paper step) | `Implicit.Loop.bracket` |
| An integer build with a positive (negative) residual at some value in the band closes below (above) that value, at any denominator | `Implicit.Loop.closure_lt`, `Implicit.Loop.closure_gt` |
| Four-bar, crank at 90°: rocker angle certified in [90.3928°, 90.7665°], each end attained to two units of `10⁶ tan(θ/2)` (about 0.0001°), inside a 90.2° to 91° window | `ImplicitExamples.fourbar_band`, `fourbar_unique`, `fourbar_lo_attained`, `fourbar_hi_attained`, `fourbar_window` |
| Eccentric cam with a roller follower: height certified in [42.281, 42.373] mm, ends attained to 1 µm | `ImplicitExamples.cam_band`, `cam_lo_attained`, `cam_hi_attained`, `cam_window` |
| **Linearized again misses.** With the crank where the rocker bottoms out, the crank's ±1° drops out of a linearized stack; it reports 74.3121° as the top, an in-tolerance build closes above 74.3197°, and a 74.315° limit the estimate passes is not met | `ImplicitExamples.toggle_linearized_misses_hi`, `toggle_window_fails` |

**The certificate is the one-dimensional interval Newton test.** On a branch
`[Ylo, Yhi]` of the unknown, which is an assumption about the assembly (the
four-bar's open configuration, the roller above the disc centre), three
positivity checks over split trees prove the band `[lo, hi]`: `F < 0` for `y`
in `[Ylo, lo]`, `F > 0` for `y` in `[hi, Yhi]`, and the divided difference of
`F` in `y` is positive for any two values in `[lo, hi]`. The sign change puts
every closure in the band; the slope makes it unique. Using a divided difference
rather than a derivative is what keeps it out of real analysis: the identity is
algebra, so no mean value theorem is needed. Newton's method is in the Python
search only, to solve the closure at sample builds and choose the band.

**Why a second interval bound was needed.** The four-bar's closure, expanded,
has large terms that cancel. Plain interval evaluation treats each appearance
of a variable as independent, so its error is first order in the box, and near
the band's edge, where the margin is one resolution step, no feasible number of
splits closes that gap. The centred bound evaluates exactly at the centre and
bounds the change one coordinate at a time with divided differences, which
makes the error a product of two widths. With it the four-bar certifies in 60
leaf boxes. Without it the search gave up. Big trees are checked by the kernel in pieces
of at most 12 leaves, each its own declaration, and joined with
`Interval.checkPosC_split`; that holds the kernel's peak memory near 6 GB where
checking the toggle's largest tree at once needed 9 GB. The pieces are private lemmas and are not
counted as theorems.

**What it does not model.** One unknown per loop. A loop with coupled
unknowns, a four-bar's coupler and rocker angles together for example, is
Stage 1I. The
branch is the user's statement and the examples' numbers are illustrative.
Angles enter through half-angle tangents as in Stage 1F, rounded by the Python
bridge, and the output angle is read back through `atan` in Python.

## Stage 1I: loops with two coupled unknowns

Stage 1H needs the loop reduced to one residual in one unknown. A four-bar's
coupler angle and rocker angle come out of the loop together: the loop's two
components are two residuals, `F₁ = F₂ = 0`, and each involves both angles.
Stage 1I certifies both outputs at once, and proves the linkage has one
configuration on its branch, without eliminating either unknown.

```bash
cd python && python3 -m tolstack ../examples/fourbar_coupled.json
```
```
  coupler angle : branch 10 to 40 deg
    certified   : [24.5704 deg, 24.6737 deg]
  rocker angle  : branch 75 to 105 deg
    certified   : [90.3927 deg, 90.7665 deg]
  uniqueness    : one closure per build on the branch
  attained      : 4 of 4 band ends shown by builds with a Miranda box
```

| Claim | Theorem |
|---|---|
| A split tree with any leaf test puts every point of the box in a passing leaf | `Interval.checkTree_sound` |
| An exclusion tree (each leaf inside the band, or with a residual or a combination of the two positive on it) proves every closure on the branch lies in the band | `Coupled.Loop2.checkX_sound`, `Coupled.Loop2.closure_mem_band` |
| Along the two-step path between two closures with the same inputs, each residual's change is `h₁ Gᵢ₁ + h₂ Gᵢ₂` with divided-difference slopes, at one point | `Coupled.Loop2.row` |
| **One configuration per build.** If the slope determinant keeps one sign on every leaf of a tree over pairs of points in the band, two closures coincide | `Coupled.Loop2.closure_unique`, `Coupled.Loop2.two_by_two` |
| Integer combinations of the residuals with `det C ≠ 0` vanish exactly where both residuals do | `Coupled.lincomb_zero`, `Coupled.combo_zero_inv` |
| Poincaré–Miranda face conditions on a box, checked at every rational point of each face | `Coupled.Loop2.miranda_of_check` |
| Four-bar, crank at 90°: coupler angle in [24.5704°, 24.6737°] and rocker angle in [90.3927°, 90.7665°] for every build, one configuration each | `CoupledExamples.fourbar2_band`, `fourbar2_unique` |
| Each of the four band ends is reached, to within 4 units of `10⁶ tan(θ/2)` (under 0.0005°), by an in-tolerance build whose Miranda box lies that close to it | `CoupledExamples.fourbar2_miranda_lo1`, `_hi1`, `_lo2`, `_hi2` |

**Band by exclusion.** A tree of splits covers the branch box. Every leaf
either sits inside the claimed band box or carries one expression, from a
fixed list of eight, that is positive on it: `±F₁`, `±F₂`, or `±G₁`, `±G₂`,
where `G = C F` for an integer matrix `C`. Every expression on the list is
zero at every closure, so no closure is in an excluded leaf. `C` is chosen by
the Python search as a scaled inverse of the slope matrix at the nominal
build, so near a closure `G₁` and `G₂` each track one unknown; that is what
lets the tree cut close to the band's edges. It is a search hint like any split
point: the kernel only checks the list.

**Uniqueness by a slope determinant.** For two closures `y` and `y'` with the
same inputs, change the first unknown, then the second. `dd_identity` twice
writes each residual's total change as `h₁ Gᵢ₁ + h₂ Gᵢ₂` with `h = y' − y`, and
all four slopes are evaluated at a single point that holds both closures. Both
changes are zero, so `h` solves a 2 by 2 system whose determinant, bounded by
interval products, keeps one sign: `h = 0`. This is the two-dimensional
interval Newton test for uniqueness, with slopes in place of derivatives, so it
too needs no mean value theorem. For the four-bar the determinant clears on
the whole band at once, in one leaf.

**Existence is the paper step.** In one dimension a sign change and the
intermediate value theorem give a closure. In two, the Poincaré–Miranda theorem
does the same from sign conditions on the faces of a box. Lean checks those
face conditions for each witness build at every rational point; the theorem
itself needs the reals. With uniqueness, the closure it gives is the
configuration. The test suite solves each witness build by geometry and checks
that its closure lies in its Miranda box.

**Cross-check.** The rocker band agrees with Stage 1H's single-residual
certificate for the same linkage to within one unit: two different checkers,
one answer.

**What it does not model.** Two unknowns, not more: the uniqueness step is
written for a 2 by 2 system. Stage 1J below removes that limit. The
branch is the user's statement, the numbers are illustrative, and angles go
through half-angle tangents as in Stage 1F. Checking the example takes the
kernel about three minutes.

## Stage 1J: loops with any number of coupled unknowns

Stage 1I's uniqueness test is a 2 by 2 interval determinant. It does not
grow: an n by n determinant of intervals has n! terms, and bounding each term
on its own throws away how they cancel. So a part's x, y and rotation, or a
ball's centre in space, had no certificate. Stage 1J certifies a loop with
any number of residuals in the same number of unknowns, with no determinant
anywhere in the proof.

```bash
cd python && python3 -m tolstack ../examples/seat_coupledn.json
cd python && python3 -m tolstack ../examples/plate_coupledn.json
```

Two worked examples, each with three unknowns and every residual involving
all three:

- **A ball seated on three balls**, the classic kinematic seat: a 25 mm ball
  rests on three 10 mm balls in bored pockets on a 15 mm pitch circle, pockets
  ±10 µm, ball radii ±2 µm. The seated ball's centre lies in x
  [-0.0200 mm, 0.0200 mm], y [-0.0220 mm, 0.0220 mm] and height
  [13.9830 mm, 14.0450 mm] for every build.
- **A plate in a 3-2-1 nest**: its bottom edge on two 6 mm pins 60 mm apart,
  its left edge on a third, pins ±10 µm, radii ±2 µm. The plate corner lies
  in x [-0.0240 mm, 0.0250 mm] and y [-0.0210 mm, 0.0210 mm], and its rotation
  in [-0.0230 deg, 0.0230 deg], for every build.

| Claim | Theorem |
|---|---|
| An exclusion tree (each leaf inside the band box, or with a residual, an integer combination of residuals, or a negative of one, positive on it) proves every closure on the branch lies in the band, for any number of unknowns | `CoupledN.LoopN.checkX_sound`, `CoupledN.LoopN.closure_mem_band` |
| Moving the unknowns from one closure to another one at a time, each combination's changes telescope to `Σⱼ Sᵢⱼ hⱼ = 0`, with every slope `Sᵢⱼ` read at one point that holds both closures | `CoupledN.LoopN.row_sum`, `CoupledN.LoopN.eval_pre` |
| **Diagonal dominance forces one closure.** If every row of the interval slope matrix is strictly diagonally dominant, the only solution of those equations is `h = 0` | `CoupledN.dom_zero` |
| **One configuration per build.** A tree over pairs of band points whose every leaf passes the dominance test proves two closures with the same inputs coincide | `CoupledN.LoopN.closure_unique` |
| An integer matrix `D` with `D C = s I`, `s ≠ 0`, checked entry by entry, shows the combinations `G = C F` vanish only where every residual does | `CoupledN.LoopN.combo_zero_inv` |
| Poincaré–Miranda face conditions on a box of any dimension, checked at every rational point of each of its `2n` faces | `CoupledN.LoopN.miranda_of_check` |
| Seated ball: the centre bands above, one seated position per build, combinations with a checked left inverse | `CoupledNExamples.seat3_band`, `seat3_unique`, `seat3_leftInv` |
| Plate in the nest: the pose bands above, one pose per build | `CoupledNExamples.plate3_band`, `plate3_unique`, `plate3_leftInv` |
| Each of the six band ends of each example is reached, to within 1 µm (1 unit of `10⁶ tan(θ/2)`, about 0.0001°, for the rotation), by an in-tolerance build whose Miranda box is that close to it | `CoupledNExamples.seat3_miranda_lo1` to `_hi3`, `plate3_miranda_lo1` to `_hi3` |

**Uniqueness without a determinant.** Take two closures with the same inputs
and walk from the first to the second one unknown at a time. Each step changes
a combination `Gᵢ` by `hⱼ Sᵢⱼ`, where `h` is the difference between the closures
and `Sᵢⱼ` is a divided difference (`dd_identity` from Stage 1H). The steps sum to
zero, so `h` solves `S h = 0`. Now take the unknown with the largest `|hᵢ|`. Row
`i` says `|Sᵢᵢ| |hᵢ| ≤ Σⱼ≠ᵢ |Sᵢⱼ| |hⱼ| ≤ (Σⱼ≠ᵢ |Sᵢⱼ|) |hᵢ|`. If the interval
bounds show `|Sᵢᵢ|` beats that sum, `hᵢ` is zero and so is every other move.
The raw slope matrix is nowhere near dominant (a test checks this); the
combinations make it so. `C` is a scaled inverse of the slope matrix at the
nominal build, so `G = C F` has a slope matrix close to a multiple of the
identity, and both examples pass the test on the whole band in one leaf. This
is the interval Newton (Krawczyk) uniqueness test with slopes in place of
derivatives. All of it is integer arithmetic over `Int`; there is still no
mean value theorem and no real number in the proof.

**The combinations lose nothing.** Excluding a leaf because some `Gᵢ` is
positive there is sound because every `Gᵢ` vanishes at a closure. Uniqueness
and existence go the other way: they are statements about zeros of `G`, and a
zero of `G` must be a zero of `F`. Lean checks an integer left inverse,
`D C = s I` with `s ≠ 0` (the adjugate of `C`, reduced by a common factor),
which makes that exact.

**Existence is the paper step,** as in Stage 1I. Lean checks the
Poincaré–Miranda face conditions for six witness builds per example, one per
band end, at every rational point of every face of a small box; the
Poincaré–Miranda theorem is still a paper step, since it needs the reals. The
tests solve each witness build by an independent closed form and check that
its closure lies in its box.

**Cross-checks.** Neither example is solved by the certificate's own
numerics in the tests. The seated ball is solved by the textbook trilateration
formula, the plate by a direct pose solve (the bottom edge's angle from the two
pins, then a 2 by 2 linear solve). At all 1,024 corner builds of the ball and
all 512 of the plate, and 300 to 400 random builds each, every closure lies in
the band, and each band end is the extreme corner's closure rounded outward to
the micrometre: the tightest integer band. The Stage 1I four-bar, rerun
through the general checker as a loop with two unknowns, gives Stage 1I's
bands to the unit: two uniqueness tests, one answer.

**Finding the band.** The band in each example file is a `band_hint`, found
once by `--tighten` (which pulls each end in until no exclusion tree exists)
and tried first. It is a search hint like a split point. If no certificate
exists under it, the tool falls back to the sampled band with a margin.

**What it does not model.** The branch box is the user's statement, the
numbers are illustrative, and the uniqueness test is sufficient, not
necessary: a loop whose slope matrix cannot be made dominant on the band, such
as one near a singular configuration, gets no certificate. Checking both
examples takes the kernel about three minutes, at a peak near 4.5 GB.

## Stage 1K: a datum reference frame on fixed pins

Every stage so far tolerances features from fixed datums. A real part is
datumed `A|B|C` and then mounted on a fixture, or a mating plate, with a
fixed round pin in hole `B` and a fixed diamond pin in slot `C`. The pins
cannot grow to fit each part. A hole `B` larger than its pin lets the part
slide; a slot `C` wider than its pin lets it turn. So the datum reference
frame itself moves in the fixture, by an amount that depends on the sizes of
`B` and `C`, and every pattern hole moves with it. The usual allowance, "add
hole `B`'s clearance" (datum feature shift), counts the slide and misses the
turn. Stage 1K proves where the holes land for every conforming part at every
pose the pins allow.

```bash
cd python && python3 -m tolstack ../examples/bracket_frame.json
```

**The worked bracket.** `A` its bottom face, `B` a 10.000 to 10.018 mm hole
on a 9.990 mm round pin, `C` a 6.000 to 6.012 mm slot 80 mm away on a
5.990 mm diamond pin, `B` and `C` regardless of material boundary. Four 6.600
to 6.700 mm clearance holes at (10, ±35) and (70, ±35) mm, position ⌀0.200 at
MMC to `A|B|C`, virtual condition 6.400 mm. The question: do studs fixed at
the four basic positions always enter, whatever pose the bracket rattles to?

| Hole | Frame shift (diametral), certified | Attained above | `B`-only allowance | Linear add |
|---|---|---|---|---|
| 1 and 3 at (10, ±35) | under 41.20 µm | 41.10 µm | 28.00 µm | 50.75 µm |
| 2 and 4 at (70, ±35) | under 44.10 µm | 44.00 µm | 28.00 µm | 76.91 µm |

- **A 6.355 mm stud always enters**, at all four holes, for every bracket
  with `B` and `C` in limits, at every pose, for every conforming hole of any
  size: 44.10 µm of frame shift plus the stud is 6.3991 mm, inside the 6.400 mm
  virtual condition by 0.9 µm. The MMC bonus cancels, as in Stage 1C.
- **A 6.370 mm stud can be blocked.** The `B`-only allowance passes it
  (0.028 + 6.370 = 6.398 mm, under 6.400), but Lean checks a conforming
  bracket at its largest `B` and slot, at a pose its pins allow (`B` shifted
  about (13.08, 4.99) µm and turned about 41 arcseconds), with hole 2 at MMC
  and its axis at the edge of its zone, where the stud does not go in.
- Each bound is within 0.1 µm of a pose Lean checks, so it is the true worst
  case to that resolution. The linear add (the clearance at `B` plus the
  rotation both clearances allow times the distance from `B`) is safe but
  33 µm too big at the far holes.

| Claim | Theorem |
|---|---|
| **A bound over a region.** A split tree whose leaves carry integer weights `μ ≥ 0`, `λᵢ ≤ 0`, each leaf passing when `μ T + Σ λᵢ gᵢ` is positive on it, proves `T > 0` at every rational point where every `gᵢ ≥ 0` | `Region.Region.checkL_sound`, `Region.Region.pos_of_check` |
| The rotation `cos θ = (S² − t²)/(S² + t²)`, `sin θ = 2St/(S² + t²)` is rigid, and placing a point then reading it back in the part's frame recovers it | `Frame.rot_norm`, `Frame.body_place` |
| **Every pose is in the region.** Hole `B` on its pin and slot `C` on its pin, at any sizes in limits, give a point where the three fit constraints hold at the largest sizes | `Frame.feasible_of_fits` |
| **Where a hole lands.** If the pose moves basic point `(a, b)` by less than `Z / 2`, a hole inside its own zone `z` lands within `(Z + z) / 2` of basic in the fixture | `Frame.lands` |
| **The stud enters.** If `Z` plus the stud is at most the hole's virtual condition, a stud fixed at basic enters every conforming hole at every pose | `Frame.stud_enters` |
| Bracket: the four frame-shift bounds, the four landing zones, and four poses within 0.1 µm of each bound | `FrameExamples.bracket_hole1_moves` to `_hole4_moves`, `_lands`, `_attained` |
| Bracket: the 6.355 mm stud enters at every hole; the 6.370 mm stud passes the `B`-only rule and is blocked | `FrameExamples.bracket_stud635500_hole1` to `_hole4`, `bracket_bOnly_accepts_637000`, `bracket_stud637000_blocked` |

**How the region is certified.** The pose is the frame origin `(x, y)` and
the rotation `t = S tan(θ/2)`, `S = 10⁸`, in 10 nm units. The poses form a
region of a box cut out by three polynomial inequalities (`B` on its pin, the
diamond pin within the slot on each side), not a box. A leaf is passed by the
target alone where it clears, by one constraint where the leaf lies outside
the region, or by a combination near the worst pose with weights read off the
Karush–Kuhn–Tucker conditions at the leaf's centre. The weights are search
hints: a poor one costs a certificate, never a false one. The four trees have
2,161 leaves; the kernel checks them in four modules, one hole each, built one
at a time, in about five minutes at a peak near 5.2 GB.

**What Lean proves, and what is a paper step.** Lean proves the bounds, the
landing zones and the stud verdicts from the fit conditions, at every
rational pose, with integer arithmetic only. These are paper steps, stated
here so they are not mistaken for theorems:

- **2D in the plane of `A`.** Primary `A` seats the part and removes the
  out-of-plane freedoms. Tilt, perpendicularity of `B` and `C` to `A`, and
  flatness of `A` are not modelled.
- **The frame is the axis of `B` and the centre line of `C`**, the reading of
  Y14.5 for `B` and `C` at RMB. The diamond pin is modelled as touching only
  across the slot, with the slot long enough that it never bottoms out.
- **The fixture is perfect.** Pins and studs are round and at basic; only
  the part's features vary.
- **The branch.** The part is the right way round, rotation within ±0.5°.
  The pins hold the actual turn to about 64 arcseconds, so the branch only
  rules out putting the part on backwards.
- **Rational to real.** As in every earlier stage, the claims hold at every
  rational pose; that they hold at every real pose is the usual continuity
  step.

The tests cross-check the certificate with an independent float model (the
rotation range at each origin solved by bisection from the slot, not by the
closed form the search uses): at the largest `B` and slot, scanning hole
`B`'s clearance circle, the largest move lies between the attained level and
the bound for every hole; at 4,000 random builds every move is under the
bound; and at 3,000 random builds with random holes in their zones the
6.355 mm stud always enters.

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
- **The stack itself is 1D.** Stages 1C and 1D add position tolerances with
  MMC and RFS, floating fasteners and parts, datum feature shift on a single
  datum feature, and composite frames, Stage 1E lets floating parts turn, and
  Stage 1F certifies 2D vector loops with angles when the closure has a
  closed-form solution, Stage 1G gives the exact condition for floating
  patterns of any size under slides, Stage 1H certifies loops with one
  unknown and no closed form, Stages 1I and 1J loops with any number of coupled
  unknowns, and Stage 1K one datum reference frame (`A|B|C` on a round pin
  and a diamond pin, 2D in the plane of `A`). Rotation is mechanized exactly
  for two features only, and there is no LMC datum and no general datum
  reference frame.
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

**Diagonal dominance, not a determinant (Stage 1J).** Stage 1I proved
uniqueness for two unknowns with an interval determinant. For three or more,
the choice was between an interval Gaussian elimination, which would need a
proof that each pivot step preserves the solution set, and strict diagonal
dominance after preconditioning, which needs one lemma (`dom_zero`) proved by
a largest-component argument and a leaf test that is one comparison per row.
Dominance was chosen: the proof is short, the check is cheap, and the
preconditioner `C` is untrusted, so a poor one can only cost a certificate,
never a false one. The price is completeness near singular configurations.

**Band hints are search hints (Stage 1J).** Tightening a band end by end costs
about a minute per example, too slow for every test and every prose check. The
example files carry the tightened band as `band_hint`; the gate checks
independently, against closed forms, that it is the tightest integer band.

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
TolStack/Float.lean      floating fasteners and floating parts, exact two-feature conditions
TolStack/Datum.lean      datum feature shift, datum-located joints, composite frames
TolStack/DatumExamples.lean  worked M10 joint, cover on dowels, flange on pilot
TolStack/Rigid.lean      rotation of floating parts: two-feature results exact under any turn
TolStack/RigidExamples.lean  three-pin part that fits only after a turn
TolStack/Region.lean     Stage 1K: a bound over a region cut out by inequalities
TolStack/Frame.lean      Stage 1K: datum frame A|B|C on a round pin and a diamond pin
TolStack/FrameExamples.lean  Stage 1K bracket (trees in FrameCerts, kernel checks in FrameCheck1 to 4)
TolStack/Audit.lean      axiom footprint gate (CI)
python/tolstack/         same model as a working tool, plus JSON -> Lean codegen
python/tests/            parity tests against the proved numbers, property tests
examples/axial_gap.json  the worked example
examples/dowel_fit.json  the worked position fit
examples/m10_float.json, cover_composite.json, flange_datum.json  Stage 1D joints
examples/bracket_frame.json  the Stage 1K bracket on a round pin and a diamond pin
TUTORIAL.md              step-by-step walk through the Stage 1D examples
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

For geometric tolerancing, in order of value: the any-size pattern rule with
rotation mechanized (Stage 1G proves it for slides); datum reference frames
beyond Stage 1K's single `A|B|C` scheme (datum features at MMB, tilt out of
the plane of `A`); and, for coupled loops, a certificate that degrades gracefully near
singular configurations, where Stage 1J's dominance test cannot pass. See
[../docs/ROADMAP.md](../docs/ROADMAP.md), item 9.

Across the wider brief: Stage 1(B) is the dimensional-consistency checker, which reuses this
same shape: a decidable predicate, a soundness theorem, a Python companion.
Stage 2 (Lyapunov envelope) is the first one that needs mathlib and an external
library, and should not start until that library is confirmed to exist and
build.
