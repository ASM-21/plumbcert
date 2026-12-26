# TolStack tutorial: floating parts, datum shift, composite frames

This walks through the three Stage 1D worked examples. Each one is a real joint
type where the usual hand rule is conservative, and each is set at exactly zero
margin so you can see both sides of the line. Allow about twenty minutes.

You need Python 3.10 or later for the tool, and Lean 4.22.0 if you want the
kernel-checked certificates. Nothing else: no packages, no mathlib.

```bash
git clone https://github.com/ASM-21/plumbcert.git
cd plumbcert/tolstack
lake build            # optional: builds and checks every proof
cd python
```

All lengths in the JSON files are integers in micrometres. Reports print
millimetres. Axis offsets are diametral, which is the number a CMM reports as
position: a hole whose axis is 0.050 mm off true position has an offset of
0.100.

## 1. A bolt through two plates

Two plates are each located by their own dowels. An M10 bolt, largest size
10.000, goes through a clearance hole in each. Both holes are Ø11.000
+0.200/−0.000. Plate A's hole is positioned within Ø1.400 at MMC, plate B's
within Ø0.600.

The textbook floating-fastener rule checks each hole on its own: the hole's
virtual condition, its smallest size minus its position tolerance, must clear
the bolt. Plate A's hole has a virtual condition of 11.000 − 1.400 = 9.600,
below the bolt, so the rule rejects the design.

```bash
python3 -m tolstack ../examples/m10_float.json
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

The exact check passes. The bolt is not held at true position; it finds its own
way through. Plate B's hole has 0.400 of virtual condition to spare and plate A's
needs exactly that much, so the combined slack is zero and every bolt passes
every conforming pair of holes. That is a theorem, `FloatFit.passes_iff_ok`, and
it holds in both directions: when the combined slack goes negative there is a
conforming pair of holes the bolt cannot pass.

Try it. Raise plate A's position tolerance by one micrometre:

```bash
sed 's/"tol": 1400/"tol": 1401/' ../examples/m10_float.json > /tmp/m10_bad.json
python3 -m tolstack /tmp/m10_bad.json; echo "exit $?"
```
```
  combined slack    : -0.001
  per-hole rule     : FAIL
  exact check       : FAIL
  blocking parts (size; axis offset x, y as a CMM reports position):
    plate A M10 clearance hole: 11.000; -1.401, 0.000
    plate B M10 clearance hole: 11.000; 0.600, 0.000
exit 1
```

The tool names the pair that blocks the bolt: both holes at their smallest size,
displaced as far as their tolerances allow in opposite directions. Both holes
conform to the drawing and the bolt does not go through. The exit code is 1, so
this belongs in CI.

**Get a certificate.** The same JSON produces a Lean module that the kernel
checks:

```bash
python3 -m tolstack ../examples/m10_float.json --lean /tmp/M10.lean
cd .. && lake env lean /tmp/M10.lean && echo "kernel-checked"
```

The module defines the joint from the JSON, closes `joint.slack = 0` by
computation, and then states `joint_passes`, which says every bolt passes every
conforming pair, by applying the general theorem. For a failing design it states
`joint_blocked` instead. The numbers the tool prints and the numbers the kernel
signs off on come from the same file.

## 2. A cover on two dowels, composite frame

A cover has two Ø6.100 +0.050/−0.000 holes that go over two dowels pressed into
a base. Every feature has a composite position frame: the upper segment is
Ø0.500 at MMC to the part's datums, and the lower segment controls the pattern
to itself only, Ø0.060 for the holes and Ø0.040 for the dowels.

Neither part is fixed to the other's datums. The cover drops onto whatever the
dowels are. So the question is whether the hole pattern and the dowel pattern
always line up, and that depends only on the lower segments. The upper segment
says where the pattern is on its own part, which a floating part does not care
about.

```bash
python3 -m tolstack ../examples/cover_composite.json
```
```
Composite mating report: cover on two dowels (all values in mm)
  pair 1 lower-segment margin : 0.000
  pair 2 lower-segment margin : 0.000
  upper-segment margins       : -0.900, -0.900 (do not affect assembly)
  exact check                 : PASS
  with rotation               : PASS
```

Checked naively against the upper segment, each pair would fail by 0.900. The
lower segment passes at exactly zero. `CompositeMate.ok_upper_independent` is
the theorem behind "do not affect assembly": the verdict is literally the same
function of the design whatever the upper tolerance is, and Lean proves it by
reflexivity, with no axioms at all.

**What the lower segment means at inspection.** It does not say each hole is
within Ø0.060 of true position. It says both holes are within Ø0.060 of a
pattern that may shift as a whole. In Lean:

```lean
theorem cover_inspection :
    Composite.accepts2 cover.hole1 cover.hole2 coverShifted1 coverShifted2 = true
    ∧ Composite.accepts2 cover.hole1 cover.hole2 coverShifted1 coverSplit = false
    ∧ Composite.accepts2 cover.hole1 cover.hole2 coverShifted1 coverEdge = true
    ∧ Composite.accepts2 cover.hole1 cover.hole2 coverShifted1 coverPastEdge = false
```

Both holes 0.300 off true position in the same direction pass. The same
displacement in opposite directions fails, although each hole alone is well
inside its upper zone. At MMC the holes may sit at most 0.120 apart relative to
each other: exactly 0.120 passes and 0.121 fails.

## 3. A flange on a pilot, datum feature shift

A flange is located by its centre bore B, Ø20.000 +0.033/−0.000, on a pilot boss
Ø19.980 −0.021/+0.000. The flange's bolt holes are positioned to B at MMB. A
stud in the mating part is positioned to the pilot at MMB.

When a datum feature departs from its MMB size, the pattern gets extra room, the
datum feature shift. For one feature on its own, that room is exactly an extra
bonus equal to the departure (`Datum.dfs_single_iff`). The catch is that the
shift moves the whole pattern, not each hole separately:

```lean
theorem flange_shift_is_shared : ...
```

Two holes, one 0.220 off in x and the other 0.220 off the other way, each pass
with the bore at its largest size. Together they are rejected: the bore can
shift the pattern one way, not both.

Now the assembly. The stud's own fit to the flange hole fails by 0.020 on the
usual virtual-condition check:

```bash
python3 -m tolstack ../examples/flange_datum.json
```
```
Datum joint report: flange on pilot (all values in mm)
  datum fit MMB clearance : 0.020
  pattern fit VC margin   : -0.020
  combined                : 0.000
  pattern fit alone       : FAIL
  exact check             : PASS
  with rotation           : PASS
```

The bore and the boss have 0.020 of clearance at MMB. However the flange rattles
on the pilot, the stud can use that clearance, and it covers the shortfall
exactly. `DatumJoint.assembles_iff_ok` proves this is the exact condition. Raise
the stud's position tolerance by one micrometre and the tool names a blocking
build: bore and boss both at MMB so there is no shift to use, the hole and the
stud displaced in opposite directions.

## 4. Letting the part turn

The `with rotation` line is Stage 1E. A floating part can rotate as well as
slide, and for every two-feature joint above that changes nothing: a pass stays
a pass, and the blocking parts stay blocked however the part is turned
(`Rigid.Mate2.rigid_iff` and its siblings). Raise the stud's tolerance by a
micrometre again and the line reads

```
  with rotation           : FAIL (features at least 0.211 apart)
```

The figure is the theorem's hypothesis: the stud must sit farther from the
datum axis than it is allowed to wander. Any real flange meets it.

Three features are different. `RotationExample.rotation_rescues` is a three-pin
part, every pin inside its Ø0.401 position tolerance, that goes into its holes
after a 1.15° turn and cannot be placed by any slide. So for patterns of three
or more features the tool's any-size checks stay sufficient conditions, and a
slide-only verdict can be pessimistic.

## A loop with an angle (Stage 1F)

A Ø20.000 ± 0.005 mm cylinder rests in a V-block whose included angle is
90° ± 0.5°. How high can the top of the cylinder sit above the V's vertex?

**By hand.** With half-angle α, the centre sits `r / sin α` above the vertex, so
the top is at `H = r (1 + 1/sin α)`. H grows with r and shrinks as α opens, so
the extremes are at corners: the largest cylinder in the sharpest V, and the
smallest in the widest.

| Build | r (mm) | α | H (mm) |
|---|---|---|---|
| low | 9.9975 | 45.25° | 24.0748 |
| high | 10.0025 | 44.75° | 24.2103 |

A linearized analysis instead adds `|∂H/∂r| Δr + |∂H/∂α| Δα` to the nominal
24.1421 mm. Here that gives a high of 24.2099 mm, about 0.4 µm short of the
corner, because `1/sin α` curves. That is small here. At a stationary point it is
not: the tilted post example in the README loses 15 µm the same way.

**With the tool.**

```bash
cd python && python3 -m tolstack ../examples/vblock_loop.json
```
```
  certified     : [24.0740 mm, 24.2110 mm]
  linearized    : [24.0743 mm, 24.2099 mm]  (estimate, not a bound)
```

The certified band is proved at every rational point of the tolerance box, not
just the corners you thought to check, and the tool would have found the worst
point even if it were inside the box. Each end is also shown attained to within
1 µm by an in-tolerance build. The angle went in as `t = tan(α/2)`; the box for t
was rounded outward from 44.75° to 45.25°, which is the one step Lean takes on
trust from Python.

## What the proofs do not cover

Placements are translation only in the Stage 1D theorems, and rotation is
covered exactly only for two features (Stage 1E). Datum references are one feature
of size each, with no plane-and-two-features reference frame and no secondary
datum shift. Vector loops need a closed-form closure, and their bands are proved
at rational points with the angle-to-tangent rounding done in Python. One cross-section, perfect circles, no LMC. The exact results are
for two features; for patterns of any size the theorems are sufficient
conditions. See the Stage 1D section of [README.md](README.md) for the full
list, and [../docs/LIMITATIONS.md](../docs/LIMITATIONS.md) for the repository as
a whole.

## Your own joint

Copy whichever example matches your joint, edit the numbers, and run the tool.
The schema is the example: `float_fit` takes `fastener_max`, `hole_a` and
`hole_b`; `composite_mate` takes `hole1`, `hole2`, `pin1` and `pin2`, each with a
`frtz` lower-segment tolerance; `datum_joint` takes `datum_hole` and
`datum_boss` with an `mmb`, plus `hole` and `pin`. Every feature takes `lo`,
`hi`, `tol` and an optional `label`. Bad input, such as a lower segment larger
than its upper or an MMB inside the size band, is rejected with a message rather
than checked.
