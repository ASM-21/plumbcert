/-
# TolStack.DatumExamples

Worked Stage 1D designs. Every claim about a concrete part or design is closed
by kernel computation (`decide`) or by a general theorem from `TolStack.Float`
or `TolStack.Datum` applied to a decided side condition. Each example is set at
exactly zero margin, and a companion theorem shows one micrometre more breaks it,
so no number below can drift without a proof failing.
-/
import TolStack.Datum

namespace TolStack
namespace DatumExamples

open Position Float Datum

/-! ## 1. One floating fastener: two holes trade margin

An M10 bolt (largest size 10.000) passes a Ø11.000 +0.200/−0.000 hole in each of
two plates located by dowels. Plate A's hole is positioned within Ø1.400 at MMC,
plate B's within Ø0.600. Hole A's virtual condition is 9.600, below the bolt, so
the textbook per-hole rule rejects the design. The exact rule accepts it:
plate B's hole has 0.400 of spare virtual condition and plate A's needs exactly
that. -/

def boltHoleA : Feature :=
  { label := "plate A M10 clearance hole", kind := .hole, lo := 11000, hi := 11200, tol := 1400 }

def boltHoleB : Feature :=
  { label := "plate B M10 clearance hole", kind := .hole, lo := 11000, hi := 11200, tol := 600 }

def m10 : FloatFit := { name := "M10 through two plates", holeA := boltHoleA, holeB := boltHoleB, f := 10000 }

theorem m10_wf : m10.Wf := by decide

/-- The per-hole rule fails; the exact rule passes, at zero slack. -/
theorem m10_verdicts : m10.okPerHole = false ∧ m10.ok = true ∧ m10.slack = 0 := by decide

/-- **Every M10 bolt passes every conforming pair of holes.** -/
theorem m10_passes {a b : Part} (ha : boltHoleA.Accepts a) (hb : boltHoleB.Accepts b)
    {fs : Int} (hfs : fs ≤ 10000) : BoltPasses fs a b :=
  FloatFit.passes_of_ok m10_wf (by decide) ha hb hfs

/-- One micrometre more on plate A and conforming plates exist that no M10 bolt
can pass. -/
theorem m10_is_tight :
    ∃ a b, ({ boltHoleA with tol := 1401 } : Feature).Accepts a ∧ boltHoleB.Accepts b
      ∧ ¬ BoltPasses 10000 a b :=
  FloatFit.exists_blocked_of_not_ok (ff := { m10 with holeA := { boltHoleA with tol := 1401 } })
    (by decide) (by decide)

/-! ## 2. Two bolts, two floating plates

Two M8 bolts (8.000) through Ø9.000 +0.100/−0.000 holes. Bolt 1's holes are
positioned within Ø1.200 (plate A) and Ø1.000 (plate B); bolt 2's within Ø0.800
and Ø1.000. Bolt 1 fails even the exact single-bolt check, by 0.200. Because
neither plate is located except by the bolts, bolt 2's spare 0.200 covers it. -/

def m8Hole (label : String) (tol : Int) : Feature :=
  { label := label, kind := .hole, lo := 9000, hi := 9100, tol := tol }

def m8Bolt1 : FloatFit := { holeA := m8Hole "A1" 1200, holeB := m8Hole "B1" 1000, f := 8000 }
def m8Bolt2 : FloatFit := { holeA := m8Hole "A2" 800, holeB := m8Hole "B2" 1000, f := 8000 }

def m8Joint : FloatPattern2 := { name := "two M8 bolts, floating plates", bolt1 := m8Bolt1, bolt2 := m8Bolt2 }

theorem m8Joint_wf : m8Joint.Wf := by decide

theorem m8Joint_verdicts : m8Bolt1.ok = false ∧ m8Bolt2.ok = true ∧ m8Joint.ok = true := by decide

/-- **Every conforming set of four holes lines up for both bolts.** -/
theorem m8Joint_aligns {a1 b1 a2 b2 : Part}
    (h1 : m8Bolt1.holeA.Accepts a1) (h2 : m8Bolt1.holeB.Accepts b1)
    (h3 : m8Bolt2.holeA.Accepts a2) (h4 : m8Bolt2.holeB.Accepts b2) :
    PlatesAlign 8000 8000 a1 b1 a2 b2 :=
  FloatPattern2.aligns_of_ok m8Joint_wf (by decide) h1 h2 h3 h4

theorem m8Joint_is_tight :
    ∃ a1 b1 a2 b2, (m8Hole "A1" 1201).Accepts a1 ∧ m8Bolt1.holeB.Accepts b1 ∧
      m8Bolt2.holeA.Accepts a2 ∧ m8Bolt2.holeB.Accepts b2 ∧ ¬ PlatesAlign 8000 8000 a1 b1 a2 b2 :=
  FloatPattern2.exists_blocked_of_not_ok
    (fp := { m8Joint with bolt1 := { m8Bolt1 with holeA := m8Hole "A1" 1201 } }) (by decide) (by decide)

/-! ## 3. Composite callouts on a two-dowel cover

A cover has two Ø6.100 +0.050/−0.000 holes under a composite callout: Ø0.500 at
MMC to the full datum reference frame (upper), Ø0.060 at MMC to each other
(lower). It drops over two dowels, Ø6.000 +0.000/−0.010, with Ø0.500 upper and
Ø0.040 lower. Both lower-segment virtual conditions are 6.040: zero margin.
Judged on the upper segment alone the joint would fail by 0.900 a pair. -/

def coverHole (label : String) : Composite :=
  { feature := { label := label, kind := .hole, lo := 6100, hi := 6150, tol := 500 }, frtz := 60 }

def dowel (label : String) : Composite :=
  { feature := { label := label, kind := .pin, lo := 5990, hi := 6000, tol := 500 }, frtz := 40 }

def cover : CompositeMate :=
  { name := "cover on two dowels", hole1 := coverHole "cover hole 1", hole2 := coverHole "cover hole 2",
    pin1 := dowel "dowel 1", pin2 := dowel "dowel 2" }

theorem cover_wf : cover.Wf := by decide

/-- Upper-segment fit fails by 0.900; the composite joint passes at zero margin. -/
theorem cover_verdicts :
    ({ hole := (coverHole "").feature, pin := (dowel "").feature } : Fit).margin = -900
    ∧ cover.ok = true
    ∧ cover.lowerMate.fit1.margin = 0 ∧ cover.lowerMate.fit2.margin = 0 := by decide

/-- **Every conforming cover drops over every conforming pair of dowels.** -/
theorem cover_assembles {h1 h2 p1 p2 : Part}
    (hH : Composite.Accepts2 cover.hole1 cover.hole2 h1 h2)
    (hP : Composite.Accepts2 cover.pin1 cover.pin2 p1 p2) : Mate2.Assembled h1 p1 h2 p2 :=
  CompositeMate.assembles_of_ok cover_wf (by decide) hH hP

/-- One micrometre more on one hole's lower segment and some conforming parts
cannot be assembled at any placement. -/
theorem cover_is_tight :
    ∃ h1 h2 p1 p2, Composite.Accepts2 { coverHole "cover hole 1" with frtz := 61 } cover.hole2 h1 h2 ∧
      Composite.Accepts2 cover.pin1 cover.pin2 p1 p2 ∧ ¬ Mate2.Assembled h1 p1 h2 p2 :=
  CompositeMate.exists_blocked_of_not_ok
    (m := { cover with hole1 := { coverHole "cover hole 1" with frtz := 61 } }) (by decide) (by decide)

/-- Inspection: both holes 0.300 off true position the same way pass; the same
displacements in opposite directions fail the lower segment, though each hole
alone is well inside the upper zone. At MMC the two lower zones are Ø0.060 each,
so the holes may sit at most 0.120 apart relative to each other: exactly 0.120
passes and 0.121 fails. Every part is built from `coverShifted1`, so each
literal here is pinned by one of these four verdicts. -/
def coverShifted1 : Part := ⟨6100, 300, 0⟩
def coverShifted2 : Part := { coverShifted1 with dy := 60 }
def coverSplit : Part := { coverShifted1 with dx := -300 }
def coverEdge : Part := { coverShifted1 with dx := 180 }
def coverPastEdge : Part := { coverShifted1 with dx := 179 }

theorem cover_inspection :
    Composite.accepts2 cover.hole1 cover.hole2 coverShifted1 coverShifted2 = true
    ∧ Composite.accepts2 cover.hole1 cover.hole2 coverShifted1 coverSplit = false
    ∧ Composite.accepts2 cover.hole1 cover.hole2 coverShifted1 coverEdge = true
    ∧ Composite.accepts2 cover.hole1 cover.hole2 coverShifted1 coverPastEdge = false := by decide

/-! ## 4. Datum feature shift on a flange

A flange's bolt holes, Ø6.600 +0.100/−0.000, are positioned within Ø0.200 at MMC
to a centre bore B, Ø20.000 +0.033/−0.000, referenced at MMB (20.000). -/

def bore : DatumRef := { label := "centre bore B", kind := .hole, lo := 20000, hi := 20033, mmb := 20000 }

def flangeHole : Feature :=
  { label := "flange bolt hole", kind := .hole, lo := 6600, hi := 6700, tol := 200 }

/-- A hole made at 6.650, 0.283 off true position relative to the bore's axis. -/
def offHole : Part := ⟨6650, 283, 0⟩

/-- With the bore at 20.033 the pattern may shift 0.033, and the hole is
accepted; with the bore at MMB, it is rejected. One more micrometre of offset
and it is rejected either way. -/
theorem flange_dfs :
    DfsAccepts bore 20033 [(flangeHole, offHole)]
    ∧ ¬ DfsAccepts bore 20000 [(flangeHole, offHole)]
    ∧ ¬ DfsAccepts bore 20033 [(flangeHole, { offHole with dx := 284 })] := by
  refine ⟨?_, ?_, ?_⟩
  · rw [dfs_single_iff (by decide) (by decide)]; decide
  · rw [dfs_single_iff (by decide) (by decide)]; decide
  · rw [dfs_single_iff (by decide) (by decide)]; decide

/-- The shift is shared. Two holes 0.220 off in opposite directions each pass on
their own with a 0.033 shift (0.220 ≤ 0.233), but not together: their spacing
error is 0.440 against 0.400 of summed zones. -/
def splitA : Part := ⟨6600, 220, 0⟩
def splitB : Part := ⟨6600, -220, 0⟩

theorem flange_shift_is_shared :
    DfsAccepts bore 20033 [(flangeHole, splitA)]
    ∧ DfsAccepts bore 20033 [(flangeHole, splitB)]
    ∧ ¬ DfsAccepts bore 20033 [(flangeHole, splitA), (flangeHole, splitB)] := by
  refine ⟨?_, ?_, ?_⟩
  · rw [dfs_single_iff (by decide) (by decide)]; decide
  · rw [dfs_single_iff (by decide) (by decide)]; decide
  · intro h
    have := dfs_spacing (by decide) (by decide) (by simp) (by simp) h
      (f1 := flangeHole) (f2 := flangeHole) (p1 := splitA) (p2 := splitB)
    revert this; decide

/-! ## 5. A datum fit gives back its clearance

The flange's bore takes a pilot boss on the mating part, Ø19.980 +0.000/−0.021
at MMB 19.980, so the datum fit has 0.020 of MMB clearance. The mating part
carries a stud, Ø6.000 +0.000/−0.012, positioned within Ø0.420 at MMC to its
boss at MMB. Stud and hole virtual conditions are 6.420 and 6.400: on its own
the pattern fit fails by 0.020. The datum fit's 0.020 covers it exactly. -/

def pilot : DatumRef := { label := "pilot boss", kind := .pin, lo := 19959, hi := 19980, mmb := 19980 }

def stud : Feature := { label := "stud", kind := .pin, lo := 5988, hi := 6000, tol := 420 }

def flangeJoint : DatumJoint :=
  { name := "flange on pilot", datumA := bore, datumB := pilot,
    fit := { name := "stud in bolt hole", hole := flangeHole, pin := stud } }

theorem flangeJoint_wf : flangeJoint.Wf := by decide

theorem flangeJoint_verdicts :
    flangeJoint.fit.ok = false ∧ flangeJoint.fit.margin = -20 ∧ flangeJoint.ok = true := by decide

/-- **Every conforming flange goes onto every conforming mating part**, with the
pilot in the bore and the stud in its hole. -/
theorem flangeJoint_assembles {dsA dsB : Int} {h p : Part}
    (hA : DfsAccepts bore dsA [(flangeHole, h)]) (hB : DfsAccepts pilot dsB [(stud, p)]) :
    DatumJoint.Assembled dsA dsB h p :=
  DatumJoint.assembles_of_ok flangeJoint_wf (by decide) hA hB

theorem flangeJoint_is_tight :
    ∃ dsA dsB h p, DfsAccepts bore dsA [(flangeHole, h)] ∧
      DfsAccepts pilot dsB [({ stud with tol := 421 }, p)] ∧ ¬ DatumJoint.Assembled dsA dsB h p :=
  DatumJoint.exists_blocked_of_not_ok
    (j := { flangeJoint with fit := { flangeJoint.fit with pin := { stud with tol := 421 } } })
    (by decide) (by decide)

end DatumExamples
end TolStack
