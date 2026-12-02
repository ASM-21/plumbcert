/-
# TolStack.PositionExamples

Worked position-tolerance fits. Every claim about a concrete part or design is
closed by kernel computation (`decide`) or by applying a general theorem from
`TolStack.Position` to a decided side condition.
-/
import TolStack.Position
import TolStack.Examples

namespace TolStack
namespace PositionExamples

open Position

/-! ## A doweled joint, designed to zero margin

Plate A carries a pressed dowel, Ø8.000 +0.000/−0.015, positioned within Ø0.050
at MMC. Plate B has a clearance hole, Ø8.100 +0.050/−0.000, positioned within
Ø0.050 at MMC. Both are located to the same datum reference frame. -/

def dowelHole : Feature :=
  { label := "plate B clearance hole", kind := .hole, lo := 8100, hi := 8150, tol := 50 }

def dowelPin : Feature :=
  { label := "plate A dowel", kind := .pin, lo := 7985, hi := 8000, tol := 50 }

def dowelFit : Fit := { name := "dowel fit", hole := dowelHole, pin := dowelPin }

theorem dowelFit_wf : dowelFit.Wf := by decide

/-- Both virtual conditions are 8.050 mm: the design is exactly tight. -/
theorem dowelFit_vc : dowelHole.vc = 8050 ∧ dowelPin.vc = 8050 ∧ dowelFit.margin = 0 := by
  decide

/-- **Every conforming dowel enters every conforming hole.** -/
theorem dowelFit_assembles {h p : Part} (hh : dowelHole.Accepts h) (hp : dowelPin.Accepts p) :
    Assembles h p :=
  Fit.assembles_of_ok dowelFit_wf (by decide) hh hp

/-- **The margin is exactly zero.** One more micrometre of position tolerance
on either feature and some conforming pair interferes. This pins both
tolerances: neither can be loosened to give a different statement that
happens to stay true. -/
theorem dowelFit_is_tight :
    (∃ h p, ({ dowelHole with tol := 51 } : Feature).Accepts h ∧ dowelPin.Accepts p
      ∧ ¬ Assembles h p)
  ∧ (∃ h p, dowelHole.Accepts h ∧ ({ dowelPin with tol := 51 } : Feature).Accepts p
      ∧ ¬ Assembles h p) := by
  constructor
  · exact Fit.exists_interference_of_not_ok
      (fit := { hole := { dowelHole with tol := 51 }, pin := dowelPin }) (by decide) (by decide)
  · exact Fit.exists_interference_of_not_ok
      (fit := { hole := dowelHole, pin := { dowelPin with tol := 51 } }) (by decide) (by decide)

/-- The interfering pair at Ø0.051 is concrete: hole at MMC displaced 0.051 one
way, dowel at MMC displaced 0.050 the other. Their axes are 0.0505 mm apart
against 0.050 mm of radial clearance. -/
def looseHolePart : Part := ⟨8100, -51, 0⟩
def dowelPart : Part := ⟨8000, 50, 0⟩

/-- Each witness part sits exactly on the boundary of its own zone, so every
coordinate above is pinned: moving any of them takes the part out of
tolerance. (Mutation testing found that stating the parts twice, once per
conjunct, left the `dy` components free.) -/
theorem dowelFit_loose_witness :
    ({ dowelHole with tol := 51 } : Feature).Accepts looseHolePart
  ∧ dowelPin.Accepts dowelPart
  ∧ ¬ Assembles looseHolePart dowelPart := by
  decide

/-! ## RFS rejects parts that assemble

The same hole called out regardless of feature size. A hole made at 8.140 mm
with its axis 0.060 mm off in both x and y (position Ø0.0849, which a CMM
reports as 0.085) is rejected under RFS and accepted under MMC, and it provably
assembles with every conforming dowel. -/

def offHole : Part := { size := 8140, dx := 60, dy := 60 }

theorem rfs_rejects_assembling_part :
    (dowelHole.withMod .rfs).accepts offHole = false
  ∧ (dowelHole.withMod .mmc).accepts offHole = true
  ∧ ∀ p, dowelPin.Accepts p → Assembles offHole p := by
  refine ⟨by decide, by decide, ?_⟩
  intro p hp
  exact dowelFit_assembles (by decide) hp

/-- The design verdict is the same under RFS: the modifier changes which parts
pass inspection, not whether the design works. -/
theorem dowelFit_rfs_same_verdict :
    ({ dowelFit with hole := dowelHole.withMod .rfs, pin := dowelPin.withMod .rfs } : Fit).ok
      = dowelFit.ok :=
  Fit.ok_withMod _ _ _

/-! ## A two-feature pattern

The dowel fit plus an M6 cap screw in a tapped hole of plate A passing a
Ø6.600 +0.200/−0.000 clearance hole in plate B. The tapped hole's position
(Ø0.200 at MMC, taken as the screw's) and the clearance hole's (Ø0.400 at MMC)
use the fixed-fastener formula: 6.600 − 6.000 = 0.200 + 0.400. -/

def screwHole : Feature :=
  { label := "plate B M6 clearance hole", kind := .hole, lo := 6600, hi := 6800, tol := 400 }

def screw : Feature :=
  { label := "M6 screw in tapped hole", kind := .pin, lo := 5794, hi := 6000, tol := 200 }

def screwFit : Fit := { name := "M6 screw fit", hole := screwHole, pin := screw }

def plateJoint : Pattern := [dowelFit, screwFit]

theorem plateJoint_wf : Pattern.Wf plateJoint := by
  intro fit hmem
  simp only [plateJoint, List.mem_cons, List.mem_nil_iff, or_false] at hmem
  rcases hmem with rfl | rfl <;> decide

theorem plateJoint_assembles {fit : Fit} (hmem : fit ∈ plateJoint) {h p : Part}
    (hh : fit.hole.Accepts h) (hp : fit.pin.Accepts p) : Assembles h p :=
  Pattern.assembles_of_ok plateJoint_wf (by decide) hmem hh hp

/-! ## A floating fastener

An M8 bolt (largest size 8.000) through Ø9.000 +0.200/−0.000 clearance holes in
two plates, each positioned within Ø1.000 at MMC. Hole virtual condition is
8.000, so the bolt at true position clears both holes for any conforming plates.
-/

def boltHole (label : String) : Feature :=
  { label := label, kind := .hole, lo := 9000, hi := 9200, tol := 1000 }

def bolted : List Feature := [boltHole "upper plate", boltHole "lower plate"]

theorem bolted_assembles {f : Int} (hf : f ≤ 8000) :
    ∀ hole ∈ bolted, ∀ h, hole.Accepts h → Assembles h (fastenerAt f) := by
  apply floating_all_assemble _ _ hf
  · intro hole hmem
    simp only [bolted, List.mem_cons, List.mem_nil_iff, or_false] at hmem
    rcases hmem with rfl | rfl <;> decide
  · intro hole hmem
    simp only [bolted, List.mem_cons, List.mem_nil_iff, or_false] at hmem
    rcases hmem with rfl | rfl <;> decide

/-! ## Reporting -/

open Examples (mm)

def modStr : Modifier → String
  | .mmc => "MMC"
  | .rfs => "RFS"

def Feature.report (f : Feature) : String :=
  s!"  {f.label}: [{mm f.lo}, {mm f.hi}]  position dia {mm f.tol} at {modStr f.mod}  VC {mm f.vc}"

/-- A human-readable fit report. Every number here is produced by the same
functions the theorems are stated about. -/
def Fit.report (fit : Fit) : String :=
  let verdict := if fit.ok then "PASS" else "FAIL"
  s!"Position fit report: {fit.name} (all values in mm)\n" ++
  Feature.report fit.hole ++ "\n" ++
  Feature.report fit.pin ++ "\n" ++
  s!"  VC margin      : {mm fit.margin}\n" ++
  s!"  assembly test  : {verdict}"

end PositionExamples
end TolStack
