/-
# TolStack.RigidExamples

A three-pin part that goes into its holes after a 1.15° turn and cannot be
placed by any slide. Two-feature joints are never rescued by rotation
(`TolStack.Rigid`); from three features up, they can be, so the translation-only
results of Stage 1D are conservative for larger patterns.

Part A has three Ø6.010 holes at true position, at the corners of a right angle
with legs of 10.001 mm. Part B has three Ø6.000 pins, the same nominal pattern.
Pin 1 is at true position; pins 2 and 3 are each 0.200 off, sideways to their
leg and in the same rotational sense, as if the pin pattern were drilled turned.
Every part conforms: the pin pattern's position tolerance is Ø0.401 at MMC, and
each displaced pin is Ø0.40002 off, so Ø0.400 would reject them.

Clearance is 0.010 on diameter. Pin 1 pins the translation to within 0.005 of
zero, and then pin 2 is 0.200 out. Turning part B by the angle with cosine
19998/20002 and sine 400/20002 lands all three pins exactly on their holes.

All lengths are µm and offsets diametral, so nominal positions are twice the
real coordinates: 20002 is 10.001 mm.
-/
import TolStack.Rigid

namespace TolStack
namespace RotationExample

open Position Float Rigid

def holeF : Feature := { label := "part A hole", kind := .hole, lo := 6010, hi := 6030, tol := 100 }
def pinF : Feature := { label := "part B pin", kind := .pin, lo := 5990, hi := 6000, tol := 401 }

def site1 : Site := ⟨0, 0, ⟨6010, 0, 0⟩, ⟨6000, 0, 0⟩⟩
def site2 : Site := ⟨20002, 0, ⟨6010, 0, 0⟩, ⟨6000, -4, -400⟩⟩
def site3 : Site := ⟨0, 20002, ⟨6010, 0, 0⟩, ⟨6000, 400, -4⟩⟩
def sites : List Site := [site1, site2, site3]

/-- The turn: cosine 19998/20002, sine 400/20002, about 1.15°. -/
def turn : Rot := ⟨19998, 400, 20002⟩

theorem turn_wf : turn.Wf := by decide

/-- Both drawings are well formed and every hole and every pin conforms. -/
theorem parts_conform : holeF.Wf ∧ pinF.Wf ∧ ∀ s ∈ sites, holeF.Accepts s.hole ∧ pinF.Accepts s.pin := by
  decide

/-- The pins are as far off as the drawing allows, to the micrometre: at Ø0.400
the displaced pins would be rejected. -/
theorem pins_at_limit : ¬ ({ pinF with tol := 400 } : Feature).Accepts site2.pin := by decide

/-- After the turn every pin axis is exactly on its hole axis. -/
theorem turned_exact : ∀ s ∈ sites,
    turn.apply (s.x + s.pin.dx) (s.y + s.pin.dy) = (turn.c * (s.x + s.hole.dx), turn.c * (s.y + s.hole.dy)) := by
  decide

/-- So part B goes in after the turn (with no further slide, though the
clearance would allow one). -/
theorem turned_fits : RotAssembled sites := ⟨turn, 1, 0, 0, turn_wf, by decide, by decide⟩

/-- No translation fits: pins 1 and 2 alone already rule it out. -/
theorem no_slide_fits : ¬ TransAssembled sites := by
  rintro ⟨N, tx, ty, hN, hs⟩
  have h1 := (hs site1 (by simp [sites])).2
  have h2 := (hs site2 (by simp [sites])).2
  simp only [site1, site2] at h1 h2
  have r : 0 ≤ N * (6010 - 6000) := Int.mul_nonneg (by omega) (by decide)
  have tri := nsq_sub_le r r h2 h1
  have e : nsq (N * (20002 + 0) - (N * (20002 + -4) + tx) - (N * (0 + 0) - (N * (0 + 0) + tx)))
      (N * (0 + 0) - (N * (0 + -400) + ty) - (N * (0 + 0) - (N * (0 + 0) + ty)))
      = N * N * 160016 := by simp only [nsq]; grind
  have e2 : (N * (6010 - 6000) + N * (6010 - 6000)) * (N * (6010 - 6000) + N * (6010 - 6000))
      = N * N * 400 := by grind
  rw [e, e2] at tri
  have := le_of_scaled hN tri
  omega

/-- **A turn rescues a fit that no slide can.** -/
theorem rotation_rescues :
    (holeF.Wf ∧ pinF.Wf ∧ ∀ s ∈ sites, holeF.Accepts s.hole ∧ pinF.Accepts s.pin) ∧
      RotAssembled sites ∧ ¬ TransAssembled sites :=
  ⟨parts_conform, turned_fits, no_slide_fits⟩

end RotationExample
end TolStack
