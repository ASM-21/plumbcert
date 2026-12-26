/-
# TolStack.PatternExamples

Stage 1G worked examples: a three-dowel cover whose patterns float.

A cover locates on three dowels. Each pattern (holes in the cover, dowels in
the base) is located only to itself, so the cover may slide to wherever it
fits. Dowel 1 is held loosely: its own virtual-condition margin is -0.030 mm,
so the per-fit rule (every fit clears on its own) rejects the design. Dowels 2
and 3 each have +0.030 mm. Every pair sums to zero or more, so by
`Pattern.passes_iff_ok` every conforming cover goes onto every conforming
base, with no slack at all. Make dowel 2 one micrometre worse and the design
fails, and the theorem hands back the cover and base that will not go together.
-/
import TolStack.Pattern

namespace TolStack
namespace PatternExamples

open Position Float Pattern

/-- Cover hole for dowel 1: Ø8.100 +0.050/−0, position Ø0.060 at MMC (VC 8.040). -/
def hole1 : Feature :=
  { label := "cover hole 1", kind := .hole, lo := 8100, hi := 8150, tol := 60 }

/-- Dowel 1: Ø8.000 +0/−0.010, position Ø0.070 at MMC (VC 8.070). Margin −0.030. -/
def pin1 : Feature :=
  { label := "dowel 1", kind := .pin, lo := 7990, hi := 8000, tol := 70 }

/-- Cover holes 2 and 3: Ø8.100 +0.050/−0, position Ø0.030 at MMC (VC 8.070). -/
def hole23 : Feature :=
  { label := "cover hole 2 or 3", kind := .hole, lo := 8100, hi := 8150, tol := 30 }

/-- Dowels 2 and 3: Ø8.000 +0/−0.010, position Ø0.040 at MMC (VC 8.040). Margin +0.030. -/
def pin23 : Feature :=
  { label := "dowel 2 or 3", kind := .pin, lo := 7990, hi := 8000, tol := 40 }

def cover : List Fit :=
  [{ name := "dowel 1", hole := hole1, pin := pin1 },
   { name := "dowel 2", hole := hole23, pin := pin23 },
   { name := "dowel 3", hole := hole23, pin := pin23 }]

theorem cover_wf : ∀ f ∈ cover, f.Wf := by decide

/-- The margins: −30, +30, +30 µm. -/
theorem cover_margins : cover.map Fit.margin = [-30, 30, 30] := by decide

/-- **The cover always goes on**, every conforming cover onto every conforming
base, at some slide. -/
theorem cover_passes : Passes cover := (passes_iff_ok cover_wf).mpr (by decide)

/-- The per-fit rule rejects it, because dowel 1 alone does not clear. -/
theorem cover_perFit_rejects : okPerFit cover = false := by decide

/-- Dowel 2 one micrometre looser in position. -/
def coverLooser : List Fit :=
  [{ name := "dowel 1", hole := hole1, pin := pin1 },
   { name := "dowel 2", hole := hole23, pin := { pin23 with tol := 41 } },
   { name := "dowel 3", hole := hole23, pin := pin23 }]

theorem coverLooser_wf : ∀ f ∈ coverLooser, f.Wf := by decide

/-- **No slack**: one micrometre more on dowel 2 and some conforming cover and
base do not go together at any slide. -/
theorem coverLooser_fails : ¬ Passes coverLooser := fun h =>
  absurd ((passes_iff_ok coverLooser_wf).mp h) (by decide)

/-- The blocking build, every feature conforming at its own true position. -/
theorem coverLooser_blocked :
    ∃ bs : List (Fit × Part × Part), bs.map (·.1) = coverLooser ∧
      (∀ x ∈ bs, x.1.hole.Accepts x.2.1 ∧ x.1.pin.Accepts x.2.2) ∧ ¬ Pattern.Assembled bs :=
  exists_blocked_of_not_ok coverLooser_wf (by decide)

end PatternExamples
end TolStack
