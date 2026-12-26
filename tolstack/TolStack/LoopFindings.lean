/-
# TolStack.LoopFindings

Stage 1F, part 3: what a linearized analysis gets wrong.

The direct linearization method (DLM) used by many 2D and 3D tolerance tools
replaces the loop by its first-order Taylor expansion about nominal and sums
`|∂f/∂xᵢ| · halfbandᵢ`. That is an estimate. These are kernel-checked builds
that it does not cover.

* **The tilted post.** At the square position the height `L cos θ` has zero
  slope in θ (`tilt_even`: the loop is even in the tilt), so any linearization
  there reports that the angle tolerance costs nothing, and its worst-case low
  is the shortest post, 99.990 mm. A post inside the ±1° tolerance sits at
  99.9748 mm, 15 µm lower (`tilt_linearized_misses`). Against a 99.980 mm
  requirement the linear estimate passes and the part does not
  (`LoopExamples.tilt_window_fails`). This is the angular counterpart of the
  RSS counterexample in `TolStack.Examples`: a cosine error, invisible to a
  first-order sum.
* **The V-block.** Away from a stationary point the miss is second order and
  small, but it is still a miss: the linearized high for the cylinder top is
  24.2099 mm, and an in-range build reaches 24.2102 mm
  (`vblock_beats_linear`). The linearized numbers are computed by the Python
  bridge (`Loop.linearized`) and checked there by a test; Lean checks the
  builds.
-/
import TolStack.LoopExamples

namespace TolStack
namespace LoopFindings

open Interval Loop Ratio LoopExamples

/-- The tilted-post loop is even in the tilt: the same height at `+T` and
`-T`. So its slope in the tilt at the square position is zero, and a
linearization there gives the angle tolerance no effect. -/
theorem tilt_even (L T : Int) :
    tilt.num.eval [L, T] = tilt.num.eval [L, -T] ∧ tilt.den.eval [L, T] = tilt.den.eval [L, -T] := by
  simp only [tilt, Expr.eval, pget]
  constructor <;> grind

/-- **A linearized worst case is not a bound.** The linear estimate's low for
the post is its shortest length, 99990 µm. An in-range build (tilt inside the
±1° tolerance, rounded inward), `tiltLoBuild = [99990, -8725]`, sits below
99975 µm, 15 µm under it. (The denominator is positive there: `tilt_band`.) -/
theorem tilt_linearized_misses :
    InBoxInt tiltInner tiltLoBuild = true ∧
    tilt.num.eval tiltLoBuild < 99975 * tilt.den.eval tiltLoBuild := by
  decide

/-- The linearized high for the V-block, 24209.9 µm, is beaten by an in-range
build, `vblockHiBuild = [20005, 411661]`, at more than 24210.2 µm. -/
theorem vblock_beats_linear :
    InBoxInt vblockInner vblockHiBuild = true ∧
    242102 * vblock.den.eval vblockHiBuild < 10 * vblock.num.eval vblockHiBuild := by
  decide

end LoopFindings
end TolStack
