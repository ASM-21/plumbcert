/-
# TolStack.Audit

The CI gate. Every headline result is pinned to its exact axiom footprint with
`#guard_msgs`, so the build breaks if any of them ever comes to depend on
`sorryAx`. `propext`, `Classical.choice` and `Quot.sound` are the three standard
Lean axioms; anything else appearing here is a regression.

This is the mechanical check. It says the proofs are complete. It says nothing
about whether the definitions in `TolStack.Basic` faithfully model the drawing
in front of you, which is the part that still needs a human.
-/
import TolStack

namespace TolStack
namespace Audit

/-- info: 'TolStack.Stack.eval_mem_worstCase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.Stack.eval_mem_worstCase

/-- info: 'TolStack.Stack.wcLo_attained' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.Stack.wcLo_attained

/-- info: 'TolStack.Stack.wcHi_attained' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.Stack.wcHi_attained

/-- info: 'TolStack.Stack.fitsWithin_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.Stack.fitsWithin_sound

/-- info: 'TolStack.Stack.fitsWithin_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.Stack.fitsWithin_complete

/-- info: 'TolStack.Stack.noInterference_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.Stack.noInterference_sound

/-- info: 'TolStack.Stack.noInterference_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.Stack.noInterference_complete

/-- info: 'TolStack.Stack.wcHi_sub_wcLo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.Stack.wcHi_sub_wcLo

/-- info: 'TolStack.Stack.rssSq_le_wcWidth_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.Stack.rssSq_le_wcWidth_sq

/-- info: 'TolStack.Stack.fitsWithin_imp_rssFitsWithin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.Stack.fitsWithin_imp_rssFitsWithin

/-- info: 'TolStack.Stack.rss_check_unsound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.Stack.rss_check_unsound

/-- info: 'TolStack.Stack.fitsWithin_iff_slack_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.Stack.fitsWithin_iff_slack_nonneg

/-- info: 'TolStack.Stack.fitsWithin_budget' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.Stack.fitsWithin_budget

/-- info: 'TolStack.Stack.refines_worstCase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.Stack.refines_worstCase

/-- info: 'TolStack.Stack.refines_fitsWithin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.Stack.refines_fitsWithin

/-- info: 'TolStack.Stack.nominal_mem_worstCase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.Stack.nominal_mem_worstCase

/-- info: 'TolStack.Examples.axialGap_in_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.Examples.axialGap_in_window

/-- info: 'TolStack.Examples.axialGap_tight_window_fails' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.Examples.axialGap_tight_window_fails

/-- info: 'TolStack.Examples.axialGap_worst_build' depends on axioms: [propext] -/
#guard_msgs in
#print axioms TolStack.Examples.axialGap_worst_build

/-! ### Stage 1C: position tolerances -/

/-- info: 'TolStack.Position.nsq_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.Position.nsq_sub_le

/-- info: 'TolStack.Position.Feature.mmc_accepts_of_rfs_accepts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.Position.Feature.mmc_accepts_of_rfs_accepts

/-- info: 'TolStack.Position.Fit.assembles_of_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.Position.Fit.assembles_of_ok

/-- info: 'TolStack.Position.Fit.exists_interference_of_not_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.Position.Fit.exists_interference_of_not_ok

/-- info: 'TolStack.Position.Fit.ok_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.Position.Fit.ok_iff

/-- info: 'TolStack.Position.Fit.ok_of_tighter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.Position.Fit.ok_of_tighter

/-- info: 'TolStack.Position.Pattern.assembles_of_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.Position.Pattern.assembles_of_ok

/-- info: 'TolStack.Position.Pattern.exists_interference_of_not_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.Position.Pattern.exists_interference_of_not_ok

/-- info: 'TolStack.Position.floating_assembles_of_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.Position.floating_assembles_of_ok

/-- info: 'TolStack.Position.floating_all_assemble' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.Position.floating_all_assemble

/-- info: 'TolStack.PositionExamples.dowelFit_assembles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.PositionExamples.dowelFit_assembles

/-- info: 'TolStack.PositionExamples.dowelFit_is_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.PositionExamples.dowelFit_is_tight

/-- info: 'TolStack.PositionExamples.rfs_rejects_assembling_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.PositionExamples.rfs_rejects_assembling_part

/-- info: 'TolStack.PositionExamples.plateJoint_assembles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.PositionExamples.plateJoint_assembles

/-- info: 'TolStack.PositionExamples.bolted_assembles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.PositionExamples.bolted_assembles

/-! ### Stage 1D: floating parts, datum feature shift, composite frames -/

/-- info: 'TolStack.Float.meet2_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.Float.meet2_iff

/-- info: 'TolStack.Float.FloatFit.passes_iff_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.Float.FloatFit.passes_iff_ok

/-- info: 'TolStack.Float.FloatFit.ok_of_okPerHole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.Float.FloatFit.ok_of_okPerHole

/-- info: 'TolStack.Float.lower2_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.Float.lower2_iff

/-- info: 'TolStack.Float.pattern_assembles_of_group' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.Float.pattern_assembles_of_group

/-- info: 'TolStack.Float.Mate2.assembles_of_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.Float.Mate2.assembles_of_ok

/-- info: 'TolStack.Float.Mate2.exists_blocked_of_not_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.Float.Mate2.exists_blocked_of_not_ok

/-- info: 'TolStack.Float.FloatPattern2.aligns_iff_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.Float.FloatPattern2.aligns_iff_ok

/-- info: 'TolStack.Datum.dfs_of_accepts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.Datum.dfs_of_accepts

/-- info: 'TolStack.Datum.dfs_single_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.Datum.dfs_single_iff

/-- info: 'TolStack.Datum.dfs_spacing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.Datum.dfs_spacing

/-- info: 'TolStack.Datum.datum_pattern_assembles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.Datum.datum_pattern_assembles

/-- info: 'TolStack.Datum.DatumJoint.assembles_iff_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.Datum.DatumJoint.assembles_iff_ok

/-- info: 'TolStack.Datum.Composite.accepts2_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.Datum.Composite.accepts2_iff

/-- info: 'TolStack.Datum.CompositeMate.assembles_iff_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.Datum.CompositeMate.assembles_iff_ok

/-- info: 'TolStack.Datum.CompositeMate.ok_upper_independent' does not depend on any axioms -/
#guard_msgs in
#print axioms TolStack.Datum.CompositeMate.ok_upper_independent

/-- info: 'TolStack.DatumExamples.m10_passes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.DatumExamples.m10_passes

/-- info: 'TolStack.DatumExamples.m10_is_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.DatumExamples.m10_is_tight

/-- info: 'TolStack.DatumExamples.m8Joint_aligns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.DatumExamples.m8Joint_aligns

/-- info: 'TolStack.DatumExamples.m8Joint_is_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.DatumExamples.m8Joint_is_tight

/-- info: 'TolStack.DatumExamples.cover_assembles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.DatumExamples.cover_assembles

/-- info: 'TolStack.DatumExamples.cover_is_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.DatumExamples.cover_is_tight

/-- info: 'TolStack.DatumExamples.flange_dfs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.DatumExamples.flange_dfs

/-- info: 'TolStack.DatumExamples.flange_shift_is_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.DatumExamples.flange_shift_is_shared

/-- info: 'TolStack.DatumExamples.flangeJoint_assembles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.DatumExamples.flangeJoint_assembles

/-- info: 'TolStack.DatumExamples.flangeJoint_is_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.DatumExamples.flangeJoint_is_tight

/-- info: 'TolStack.Rigid.gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.Rigid.gap

/-- info: 'TolStack.Rigid.Mate2.rigid_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.Rigid.Mate2.rigid_iff

/-- info: 'TolStack.Rigid.FloatPattern2.rigid_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.Rigid.FloatPattern2.rigid_iff

/-- info: 'TolStack.Rigid.DatumJoint.rigid_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.Rigid.DatumJoint.rigid_iff

/-- info: 'TolStack.Rigid.CompositeMate.rigid_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.Rigid.CompositeMate.rigid_iff

/-- info: 'TolStack.Rigid.Rot.nsq_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.Rigid.Rot.nsq_apply

/-- info: 'TolStack.Rigid.rotAssembled_of_trans' depends on axioms: [propext] -/
#guard_msgs in
#print axioms TolStack.Rigid.rotAssembled_of_trans

/-- info: 'TolStack.RotationExample.rotation_rescues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.RotationExample.rotation_rescues


/-! ## Stage 1F: vector loops by interval splitting -/

/-- info: 'TolStack.Interval.ieval_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.Interval.ieval_sound

/-- info: 'TolStack.Interval.check_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.Interval.check_sound

/-- info: 'TolStack.Interval.checkPos_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.Interval.checkPos_sound

/-- info: 'TolStack.Interval.Expr.evalS_one' depends on axioms: [propext] -/
#guard_msgs in
#print axioms TolStack.Interval.Expr.evalS_one

/-- info: 'TolStack.Interval.Expr.evalS_scale' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.Interval.Expr.evalS_scale

/-- info: 'TolStack.Loop.Ratio.within_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.Loop.Ratio.within_of_check

/-- info: 'TolStack.Loop.Ratio.Within.int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.Loop.Ratio.Within.int

/-- info: 'TolStack.LoopExamples.clutch_band' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.LoopExamples.clutch_band

/-- info: 'TolStack.LoopExamples.clutch_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.LoopExamples.clutch_window

/-- info: 'TolStack.LoopExamples.vblock_band' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.LoopExamples.vblock_band

/-- info: 'TolStack.LoopExamples.vblock_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.LoopExamples.vblock_window

/-- info: 'TolStack.LoopExamples.tilt_band' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.LoopExamples.tilt_band

/-- info: 'TolStack.LoopExamples.tilt_window_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.LoopExamples.tilt_window_fails

/-- info: 'TolStack.LoopFindings.tilt_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.LoopFindings.tilt_even

/-- info: 'TolStack.LoopFindings.tilt_linearized_misses' does not depend on any axioms -/
#guard_msgs in
#print axioms TolStack.LoopFindings.tilt_linearized_misses

/-- info: 'TolStack.LoopFindings.vblock_beats_linear' does not depend on any axioms -/
#guard_msgs in
#print axioms TolStack.LoopFindings.vblock_beats_linear

/-! ## Stage 1G: floating patterns of any size -/

/-- info: 'TolStack.Pattern.passes_iff_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.Pattern.passes_iff_ok

/-- info: 'TolStack.Pattern.assembled_of_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.Pattern.assembled_of_ok

/-- info: 'TolStack.Pattern.exists_blocked_of_not_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.Pattern.exists_blocked_of_not_ok

/-- info: 'TolStack.Pattern.common_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.Pattern.common_point

/-- info: 'TolStack.Pattern.ok_of_okPerFit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.Pattern.ok_of_okPerFit

/-- info: 'TolStack.PatternExamples.cover_passes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.PatternExamples.cover_passes

/-- info: 'TolStack.PatternExamples.cover_perFit_rejects' does not depend on any axioms -/
#guard_msgs in
#print axioms TolStack.PatternExamples.cover_perFit_rejects

/-- info: 'TolStack.PatternExamples.coverLooser_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.PatternExamples.coverLooser_fails

/-- info: 'TolStack.PatternExamples.coverLooser_blocked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.PatternExamples.coverLooser_blocked

/-! ## Stage 1H: implicit loops -/

/-- info: 'TolStack.Interval.Expr.dd_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.Interval.Expr.dd_identity

/-- info: 'TolStack.Interval.Expr.evalS_subst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.Interval.Expr.evalS_subst

/-- info: 'TolStack.Interval.centred_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.Interval.centred_sound

/-- info: 'TolStack.Interval.checkPosC_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.Interval.checkPosC_sound

/-- info: 'TolStack.Implicit.Loop.facts_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.Implicit.Loop.facts_of_check

/-- info: 'TolStack.Implicit.Loop.closure_mem_band' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.Implicit.Loop.closure_mem_band

/-- info: 'TolStack.Implicit.Loop.bracket' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.Implicit.Loop.bracket

/-- info: 'TolStack.Implicit.Loop.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.Implicit.Loop.mono

/-- info: 'TolStack.Implicit.Loop.closure_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.Implicit.Loop.closure_unique

/-- info: 'TolStack.Implicit.Loop.closure_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.Implicit.Loop.closure_lt

/-- info: 'TolStack.Implicit.Loop.closure_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.Implicit.Loop.closure_gt

/-- info: 'TolStack.Implicit.Loop.closure_mem_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.Implicit.Loop.closure_mem_window

/-- info: 'TolStack.Implicit.Loop.band_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.Implicit.Loop.band_int

/-- info: 'TolStack.ImplicitExamples.fourbar_band' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.ImplicitExamples.fourbar_band

/-- info: 'TolStack.ImplicitExamples.fourbar_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.ImplicitExamples.fourbar_unique

/-- info: 'TolStack.ImplicitExamples.fourbar_lo_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.ImplicitExamples.fourbar_lo_attained

/-- info: 'TolStack.ImplicitExamples.fourbar_hi_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.ImplicitExamples.fourbar_hi_attained

/-- info: 'TolStack.ImplicitExamples.fourbar_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.ImplicitExamples.fourbar_window

/-- info: 'TolStack.ImplicitExamples.toggle_band' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.ImplicitExamples.toggle_band

/-- info: 'TolStack.ImplicitExamples.toggle_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.ImplicitExamples.toggle_unique

/-- info: 'TolStack.ImplicitExamples.toggle_hi_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.ImplicitExamples.toggle_hi_attained

/-- info: 'TolStack.ImplicitExamples.toggle_linearized_misses_hi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.ImplicitExamples.toggle_linearized_misses_hi

/-- info: 'TolStack.ImplicitExamples.toggle_window_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.ImplicitExamples.toggle_window_fails

/-- info: 'TolStack.ImplicitExamples.cam_band' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.ImplicitExamples.cam_band

/-- info: 'TolStack.ImplicitExamples.cam_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.ImplicitExamples.cam_unique

/-- info: 'TolStack.ImplicitExamples.cam_lo_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.ImplicitExamples.cam_lo_attained

/-- info: 'TolStack.ImplicitExamples.cam_hi_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.ImplicitExamples.cam_hi_attained

/-- info: 'TolStack.ImplicitExamples.cam_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TolStack.ImplicitExamples.cam_window
end Audit
end TolStack
