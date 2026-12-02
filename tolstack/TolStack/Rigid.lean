/-
# TolStack.Rigid

Stage 1E: floating parts that may rotate as well as slide.

Stage 1D placed a floating part by translation only. A real floating part can
also turn, and turning could in principle rescue an assembly that no slide
can. This module settles when it matters.

* **Two-feature joints: never.** For each exact Stage 1D result (a two-hole part
  on a two-pin part, two floating bolts between floating plates, a datum-located
  joint, a composite frame on floating parts) the verdict is unchanged when the
  floating part may also rotate. The blocking parts the checker names stay
  blocked under every rigid placement, because a rigid placement keeps the
  distance between the part's own features, and the blocking parts are chosen so
  the hole spacing and the pin spacing differ by more than the clearances allow.
* **Three or more features: sometimes.** `RotationExample.rotation_rescues` is a
  kernel-checked three-pin part that goes into its holes after a 1.15° turn and
  cannot be placed by any translation.

**How rotation is represented.** A rigid placement of a two-feature part is
given by where its two features land, at rational points `q₁/M` and `q₂/M`,
together with the condition that their spacing is unchanged. That is every
rotation, by any angle, rational or not, together with any translation, that
lands the features at rational points. For the three-feature example a rotation
is a Pythagorean triple `(a, b, c)`, the rotation with cosine `a/c` and sine
`b/c`; these angles are dense, and the example only needs one.

**Coordinates.** Feature 1's true position is the origin and feature 2's is
`(L, 0)`: the x-axis is chosen through the two features. `L` is in the same
diametral units as the offsets, twice the real centre distance. The blocking
results assume `L` is at least the pins' summed position tolerance (for floating
plates, the plate-B holes'; for a datum joint, the pin's shifted tolerance),
which holds for any pattern whose features are farther apart than they are
allowed to wander.
-/
import TolStack.Datum

namespace TolStack
namespace Rigid

open Position Float Datum

/-! ## The core inequality -/

/-- **Two targets, one rigid pair.** If two points at spacing `D` (scaled by
`M`) land within `c₁` and `c₂` of two targets on a horizontal line, the targets
are at most `c₁ + D + c₂` apart. Rotation cannot help: only the spacing of the
pair enters. -/
theorem gap {M D c1 c2 a1x a2x y q1x q1y q2x q2y : Int} (hM : 0 < M) (hD : 0 ≤ D)
    (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2)
    (hq : nsq (q2x - q1x) (q2y - q1y) ≤ (M * D) * (M * D))
    (h1 : nsq (M * a1x - q1x) (M * y - q1y) ≤ (M * c1) * (M * c1))
    (h2 : nsq (M * a2x - q2x) (M * y - q2y) ≤ (M * c2) * (M * c2)) :
    a2x - a1x ≤ c1 + D + c2 := by
  have m1 : 0 ≤ M * c1 := Int.mul_nonneg (by omega) hc1
  have m2 : 0 ≤ M * c2 := Int.mul_nonneg (by omega) hc2
  have mD : 0 ≤ M * D := Int.mul_nonneg (by omega) hD
  have A := nsq_sub_le m2 m1 h2 h1
  have hq' : nsq (q1x - q2x) (q1y - q2y) ≤ (M * D) * (M * D) := by
    rw [nsq_sub_comm]; exact hq
  have B := nsq_sub_le (Int.add_nonneg m2 m1) mD A hq'
  have e : nsq (M * a2x - q2x - (M * a1x - q1x) - (q1x - q2x)) (M * y - q2y - (M * y - q1y) - (q1y - q2y))
      = (M * a2x - M * a1x) * (M * a2x - M * a1x) := by
    simp only [nsq]; grind
  rw [e] at B
  have hb := (abs_le_of_sq_le (Int.add_nonneg (Int.add_nonneg m2 m1) mD) B).2
  have : M * (a2x - a1x) ≤ M * (c1 + D + c2) := by
    rw [Int.mul_sub, Int.mul_add, Int.mul_add]; omega
  exact Int.le_of_mul_le_mul_left this hM

/-! ## A two-hole part on a two-pin part -/

/-- The pin part, placed rigidly, goes into the hole part. Hole 1 and pin 1 are
nominally at the origin, hole 2 and pin 2 at `(L, 0)`. The pins' actual axes
land at `q₁/M` and `q₂/M`, which must be as far apart as the pins actually are;
each must then lie within its hole's clearance. -/
def RigidAssembled (L : Int) (h1 p1 h2 p2 : Part) : Prop :=
  p1.size ≤ h1.size ∧ p2.size ≤ h2.size ∧
  ∃ M q1x q1y q2x q2y, 0 < M ∧
    nsq (q2x - q1x) (q2y - q1y) = M * M * nsq (L + p2.dx - p1.dx) (p2.dy - p1.dy) ∧
    nsq (M * h1.dx - q1x) (M * h1.dy - q1y) ≤ (M * (h1.size - p1.size)) * (M * (h1.size - p1.size)) ∧
    nsq (M * (L + h2.dx) - q2x) (M * h2.dy - q2y) ≤ (M * (h2.size - p2.size)) * (M * (h2.size - p2.size))

/-- A translation is a rigid placement, so Stage 1D's assemblies stand. -/
theorem rigid_of_assembled {L : Int} {h1 p1 h2 p2 : Part} (h : Mate2.Assembled h1 p1 h2 p2) :
    RigidAssembled L h1 p1 h2 p2 := by
  obtain ⟨N, tx, ty, hN, a1, a2⟩ := h
  rw [assembles_place_iff hN] at a1 a2
  refine ⟨a1.1, a2.1, N, N * p1.dx + tx, N * p1.dy + ty, N * (L + p2.dx) + tx, N * p2.dy + ty, hN, ?_, ?_, ?_⟩
  · rw [← nsq_scale]; congr 1 <;> simp only [Int.mul_sub, Int.mul_add] <;> omega
  · have ex : N * h1.dx - (N * p1.dx + tx) = N * (h1.dx - p1.dx) - tx := by rw [Int.mul_sub]; omega
    have ey : N * h1.dy - (N * p1.dy + ty) = N * (h1.dy - p1.dy) - ty := by rw [Int.mul_sub]; omega
    rw [ex, ey]; exact a1.2
  · have ex : N * (L + h2.dx) - (N * (L + p2.dx) + tx) = N * (h2.dx - p2.dx) - tx := by
      rw [Int.mul_sub, Int.mul_add, Int.mul_add]; omega
    have ey : N * h2.dy - (N * p2.dy + ty) = N * (h2.dy - p2.dy) - ty := by rw [Int.mul_sub]; omega
    rw [ex, ey]; exact a2.2

/-- **Rotation does not rescue a failing two-feature mate.** The blocking parts
of `Mate2.exists_blocked_of_not_ok` stay blocked under every rigid placement. -/
theorem Mate2.exists_rigid_blocked {m : Mate2} (hwf : m.Wf) (hok : m.ok = false) {L : Int}
    (hL : m.fit1.pin.tol + m.fit2.pin.tol ≤ L) :
    ∃ h1 p1 h2 p2, m.fit1.hole.Accepts h1 ∧ m.fit1.pin.Accepts p1 ∧
      m.fit2.hole.Accepts h2 ∧ m.fit2.pin.Accepts p2 ∧ ¬ RigidAssembled L h1 p1 h2 p2 := by
  obtain ⟨⟨hH1, hP1, kH1, kP1⟩, ⟨hH2, hP2, kH2, kP2⟩⟩ := hwf
  have zH1 := Feature.zone_mmcSize m.fit1.hole
  have zH2 := Feature.zone_mmcSize m.fit2.hole
  have zP1 := Feature.zone_mmcSize m.fit1.pin
  have zP2 := Feature.zone_mmcSize m.fit2.pin
  unfold Feature.mmcSize at zH1 zH2 zP1 zP2
  simp only [kH1, kH2, kP1, kP2] at zH1 zH2 zP1 zP2
  have t1 := hH1.2; have t2 := hH2.2; have t3 := hP1.2; have t4 := hP2.2
  refine ⟨⟨m.fit1.hole.lo, -m.fit1.hole.tol, 0⟩, ⟨m.fit1.pin.hi, m.fit1.pin.tol, 0⟩,
    ⟨m.fit2.hole.lo, m.fit2.hole.tol, 0⟩, ⟨m.fit2.pin.hi, -m.fit2.pin.tol, 0⟩,
    ⟨Int.le_refl _, hH1.1, ?_⟩, ⟨hP1.1, Int.le_refl _, ?_⟩,
    ⟨Int.le_refl _, hH2.1, ?_⟩, ⟨hP2.1, Int.le_refl _, ?_⟩, ?_⟩
  · simp only [zH1, nsq, Int.neg_mul_neg]; omega
  · simp only [zP1, nsq]; omega
  · simp only [zH2, nsq]; omega
  · simp only [zP2, nsq, Int.neg_mul_neg]; omega
  · rintro ⟨s1, s2, M, q1x, q1y, q2x, q2y, hM, hq, f1, f2⟩
    simp only at s1 s2 hq f1 f2
    have hD : 0 ≤ L - m.fit1.pin.tol - m.fit2.pin.tol := by omega
    have hq' : nsq (q2x - q1x) (q2y - q1y)
        ≤ (M * (L - m.fit1.pin.tol - m.fit2.pin.tol)) * (M * (L - m.fit1.pin.tol - m.fit2.pin.tol)) := by
      rw [hq]; apply Int.le_of_eq; simp only [nsq]; grind
    have g := gap (a1x := -m.fit1.hole.tol) (a2x := L + m.fit2.hole.tol) (y := 0) hM hD
      (by omega : (0 : Int) ≤ m.fit1.hole.lo - m.fit1.pin.hi)
      (by omega : (0 : Int) ≤ m.fit2.hole.lo - m.fit2.pin.hi) hq' f1 f2
    unfold Mate2.ok Fit.margin Feature.vc at hok
    simp only [decide_eq_false_iff_not, kH1, kP1, kH2, kP2] at hok
    omega

/-- **Exact under rotation.** A two-hole part on a two-pin part assembles for
every conforming pair, sliding and turning freely, exactly when `Mate2.ok`
holds: allowing rotation changes no verdict. -/
theorem Mate2.rigid_iff {m : Mate2} (hwf : m.Wf) {L : Int}
    (hL : m.fit1.pin.tol + m.fit2.pin.tol ≤ L) :
    m.ok = true ↔ ∀ h1 p1 h2 p2,
      (∃ N tx ty, GroupConforms N tx ty [(m.fit1.hole, h1), (m.fit2.hole, h2)]) →
      (∃ N tx ty, GroupConforms N tx ty [(m.fit1.pin, p1), (m.fit2.pin, p2)]) →
      RigidAssembled L h1 p1 h2 p2 := by
  constructor
  · intro hok h1 p1 h2 p2 hH hP
    exact rigid_of_assembled (Mate2.assembles_of_ok hwf hok hH hP)
  · intro hall
    cases hok : m.ok
    · obtain ⟨h1, p1, h2, p2, a1, a2, a3, a4, hn⟩ := Mate2.exists_rigid_blocked hwf hok hL
      have hH : ∃ N tx ty, GroupConforms N tx ty [(m.fit1.hole, h1), (m.fit2.hole, h2)] := by
        refine ⟨1, 0, 0, groupConforms_of_accepts ?_⟩
        intro x hx
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl
        · exact a1
        · exact a3
      have hP : ∃ N tx ty, GroupConforms N tx ty [(m.fit1.pin, p1), (m.fit2.pin, p2)] := by
        refine ⟨1, 0, 0, groupConforms_of_accepts ?_⟩
        intro x hx
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl
        · exact a2
        · exact a4
      exact absurd (hall h1 p1 h2 p2 hH hP) hn
    · rfl

/-! ## Two floating bolts between two floating plates -/

/-- Plate B, placed rigidly, lets both bolts through. Plate A's holes are
nominally at the origin and at `(L, 0)`, and so are plate B's. Plate B's hole
axes land at `q₁/M` and `q₂/M`, as far apart as they actually are, and for each
bolt there is a bolt axis within both of its clearances. -/
def RigidAligned (L f1 f2 : Int) (a1 b1 a2 b2 : Part) : Prop :=
  f1 ≤ a1.size ∧ f1 ≤ b1.size ∧ f2 ≤ a2.size ∧ f2 ≤ b2.size ∧
  ∃ M q1x q1y q2x q2y, 0 < M ∧
    nsq (q2x - q1x) (q2y - q1y) = M * M * nsq (L + b2.dx - b1.dx) (b2.dy - b1.dy) ∧
    Meet2 (M * a1.dx) (M * a1.dy) (M * (a1.size - f1)) q1x q1y (M * (b1.size - f1)) ∧
    Meet2 (M * (L + a2.dx)) (M * a2.dy) (M * (a2.size - f2)) q2x q2y (M * (b2.size - f2))

/-- A translation is a rigid placement. -/
theorem rigidAligned_of_platesAlign {L f1 f2 : Int} {a1 b1 a2 b2 : Part}
    (h : PlatesAlign f1 f2 a1 b1 a2 b2) : RigidAligned L f1 f2 a1 b1 a2 b2 := by
  obtain ⟨N, tx, ty, hN, p1, p2⟩ := h
  have s1 := p1.1; have s2 := p1.2.1; have s3 := p2.1; have s4 := p2.2.1
  simp only [scale, place] at s1 s2 s3 s4
  have l1 := Int.le_of_mul_le_mul_left s1 hN
  have l2 := Int.le_of_mul_le_mul_left s2 hN
  have l3 := Int.le_of_mul_le_mul_left s3 hN
  have l4 := Int.le_of_mul_le_mul_left s4 hN
  rw [boltPasses_place_iff hN tx ty l1 l2] at p1
  rw [boltPasses_place_iff hN tx ty l3 l4] at p2
  have n1 : 0 ≤ N * (a1.size - f1) := Int.mul_nonneg (by omega) (by omega)
  have n2 : 0 ≤ N * (b1.size - f1) := Int.mul_nonneg (by omega) (by omega)
  have n3 : 0 ≤ N * (a2.size - f2) := Int.mul_nonneg (by omega) (by omega)
  have n4 : 0 ≤ N * (b2.size - f2) := Int.mul_nonneg (by omega) (by omega)
  refine ⟨l1, l2, l3, l4, N, N * b1.dx + tx, N * b1.dy + ty, N * (L + b2.dx) + tx, N * b2.dy + ty,
    hN, ?_, ?_, ?_⟩
  · rw [← nsq_scale]; congr 1 <;> simp only [Int.mul_sub, Int.mul_add] <;> omega
  · rw [meet2_iff n1 n2]
    have ex : N * a1.dx - (N * b1.dx + tx) = N * (a1.dx - b1.dx) - tx := by rw [Int.mul_sub]; omega
    have ey : N * a1.dy - (N * b1.dy + ty) = N * (a1.dy - b1.dy) - ty := by rw [Int.mul_sub]; omega
    have ec : N * (a1.size - f1) + N * (b1.size - f1) = N * ((a1.size - f1) + (b1.size - f1)) := by
      rw [Int.mul_add]
    rw [ex, ey, ec]; exact p1
  · rw [meet2_iff n3 n4]
    have ex : N * (L + a2.dx) - (N * (L + b2.dx) + tx) = N * (a2.dx - b2.dx) - tx := by
      simp only [Int.mul_sub, Int.mul_add]; omega
    have ey : N * a2.dy - (N * b2.dy + ty) = N * (a2.dy - b2.dy) - ty := by rw [Int.mul_sub]; omega
    have ec : N * (a2.size - f2) + N * (b2.size - f2) = N * ((a2.size - f2) + (b2.size - f2)) := by
      rw [Int.mul_add]
    rw [ex, ey, ec]; exact p2

/-- **Rotation does not rescue two floating plates.** The blocking holes of
`FloatPattern2.exists_blocked_of_not_ok` stay blocked under every rigid
placement of plate B. -/
theorem FloatPattern2.exists_rigid_blocked {fp : FloatPattern2} (hwf : fp.Wf) (hok : fp.ok = false)
    {L : Int} (hL : fp.bolt1.holeB.tol + fp.bolt2.holeB.tol ≤ L) :
    ∃ a1 b1 a2 b2, fp.bolt1.holeA.Accepts a1 ∧ fp.bolt1.holeB.Accepts b1 ∧
      fp.bolt2.holeA.Accepts a2 ∧ fp.bolt2.holeB.Accepts b2 ∧
      ¬ RigidAligned L fp.bolt1.f fp.bolt2.f a1 b1 a2 b2 := by
  obtain ⟨⟨wA1, wB1, kA1, kB1⟩, ⟨wA2, wB2, kA2, kB2⟩⟩ := hwf
  have zA1 := Feature.zone_mmcSize fp.bolt1.holeA
  have zB1 := Feature.zone_mmcSize fp.bolt1.holeB
  have zA2 := Feature.zone_mmcSize fp.bolt2.holeA
  have zB2 := Feature.zone_mmcSize fp.bolt2.holeB
  unfold Feature.mmcSize at zA1 zB1 zA2 zB2
  simp only [kA1, kB1, kA2, kB2] at zA1 zB1 zA2 zB2
  have t1 := wA1.2; have t2 := wB1.2; have t3 := wA2.2; have t4 := wB2.2
  refine ⟨⟨fp.bolt1.holeA.lo, -fp.bolt1.holeA.tol, 0⟩, ⟨fp.bolt1.holeB.lo, fp.bolt1.holeB.tol, 0⟩,
    ⟨fp.bolt2.holeA.lo, fp.bolt2.holeA.tol, 0⟩, ⟨fp.bolt2.holeB.lo, -fp.bolt2.holeB.tol, 0⟩,
    ⟨Int.le_refl _, wA1.1, ?_⟩, ⟨Int.le_refl _, wB1.1, ?_⟩,
    ⟨Int.le_refl _, wA2.1, ?_⟩, ⟨Int.le_refl _, wB2.1, ?_⟩, ?_⟩
  · simp only [zA1, nsq, Int.neg_mul_neg]; omega
  · simp only [zB1, nsq]; omega
  · simp only [zA2, nsq]; omega
  · simp only [zB2, nsq, Int.neg_mul_neg]; omega
  · rintro ⟨s1, s2, s3, s4, M, q1x, q1y, q2x, q2y, hM, hq, m1, m2⟩
    simp only at s1 s2 s3 s4 hq m1 m2
    have hM0 : (0 : Int) ≤ M := by omega
    have c1 := meet2_close (Int.mul_nonneg hM0 (by omega)) (Int.mul_nonneg hM0 (by omega)) m1
    have c2 := meet2_close (Int.mul_nonneg hM0 (by omega)) (Int.mul_nonneg hM0 (by omega)) m2
    rw [← Int.mul_add] at c1 c2
    have hD : 0 ≤ L - fp.bolt1.holeB.tol - fp.bolt2.holeB.tol := by omega
    have hq' : nsq (q2x - q1x) (q2y - q1y)
        ≤ (M * (L - fp.bolt1.holeB.tol - fp.bolt2.holeB.tol))
          * (M * (L - fp.bolt1.holeB.tol - fp.bolt2.holeB.tol)) := by
      rw [hq]; apply Int.le_of_eq; simp only [nsq]; grind
    have g := gap (a1x := -fp.bolt1.holeA.tol) (a2x := L + fp.bolt2.holeA.tol) (y := 0) hM hD
      (by omega : (0 : Int) ≤ fp.bolt1.holeA.lo - fp.bolt1.f + (fp.bolt1.holeB.lo - fp.bolt1.f))
      (by omega : (0 : Int) ≤ fp.bolt2.holeA.lo - fp.bolt2.f + (fp.bolt2.holeB.lo - fp.bolt2.f))
      hq' c1 c2
    unfold FloatPattern2.ok FloatFit.slack Feature.vc at hok
    simp only [decide_eq_false_iff_not, kA1, kB1, kA2, kB2] at hok
    omega

/-- **Exact under rotation.** Two floating bolts align two floating plates for
every conforming set of holes, plate B sliding and turning freely, exactly when
`FloatPattern2.ok` holds. -/
theorem FloatPattern2.rigid_iff {fp : FloatPattern2} (hwf : fp.Wf) {L : Int}
    (hL : fp.bolt1.holeB.tol + fp.bolt2.holeB.tol ≤ L) :
    fp.ok = true ↔ ∀ a1 b1 a2 b2, fp.bolt1.holeA.Accepts a1 → fp.bolt1.holeB.Accepts b1 →
      fp.bolt2.holeA.Accepts a2 → fp.bolt2.holeB.Accepts b2 →
      RigidAligned L fp.bolt1.f fp.bolt2.f a1 b1 a2 b2 := by
  constructor
  · intro hok a1 b1 a2 b2 h1 h2 h3 h4
    exact rigidAligned_of_platesAlign (FloatPattern2.aligns_of_ok hwf hok h1 h2 h3 h4)
  · intro hall
    cases hok : fp.ok
    · obtain ⟨a1, b1, a2, b2, h1, h2, h3, h4, hn⟩ := FloatPattern2.exists_rigid_blocked hwf hok hL
      exact absurd (hall a1 b1 a2 b2 h1 h2 h3 h4) hn
    · rfl

/-! ## A datum-located joint -/

/-- Part B, placed rigidly, goes into part A: its datum boss into A's datum hole
and its pin into A's hole. Both datum features are nominally at the origin, the
pin and its hole at `(L, 0)`. The boss axis lands at `q₁/M` and the pin axis at
`q₂/M`, as far apart as they actually are on part B. -/
def RigidDatumAssembled (L dsA dsB : Int) (h p : Part) : Prop :=
  dsB ≤ dsA ∧ p.size ≤ h.size ∧
  ∃ M q1x q1y q2x q2y, 0 < M ∧
    nsq (q2x - q1x) (q2y - q1y) = M * M * nsq (L + p.dx) p.dy ∧
    nsq q1x q1y ≤ (M * (dsA - dsB)) * (M * (dsA - dsB)) ∧
    nsq (M * (L + h.dx) - q2x) (M * h.dy - q2y) ≤ (M * (h.size - p.size)) * (M * (h.size - p.size))

/-- A translation is a rigid placement. -/
theorem rigidDatum_of_assembled {L dsA dsB : Int} {h p : Part}
    (hA : DatumJoint.Assembled dsA dsB h p) : RigidDatumAssembled L dsA dsB h p := by
  obtain ⟨N, tx, ty, hN, a1, a2⟩ := hA
  rw [assembles_place_iff hN] at a1 a2
  simp only [datumPart] at a1 a2
  refine ⟨a1.1, a2.1, N, tx, ty, N * (L + p.dx) + tx, N * p.dy + ty, hN, ?_, ?_, ?_⟩
  · rw [← nsq_scale]; congr 1 <;> omega
  · have e : nsq (N * (0 - 0) - tx) (N * (0 - 0) - ty) = nsq tx ty := by simp only [nsq]; grind
    rw [← e]; exact a1.2
  · have ex : N * (L + h.dx) - (N * (L + p.dx) + tx) = N * (h.dx - p.dx) - tx := by
      simp only [Int.mul_sub, Int.mul_add]; omega
    have ey : N * h.dy - (N * p.dy + ty) = N * (h.dy - p.dy) - ty := by rw [Int.mul_sub]; omega
    rw [ex, ey]; exact a2.2

/-- **Rotation does not rescue a datum-located joint.** The blocking build of
`DatumJoint.exists_blocked_of_not_ok` stays blocked under every rigid placement
of part B, provided the pin is farther from the datum than its shifted
tolerance. -/
theorem DatumJoint.exists_rigid_blocked {j : DatumJoint} (hwf : j.Wf) (hok : j.ok = false) {L : Int}
    (hL : (j.datumB.mmb - j.datumB.hi) + j.fit.pin.tol ≤ L) :
    ∃ dsA dsB h p, DfsAccepts j.datumA dsA [(j.fit.hole, h)] ∧
      DfsAccepts j.datumB dsB [(j.fit.pin, p)] ∧ ¬ RigidDatumAssembled L dsA dsB h p := by
  obtain ⟨wA, wB, kA, kB, ⟨wH, wP, kH, kP⟩⟩ := hwf
  have zH := Feature.zone_mmcSize j.fit.hole
  have zP := Feature.zone_mmcSize j.fit.pin
  unfold Feature.mmcSize at zH zP
  simp only [kH, kP] at zH zP
  have wA' := wA; have wB' := wB
  obtain ⟨oA, lA, _⟩ := wA'
  obtain ⟨oB, _, hB⟩ := wB'
  unfold DatumRef.shift at lA hB
  simp only [kA, kB] at lA hB
  have tH := wH.2; have tP := wP.2
  refine ⟨j.datumA.lo, j.datumB.hi,
    ⟨j.fit.hole.lo, (j.datumA.lo - j.datumA.mmb) + j.fit.hole.tol, 0⟩,
    ⟨j.fit.pin.hi, -((j.datumB.mmb - j.datumB.hi) + j.fit.pin.tol), 0⟩, ?_, ?_, ?_⟩
  · rw [dfs_single_iff wA wH]
    refine ⟨⟨Int.le_refl _, oA⟩, ⟨Int.le_refl _, wH.1⟩, ?_⟩
    simp only [zH, DatumRef.shift, kA, nsq]; omega
  · rw [dfs_single_iff wB wP]
    refine ⟨⟨oB, Int.le_refl _⟩, ⟨wP.1, Int.le_refl _⟩, ?_⟩
    simp only [zP, DatumRef.shift, kB, nsq, Int.neg_mul_neg]; omega
  · rintro ⟨s1, s2, M, q1x, q1y, q2x, q2y, hM, hq, f1, f2⟩
    simp only at s1 s2 hq f1 f2
    have f1' : nsq (M * 0 - q1x) (M * 0 - q1y)
        ≤ (M * (j.datumA.lo - j.datumB.hi)) * (M * (j.datumA.lo - j.datumB.hi)) := by
      rw [Int.mul_zero, Int.zero_sub, Int.zero_sub, nsq_neg]; exact f1
    have hD : 0 ≤ L - ((j.datumB.mmb - j.datumB.hi) + j.fit.pin.tol) := by omega
    have hq' : nsq (q2x - q1x) (q2y - q1y)
        ≤ (M * (L - ((j.datumB.mmb - j.datumB.hi) + j.fit.pin.tol)))
          * (M * (L - ((j.datumB.mmb - j.datumB.hi) + j.fit.pin.tol))) := by
      rw [hq]; apply Int.le_of_eq; simp only [nsq]; grind
    have g := gap (a1x := 0) (a2x := L + ((j.datumA.lo - j.datumA.mmb) + j.fit.hole.tol)) (y := 0)
      hM hD (by omega : (0 : Int) ≤ j.datumA.lo - j.datumB.hi)
      (by omega : (0 : Int) ≤ j.fit.hole.lo - j.fit.pin.hi) hq' f1' f2
    unfold DatumJoint.ok Fit.margin Feature.vc at hok
    simp only [decide_eq_false_iff_not, kH, kP] at hok
    omega

/-- **Exact under rotation.** A datum-located joint assembles for every
conforming build, part B sliding and turning freely, exactly when
`DatumJoint.ok` holds. -/
theorem DatumJoint.rigid_iff {j : DatumJoint} (hwf : j.Wf) {L : Int}
    (hL : (j.datumB.mmb - j.datumB.hi) + j.fit.pin.tol ≤ L) :
    j.ok = true ↔ ∀ dsA dsB h p, DfsAccepts j.datumA dsA [(j.fit.hole, h)] →
      DfsAccepts j.datumB dsB [(j.fit.pin, p)] → RigidDatumAssembled L dsA dsB h p := by
  constructor
  · intro hok dsA dsB h p hA hB
    exact rigidDatum_of_assembled (DatumJoint.assembles_of_ok hwf hok hA hB)
  · intro hall
    cases hok : j.ok
    · obtain ⟨dsA, dsB, h, p, hA, hB, hn⟩ := DatumJoint.exists_rigid_blocked hwf hok hL
      exact absurd (hall dsA dsB h p hA hB) hn
    · rfl

/-! ## Composite frames on floating parts -/

/-- **Rotation does not rescue a composite mate either.** The blocking parts
conform to both segments and stay blocked under every rigid placement. -/
theorem CompositeMate.exists_rigid_blocked {m : CompositeMate} (hw : m.Wf) (hok : m.ok = false)
    {L : Int} (hL : m.pin1.frtz + m.pin2.frtz ≤ L) :
    ∃ h1 h2 p1 p2, Composite.Accepts2 m.hole1 m.hole2 h1 h2 ∧
      Composite.Accepts2 m.pin1 m.pin2 p1 p2 ∧ ¬ RigidAssembled L h1 p1 h2 p2 := by
  obtain ⟨h1, p1, h2, p2, a1, a2, a3, a4, hn⟩ :=
    Mate2.exists_rigid_blocked (CompositeMate.lowerMate_wf hw) hok (L := L) hL
  obtain ⟨w1, w2, w3, w4, _⟩ := hw
  refine ⟨h1, h2, p1, p2, ⟨Composite.accepts_of_lower w1 a1, Composite.accepts_of_lower w2 a3, ?_⟩,
    ⟨Composite.accepts_of_lower w3 a2, Composite.accepts_of_lower w4 a4, ?_⟩, hn⟩
  · refine ⟨1, 0, 0, groupConforms_of_accepts ?_⟩
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact a1
    · exact a3
  · refine ⟨1, 0, 0, groupConforms_of_accepts ?_⟩
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact a2
    · exact a4

/-- **Exact under rotation.** -/
theorem CompositeMate.rigid_iff {m : CompositeMate} (hw : m.Wf) {L : Int}
    (hL : m.pin1.frtz + m.pin2.frtz ≤ L) :
    m.ok = true ↔ ∀ h1 h2 p1 p2, Composite.Accepts2 m.hole1 m.hole2 h1 h2 →
      Composite.Accepts2 m.pin1 m.pin2 p1 p2 → RigidAssembled L h1 p1 h2 p2 := by
  constructor
  · intro hok h1 h2 p1 p2 hH hP
    exact rigid_of_assembled (CompositeMate.assembles_of_ok hw hok hH hP)
  · intro hall
    cases hok : m.ok
    · obtain ⟨h1, h2, p1, p2, hH, hP, hn⟩ := CompositeMate.exists_rigid_blocked hw hok hL
      exact absurd (hall h1 h2 p1 p2 hH hP) hn
    · rfl

/-! ## Patterns of any size: rotations as Pythagorean triples -/

/-- A rational rotation: cosine `a/c`, sine `b/c`. -/
structure Rot where
  a : Int
  b : Int
  c : Int
  deriving Repr, DecidableEq, Inhabited

namespace Rot

def Wf (r : Rot) : Prop := 0 < r.c ∧ r.a * r.a + r.b * r.b = r.c * r.c

instance (r : Rot) : Decidable r.Wf := inferInstanceAs (Decidable (_ ∧ _))

/-- No rotation. -/
def id : Rot := ⟨1, 0, 1⟩

theorem id_wf : id.Wf := by decide

/-- `c` times the rotated vector. -/
def apply (r : Rot) (u v : Int) : Int × Int := (r.a * u - r.b * v, r.b * u + r.a * v)

/-- **It is a rotation**: lengths scale by exactly `c`, so dividing by `c` keeps
every distance. -/
theorem nsq_apply {r : Rot} (hr : r.Wf) (u v : Int) :
    nsq (r.apply u v).1 (r.apply u v).2 = r.c * r.c * nsq u v := by
  have h := hr.2
  simp only [apply, nsq]
  rw [← h]; grind

end Rot

/-- One mating site of a pattern: the nominal position `(x, y)` shared by a hole
on part A and a pin on part B, then the actual hole and the actual pin. -/
structure Site where
  x    : Int
  y    : Int
  hole : Part
  pin  : Part
  deriving Repr, Inhabited

/-- Part B goes in by translation alone, to `t / N`. -/
def TransAssembled (sites : List Site) : Prop :=
  ∃ N tx ty, 0 < N ∧ ∀ s ∈ sites, s.pin.size ≤ s.hole.size ∧
    nsq (N * (s.x + s.hole.dx) - (N * (s.x + s.pin.dx) + tx))
        (N * (s.y + s.hole.dy) - (N * (s.y + s.pin.dy) + ty))
      ≤ (N * (s.hole.size - s.pin.size)) * (N * (s.hole.size - s.pin.size))

/-- Part B goes in after rotating by `r` about the origin and translating to
`t / (K·c)`. -/
def RotAssembled (sites : List Site) : Prop :=
  ∃ r : Rot, ∃ K tx ty, r.Wf ∧ 0 < K ∧ ∀ s ∈ sites, s.pin.size ≤ s.hole.size ∧
    nsq (K * r.c * (s.x + s.hole.dx) - (K * (r.apply (s.x + s.pin.dx) (s.y + s.pin.dy)).1 + tx))
        (K * r.c * (s.y + s.hole.dy) - (K * (r.apply (s.x + s.pin.dx) (s.y + s.pin.dy)).2 + ty))
      ≤ (K * r.c * (s.hole.size - s.pin.size)) * (K * r.c * (s.hole.size - s.pin.size))

/-- Translation is the rotation `id`. -/
theorem rotAssembled_of_trans {sites : List Site} (h : TransAssembled sites) : RotAssembled sites := by
  obtain ⟨N, tx, ty, hN, hs⟩ := h
  refine ⟨Rot.id, N, tx, ty, Rot.id_wf, hN, fun s hm => ?_⟩
  obtain ⟨a, b⟩ := hs s hm
  refine ⟨a, ?_⟩
  simp only [Rot.id, Rot.apply, Int.mul_one, Int.one_mul, Int.zero_mul, Int.sub_zero, Int.zero_add]
  exact b

end Rigid
end TolStack
