/-
# TolStack.Float

Stage 1D, part 1: parts that float relative to each other.

`TolStack.Position` checks one pin against one hole with both parts held at
true position. Real joints are looser than that. A bolt is free to sit anywhere
in its holes, and a plate held only by its bolts is free to slide until the
bolts bind. The design question becomes existential: **is there a placement**
that makes everything fit?

## The one geometric fact

Every result in this file rests on `meet2`: two closed disks with integer
centres `d₁, d₂` and radii `c₁, c₂ ≥ 0` share a point exactly when
`‖d₁ − d₂‖ ≤ c₁ + c₂`. The shared point is in general not an integer point, so
placements are rational: a placement is written `t / N` with `N > 0`, and every
coordinate of the scene is multiplied by `N` instead of dividing `t`. The
witness `t = c₂·d₁ + c₁·d₂` over `N = c₁ + c₂` is the point on the segment
between the centres that divides it in the ratio of the radii. Everything stays
in `Int`, there are no square roots, and `meet2` is proved in both directions.

## Results

* `FloatFit.passes_iff_ok`: **exact single floating fastener.** A bolt through
  clearance holes in two located plates passes for every conforming pair of
  holes iff `f ≤` both least hole sizes and
  `(VC_A − F) + (VC_B − F) ≥ 0`. The textbook per-hole rule (each VC clears
  `F`) is sufficient; the two holes may trade margin.
* `GroupConforms`, `lower2_iff`: a pattern located only to itself (the lower
  segment of a composite callout, which may translate as a group) and the fact
  that for two features this is exactly a spacing tolerance
  `‖p₁ − p₂‖ ≤ z₁ + z₂`.
* `pattern_assembles_of_group`: two mating patterns, each located only to
  itself, assemble at an explicit rational placement whenever every pin/hole
  pair passes the virtual-condition check. Any number of features.
* `Mate2.assembles_iff_ok`: **exact for two-feature patterns**: two pins
  into two holes with both parts floating assemble for every conforming pair of
  parts iff each pin clears its hole in size and the two VC margins **sum** to
  at least zero. One pair may run a negative margin if the other covers it.
* `FloatPattern2.aligns_iff_ok`: the same for two bolts through two floating
  plates, four holes trading margin.

Placements are translations. Rotation of one part relative to the other is not
modelled; the witnesses for the "only if" directions put every displacement
along the line through the two features, which a rotation cannot correct, but
that remark is not a Lean theorem.
-/
import TolStack.Position

namespace TolStack
namespace Float

open Position

/-! ## Two disks -/

theorem nsq_scale (N a b : Int) : nsq (N * a) (N * b) = N * N * nsq a b := by
  unfold nsq; grind

theorem nsq_neg (a b : Int) : nsq (-a) (-b) = nsq a b := by
  unfold nsq; grind

theorem nsq_sub_comm (a b c d : Int) : nsq (a - b) (c - d) = nsq (b - a) (d - c) := by
  unfold nsq; grind

/-- A vector of squared length at most zero is zero. -/
theorem eq_zero_of_nsq_le_zero {x y : Int} (h : nsq x y ≤ 0) : x = 0 ∧ y = 0 := by
  have hx := sq_nonneg x
  have hy := sq_nonneg y
  unfold nsq at h
  have hx0 := abs_le_of_sq_le (Int.le_refl 0) (show x * x ≤ 0 * 0 by omega)
  have hy0 := abs_le_of_sq_le (Int.le_refl 0) (show y * y ≤ 0 * 0 by omega)
  omega

/-- Cancel a positive square factor from both sides. -/
theorem le_of_scaled {N X Y : Int} (hN : 0 < N) (h : N * N * X ≤ N * N * Y) : X ≤ Y :=
  Int.le_of_mul_le_mul_left h (Int.mul_pos hN hN)

/-- The disks `‖N·d₁ − t‖ ≤ N·c₁` and `‖N·d₂ − t‖ ≤ N·c₂` share the rational point
`t / N`. -/
def Meet2 (d1x d1y c1 d2x d2y c2 : Int) : Prop :=
  ∃ N tx ty, 0 < N ∧
    nsq (N * d1x - tx) (N * d1y - ty) ≤ (N * c1) * (N * c1) ∧
    nsq (N * d2x - tx) (N * d2y - ty) ≤ (N * c2) * (N * c2)

/-- Centres of two disks that share a point are no further apart than the sum
of the radii. -/
theorem meet2_close {d1x d1y c1 d2x d2y c2 : Int} (h1 : 0 ≤ c1) (h2 : 0 ≤ c2)
    (h : Meet2 d1x d1y c1 d2x d2y c2) :
    nsq (d1x - d2x) (d1y - d2y) ≤ (c1 + c2) * (c1 + c2) := by
  obtain ⟨N, tx, ty, hN, ha, hb⟩ := h
  have tri := nsq_sub_le (Int.mul_nonneg (by omega) h1) (Int.mul_nonneg (by omega) h2) ha hb
  have ex : N * d1x - tx - (N * d2x - tx) = N * (d1x - d2x) := by grind
  have ey : N * d1y - ty - (N * d2y - ty) = N * (d1y - d2y) := by grind
  have es : N * c1 + N * c2 = N * (c1 + c2) := by grind
  rw [ex, ey, es, nsq_scale] at tri
  have e2 : N * (c1 + c2) * (N * (c1 + c2)) = N * N * ((c1 + c2) * (c1 + c2)) := by grind
  rw [e2] at tri
  exact le_of_scaled hN tri

/-- Conversely, if the centres are close enough, the explicit point
`(c₂·d₁ + c₁·d₂) / (c₁ + c₂)` lies in both disks. -/
theorem meet2_of_close {d1x d1y c1 d2x d2y c2 : Int} (h1 : 0 ≤ c1) (h2 : 0 ≤ c2)
    (h : nsq (d1x - d2x) (d1y - d2y) ≤ (c1 + c2) * (c1 + c2)) :
    Meet2 d1x d1y c1 d2x d2y c2 := by
  rcases Int.lt_or_eq_of_le (Int.add_nonneg h1 h2) with hpos | hzero
  · refine ⟨c1 + c2, c2 * d1x + c1 * d2x, c2 * d1y + c1 * d2y, hpos, ?_, ?_⟩
    · have ex : (c1 + c2) * d1x - (c2 * d1x + c1 * d2x) = c1 * (d1x - d2x) := by grind
      have ey : (c1 + c2) * d1y - (c2 * d1y + c1 * d2y) = c1 * (d1y - d2y) := by grind
      rw [ex, ey, nsq_scale]
      have := Int.mul_le_mul_of_nonneg_left h (Int.mul_nonneg h1 h1)
      have e : (c1 + c2) * c1 * ((c1 + c2) * c1) = c1 * c1 * ((c1 + c2) * (c1 + c2)) := by grind
      rw [e]; exact this
    · have ex : (c1 + c2) * d2x - (c2 * d1x + c1 * d2x) = c2 * (d2x - d1x) := by grind
      have ey : (c1 + c2) * d2y - (c2 * d1y + c1 * d2y) = c2 * (d2y - d1y) := by grind
      rw [ex, ey, nsq_scale, nsq_sub_comm]
      have := Int.mul_le_mul_of_nonneg_left h (Int.mul_nonneg h2 h2)
      have e : (c1 + c2) * c2 * ((c1 + c2) * c2) = c2 * c2 * ((c1 + c2) * (c1 + c2)) := by grind
      rw [e]; exact this
  · have hc1 : c1 = 0 := by omega
    have hc2 : c2 = 0 := by omega
    subst hc1; subst hc2
    obtain ⟨hx, hy⟩ := eq_zero_of_nsq_le_zero (show nsq (d1x - d2x) (d1y - d2y) ≤ 0 by simpa using h)
    have ex : d2x = d1x := by omega
    have ey : d2y = d1y := by omega
    subst ex; subst ey
    refine ⟨1, d2x, d2y, by decide, ?_, ?_⟩ <;> simp [nsq]

/-- **Two disks meet iff their centres are within the sum of the radii.** -/
theorem meet2_iff {d1x d1y c1 d2x d2y c2 : Int} (h1 : 0 ≤ c1) (h2 : 0 ≤ c2) :
    Meet2 d1x d1y c1 d2x d2y c2 ↔ nsq (d1x - d2x) (d1y - d2y) ≤ (c1 + c2) * (c1 + c2) :=
  ⟨meet2_close h1 h2, meet2_of_close h1 h2⟩

/-! ## Scaled scenes

A rational placement `t / N` of a part is handled by scaling every length by
`N`. `scale N h` is a part with every length multiplied by `N`; `place N t p`
is the same, then translated by the integer `t`. -/

def scale (N : Int) (p : Part) : Part := ⟨N * p.size, N * p.dx, N * p.dy⟩

def place (N tx ty : Int) (p : Part) : Part := ⟨N * p.size, N * p.dx + tx, N * p.dy + ty⟩

theorem scale_one (p : Part) : scale 1 p = p := by
  cases p; simp [scale]

/-- Scaling a whole scene by `N > 0` does not change whether a pin fits a hole. -/
theorem assembles_scale_iff {N : Int} (hN : 0 < N) (h p : Part) :
    Assembles (scale N h) (scale N p) ↔ Assembles h p := by
  unfold Assembles scale
  simp only
  have ex : N * h.dx - N * p.dx = N * (h.dx - p.dx) := by grind
  have ey : N * h.dy - N * p.dy = N * (h.dy - p.dy) := by grind
  have es : N * h.size - N * p.size = N * (h.size - p.size) := by grind
  rw [ex, ey, es, nsq_scale]
  have e2 : N * (h.size - p.size) * (N * (h.size - p.size))
      = N * N * ((h.size - p.size) * (h.size - p.size)) := by grind
  rw [e2]
  constructor
  · rintro ⟨a, b⟩
    exact ⟨Int.le_of_mul_le_mul_left a hN, le_of_scaled hN b⟩
  · rintro ⟨a, b⟩
    exact ⟨Int.mul_le_mul_of_nonneg_left a (by omega),
      Int.mul_le_mul_of_nonneg_left b (Int.le_of_lt (Int.mul_pos hN hN))⟩

/-- A pin placed at `t / N` fits a hole, in the scaled scene, iff the scaled
offset difference lies in the disk of radius `N·(h − p)`. -/
theorem assembles_place_iff {N : Int} (hN : 0 < N) (tx ty : Int) (h p : Part) :
    Assembles (scale N h) (place N tx ty p) ↔
      p.size ≤ h.size ∧
      nsq (N * (h.dx - p.dx) - tx) (N * (h.dy - p.dy) - ty)
        ≤ (N * (h.size - p.size)) * (N * (h.size - p.size)) := by
  unfold Assembles scale place
  simp only
  have ex : N * h.dx - (N * p.dx + tx) = N * (h.dx - p.dx) - tx := by grind
  have ey : N * h.dy - (N * p.dy + ty) = N * (h.dy - p.dy) - ty := by grind
  have es : N * h.size - N * p.size = N * (h.size - p.size) := by grind
  rw [ex, ey, es]
  constructor
  · rintro ⟨a, b⟩; exact ⟨Int.le_of_mul_le_mul_left a hN, b⟩
  · rintro ⟨a, b⟩; exact ⟨Int.mul_le_mul_of_nonneg_left a (by omega), b⟩

/-! ## One floating fastener through two located plates -/

/-- A fastener of size `f`, placed anywhere (rationally), passes through hole
`a` in plate A and hole `b` in plate B, the plates being at their true
positions. With diametral offsets the fastener axis must be within `a − f` of
hole A's axis and within `b − f` of hole B's. -/
def BoltPasses (f : Int) (a b : Part) : Prop :=
  f ≤ a.size ∧ f ≤ b.size ∧ Meet2 a.dx a.dy (a.size - f) b.dx b.dy (b.size - f)

/-- The fastener passes iff the two hole axes are within the sum of the two
clearances. -/
theorem boltPasses_iff {f : Int} {a b : Part} (ha : f ≤ a.size) (hb : f ≤ b.size) :
    BoltPasses f a b ↔
      nsq (a.dx - b.dx) (a.dy - b.dy) ≤ ((a.size - f) + (b.size - f)) * ((a.size - f) + (b.size - f)) := by
  unfold BoltPasses
  rw [meet2_iff (by omega) (by omega)]
  exact ⟨fun h => h.2.2, fun h => ⟨ha, hb, h⟩⟩

/-- A floating-fastener design: a fastener no larger than `f` through a clearance
hole in each of two plates located to a common datum reference frame. -/
structure FloatFit where
  name  : String := ""
  holeA : Feature
  holeB : Feature
  /-- Largest fastener size (µm). -/
  f     : Int
  deriving Repr, Inhabited

namespace FloatFit

def Wf (ff : FloatFit) : Prop :=
  ff.holeA.Wf ∧ ff.holeB.Wf ∧ ff.holeA.kind = .hole ∧ ff.holeB.kind = .hole

instance (ff : FloatFit) : Decidable ff.Wf := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- Combined slack in µm: how far the two virtual conditions together clear
the fastener. -/
def slack (ff : FloatFit) : Int := (ff.holeA.vc - ff.f) + (ff.holeB.vc - ff.f)

/-- Exact design check for one floating fastener. -/
def ok (ff : FloatFit) : Bool :=
  decide (ff.f ≤ ff.holeA.lo ∧ ff.f ≤ ff.holeB.lo ∧ 0 ≤ ff.slack)

/-- The textbook per-hole rule: each hole's virtual condition clears the
fastener on its own. -/
def okPerHole (ff : FloatFit) : Bool := decide (ff.f ≤ ff.holeA.vc ∧ ff.f ≤ ff.holeB.vc)

/-- The per-hole rule is sufficient for the exact check. -/
theorem ok_of_okPerHole {ff : FloatFit} (hwf : ff.Wf) (h : ff.okPerHole = true) : ff.ok = true := by
  obtain ⟨hA, hB, kA, kB⟩ := hwf
  unfold okPerHole ok slack Feature.vc at *
  simp only [decide_eq_true_eq, kA, kB] at *
  have := hA.2; have := hB.2
  omega

/-- **No false pass.** If the exact check passes, every fastener in the size band
passes through every conforming pair of holes. -/
theorem passes_of_ok {ff : FloatFit} (hwf : ff.Wf) (hok : ff.ok = true)
    {a b : Part} (ha : ff.holeA.Accepts a) (hb : ff.holeB.Accepts b) {fs : Int} (hfs : fs ≤ ff.f) :
    BoltPasses fs a b := by
  obtain ⟨hwA, hwB, kA, kB⟩ := hwf
  unfold ok slack Feature.vc at hok
  simp only [decide_eq_true_eq, kA, kB] at hok
  obtain ⟨ha1, ha2, ha3⟩ := ha
  obtain ⟨hb1, hb2, hb3⟩ := hb
  have zA := Feature.zone_nonneg hwA ha1 ha2
  have zB := Feature.zone_nonneg hwB hb1 hb2
  have bA := Feature.hole_zone_le kA ha1
  have bB := Feature.hole_zone_le kB hb1
  rw [boltPasses_iff (by omega) (by omega)]
  have tri := nsq_sub_le zA zB ha3 hb3
  have hsum : ff.holeA.zone a.size + ff.holeB.zone b.size ≤ (a.size - fs) + (b.size - fs) := by
    omega
  have := sq_le_sq (Int.add_nonneg zA zB) hsum
  omega

/-- **No false fail.** If the exact check fails, there are conforming holes the
largest fastener cannot pass through, wherever it is put. -/
theorem exists_blocked_of_not_ok {ff : FloatFit} (hwf : ff.Wf) (hok : ff.ok = false) :
    ∃ a b, ff.holeA.Accepts a ∧ ff.holeB.Accepts b ∧ ¬ BoltPasses ff.f a b := by
  obtain ⟨hwA, hwB, kA, kB⟩ := hwf
  have zA := Feature.zone_mmcSize ff.holeA
  have zB := Feature.zone_mmcSize ff.holeB
  unfold Feature.mmcSize at zA zB
  simp only [kA, kB] at zA zB
  have tA := hwA.2; have tB := hwB.2
  refine ⟨⟨ff.holeA.lo, -ff.holeA.tol, 0⟩, ⟨ff.holeB.lo, ff.holeB.tol, 0⟩,
    ⟨Int.le_refl _, hwA.1, ?_⟩, ⟨Int.le_refl _, hwB.1, ?_⟩, ?_⟩
  · simp only [zA, nsq, Int.neg_mul_neg]; omega
  · simp only [zB, nsq]; omega
  · intro hp
    obtain ⟨hfa, hfb, hm⟩ := hp
    simp only at hfa hfb
    have hc := meet2_close (by simp only; omega) (by simp only; omega) hm
    unfold ok slack Feature.vc at hok
    simp only [decide_eq_false_iff_not, kA, kB] at hok
    simp only [nsq] at hc
    have hlt : (ff.holeA.lo - ff.f) + (ff.holeB.lo - ff.f) < ff.holeA.tol + ff.holeB.tol := by
      omega
    have := sq_lt_sq (by omega) hlt
    have e : (-ff.holeA.tol - ff.holeB.tol) * (-ff.holeA.tol - ff.holeB.tol)
        = (ff.holeA.tol + ff.holeB.tol) * (ff.holeA.tol + ff.holeB.tol) := by grind
    omega

/-- The exact check decides the universal property. -/
theorem passes_iff_ok {ff : FloatFit} (hwf : ff.Wf) :
    ff.ok = true ↔ ∀ a b, ff.holeA.Accepts a → ff.holeB.Accepts b → BoltPasses ff.f a b := by
  constructor
  · intro hok a b ha hb; exact passes_of_ok hwf hok ha hb (Int.le_refl _)
  · intro hall
    cases hok : ff.ok
    · obtain ⟨a, b, ha, hb, hn⟩ := exists_blocked_of_not_ok hwf hok
      exact absurd (hall a b ha hb) hn
    · rfl

end FloatFit

/-! ## Patterns located only to themselves

The lower segment of a composite position callout, and any pattern whose part
is held only by the pattern itself, locates the features relative to each
other: the whole set of zones may translate as a group. With diametral offsets
`p.dx, p.dy` from each feature's true position, a group translation `t / N`
conforms when every `‖N·p − t‖ ≤ N·zone`. -/

/-- Pattern `fp` conforms to its zones after the group translation `t / N`. -/
def GroupConforms (N tx ty : Int) (fp : List (Feature × Part)) : Prop :=
  0 < N ∧ ∀ x ∈ fp, x.1.lo ≤ x.2.size ∧ x.2.size ≤ x.1.hi ∧
    nsq (N * x.2.dx - tx) (N * x.2.dy - ty) ≤ (N * x.1.zone x.2.size) * (N * x.1.zone x.2.size)

/-- Parts that conform at true position also conform as a group (no shift). -/
theorem groupConforms_of_accepts {fp : List (Feature × Part)}
    (h : ∀ x ∈ fp, x.1.Accepts x.2) : GroupConforms 1 0 0 fp := by
  refine ⟨by decide, fun x hx => ?_⟩
  obtain ⟨a, b, c⟩ := h x hx
  refine ⟨a, b, ?_⟩
  simpa using c

/-- **For two features, a group tolerance is exactly a spacing tolerance.** -/
theorem lower2_iff {f1 f2 : Feature} (hw1 : f1.Wf) (hw2 : f2.Wf) {p1 p2 : Part} :
    (∃ N tx ty, GroupConforms N tx ty [(f1, p1), (f2, p2)]) ↔
      (f1.lo ≤ p1.size ∧ p1.size ≤ f1.hi) ∧ (f2.lo ≤ p2.size ∧ p2.size ≤ f2.hi) ∧
      nsq (p1.dx - p2.dx) (p1.dy - p2.dy)
        ≤ (f1.zone p1.size + f2.zone p2.size) * (f1.zone p1.size + f2.zone p2.size) := by
  constructor
  · rintro ⟨N, tx, ty, hN, hall⟩
    obtain ⟨a1, b1, c1⟩ := hall (f1, p1) (by simp)
    obtain ⟨a2, b2, c2⟩ := hall (f2, p2) (by simp)
    refine ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ?_⟩
    exact meet2_close (Feature.zone_nonneg hw1 a1 b1) (Feature.zone_nonneg hw2 a2 b2)
      ⟨N, tx, ty, hN, c1, c2⟩
  · rintro ⟨⟨a1, b1⟩, ⟨a2, b2⟩, h⟩
    obtain ⟨N, tx, ty, hN, c1, c2⟩ :=
      meet2_of_close (Feature.zone_nonneg hw1 a1 b1) (Feature.zone_nonneg hw2 a2 b2) h
    refine ⟨N, tx, ty, hN, fun x hx => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨a1, b1, c1⟩
    · exact ⟨a2, b2, c2⟩

/-- Spacing of two features in a group, for use without the full iff. -/
theorem group_spacing {f1 f2 : Feature} (hw1 : f1.Wf) (hw2 : f2.Wf) {p1 p2 : Part}
    {fp : List (Feature × Part)} (h1 : (f1, p1) ∈ fp) (h2 : (f2, p2) ∈ fp)
    {N tx ty : Int} (hg : GroupConforms N tx ty fp) :
    nsq (p1.dx - p2.dx) (p1.dy - p2.dy)
      ≤ (f1.zone p1.size + f2.zone p2.size) * (f1.zone p1.size + f2.zone p2.size) := by
  obtain ⟨hN, hall⟩ := hg
  obtain ⟨a1, b1, c1⟩ := hall _ h1
  obtain ⟨a2, b2, c2⟩ := hall _ h2
  exact meet2_close (Feature.zone_nonneg hw1 a1 b1) (Feature.zone_nonneg hw2 a2 b2)
    ⟨N, tx, ty, hN, c1, c2⟩

/-! ## Mating patterns that float -/

/-- Hole parts and pin parts of a list of fits, paired with their features. -/
def holesOf (fits : List (Fit × Part × Part)) : List (Feature × Part) :=
  fits.map fun x => (x.1.hole, x.2.1)

def pinsOf (fits : List (Fit × Part × Part)) : List (Feature × Part) :=
  fits.map fun x => (x.1.pin, x.2.2)

/-- One pair, in a scene where the hole pattern is shifted by `t₁/N₁` and the pin
pattern by `t₂/N₂`. Placing the pin part at `(N₂·t₁ − N₁·t₂) / (N₁·N₂)` lines the
two group frames up. -/
theorem pair_assembles_of_group {fit : Fit} (hwf : fit.Wf) (hok : fit.ok = true)
    {h p : Part} {N1 t1x t1y N2 t2x t2y : Int} (hN1 : 0 < N1) (hN2 : 0 < N2)
    (hh1 : fit.hole.lo ≤ h.size) (hh2 : h.size ≤ fit.hole.hi)
    (hh3 : nsq (N1 * h.dx - t1x) (N1 * h.dy - t1y)
      ≤ (N1 * fit.hole.zone h.size) * (N1 * fit.hole.zone h.size))
    (hp1 : fit.pin.lo ≤ p.size) (hp2 : p.size ≤ fit.pin.hi)
    (hp3 : nsq (N2 * p.dx - t2x) (N2 * p.dy - t2y)
      ≤ (N2 * fit.pin.zone p.size) * (N2 * fit.pin.zone p.size)) :
    Assembles (scale (N1 * N2) h) (place (N1 * N2) (N2 * t1x - N1 * t2x) (N2 * t1y - N1 * t2y) p) := by
  obtain ⟨hwH, hwP, hkH, hkP⟩ := hwf
  unfold Fit.ok Feature.vc at hok
  simp only [decide_eq_true_eq, hkH, hkP] at hok
  have zH := Feature.zone_nonneg hwH hh1 hh2
  have zP := Feature.zone_nonneg hwP hp1 hp2
  have bH := Feature.hole_zone_le hkH hh1
  have bP := Feature.pin_zone_le hkP hp2
  have tH := hwH.2; have tP := hwP.2
  have hN := Int.mul_pos hN1 hN2
  rw [assembles_place_iff hN]
  refine ⟨by omega, ?_⟩
  -- Scale the hole inequality by N₂ and the pin inequality by N₁.
  have sH : nsq (N2 * (N1 * h.dx - t1x)) (N2 * (N1 * h.dy - t1y))
      ≤ (N1 * N2 * fit.hole.zone h.size) * (N1 * N2 * fit.hole.zone h.size) := by
    rw [nsq_scale]
    have := Int.mul_le_mul_of_nonneg_left hh3 (Int.mul_nonneg (Int.le_of_lt hN2) (Int.le_of_lt hN2))
    have e : N1 * N2 * fit.hole.zone h.size * (N1 * N2 * fit.hole.zone h.size)
        = N2 * N2 * (N1 * fit.hole.zone h.size * (N1 * fit.hole.zone h.size)) := by grind
    rw [e]; exact this
  have sP : nsq (N1 * (N2 * p.dx - t2x)) (N1 * (N2 * p.dy - t2y))
      ≤ (N1 * N2 * fit.pin.zone p.size) * (N1 * N2 * fit.pin.zone p.size) := by
    rw [nsq_scale]
    have := Int.mul_le_mul_of_nonneg_left hp3 (Int.mul_nonneg (Int.le_of_lt hN1) (Int.le_of_lt hN1))
    have e : N1 * N2 * fit.pin.zone p.size * (N1 * N2 * fit.pin.zone p.size)
        = N1 * N1 * (N2 * fit.pin.zone p.size * (N2 * fit.pin.zone p.size)) := by grind
    rw [e]; exact this
  have tri := nsq_sub_le (Int.mul_nonneg (Int.le_of_lt hN) zH) (Int.mul_nonneg (Int.le_of_lt hN) zP) sH sP
  have ex : N2 * (N1 * h.dx - t1x) - N1 * (N2 * p.dx - t2x)
      = N1 * N2 * (h.dx - p.dx) - (N2 * t1x - N1 * t2x) := by grind
  have ey : N2 * (N1 * h.dy - t1y) - N1 * (N2 * p.dy - t2y)
      = N1 * N2 * (h.dy - p.dy) - (N2 * t1y - N1 * t2y) := by grind
  rw [ex, ey] at tri
  have hsum : fit.hole.zone h.size + fit.pin.zone p.size ≤ h.size - p.size := by omega
  have hs2 : N1 * N2 * fit.hole.zone h.size + N1 * N2 * fit.pin.zone p.size
      ≤ N1 * N2 * (h.size - p.size) := by
    have := Int.mul_le_mul_of_nonneg_left hsum (Int.le_of_lt hN)
    have e : N1 * N2 * (fit.hole.zone h.size + fit.pin.zone p.size)
        = N1 * N2 * fit.hole.zone h.size + N1 * N2 * fit.pin.zone p.size := by grind
    omega
  have := sq_le_sq (Int.add_nonneg (Int.mul_nonneg (Int.le_of_lt hN) zH)
    (Int.mul_nonneg (Int.le_of_lt hN) zP)) hs2
  omega

/-- **Floating mating patterns, sufficient condition, any size.** Two parts each
carry a pattern located only to itself. If every pin/hole pair passes the
virtual-condition check, there is one placement of the pin part, given
explicitly, at which every pin enters its hole. -/
theorem pattern_assembles_of_group {fits : List (Fit × Part × Part)}
    (hok : ∀ x ∈ fits, x.1.Wf ∧ x.1.ok = true)
    {N1 t1x t1y N2 t2x t2y : Int}
    (hH : GroupConforms N1 t1x t1y (holesOf fits)) (hP : GroupConforms N2 t2x t2y (pinsOf fits)) :
    ∀ x ∈ fits, Assembles (scale (N1 * N2) x.2.1)
      (place (N1 * N2) (N2 * t1x - N1 * t2x) (N2 * t1y - N1 * t2y) x.2.2) := by
  intro x hx
  obtain ⟨hN1, hallH⟩ := hH
  obtain ⟨hN2, hallP⟩ := hP
  obtain ⟨a1, b1, c1⟩ := hallH (x.1.hole, x.2.1) (List.mem_map.mpr ⟨x, hx, rfl⟩)
  obtain ⟨a2, b2, c2⟩ := hallP (x.1.pin, x.2.2) (List.mem_map.mpr ⟨x, hx, rfl⟩)
  exact pair_assembles_of_group (hok x hx).1 (hok x hx).2 hN1 hN2 a1 b1 c1 a2 b2 c2

/-- Two pins on one part into two holes on another, both parts held only by
the pattern. The fits carry the tolerances that relate the features to each
other (for a composite callout, the lower segment). -/
structure Mate2 where
  name : String := ""
  fit1 : Fit
  fit2 : Fit
  deriving Repr, Inhabited

namespace Mate2

def Wf (m : Mate2) : Prop := m.fit1.Wf ∧ m.fit2.Wf

instance (m : Mate2) : Decidable m.Wf := inferInstanceAs (Decidable (_ ∧ _))

/-- Exact design check: each pin clears its hole in size, and the two VC margins
sum to at least zero. -/
def ok (m : Mate2) : Bool :=
  decide (m.fit1.pin.hi ≤ m.fit1.hole.lo ∧ m.fit2.pin.hi ≤ m.fit2.hole.lo ∧
    0 ≤ m.fit1.margin + m.fit2.margin)

/-- The per-pair rule from `TolStack.Position` is sufficient. -/
theorem ok_of_pairs {m : Mate2} (hwf : m.Wf) (h1 : m.fit1.ok = true) (h2 : m.fit2.ok = true) :
    m.ok = true := by
  obtain ⟨⟨hH1, hP1, kH1, kP1⟩, ⟨hH2, hP2, kH2, kP2⟩⟩ := hwf
  unfold ok Fit.margin Fit.ok Feature.vc at *
  simp only [decide_eq_true_eq, kH1, kP1, kH2, kP2] at *
  have := hH1.2; have := hP1.2; have := hH2.2; have := hP2.2
  omega

/-- Both parts placed: the pin part at `t / N` relative to the hole part. -/
def Assembled (h1 p1 h2 p2 : Part) : Prop :=
  ∃ N tx ty, 0 < N ∧ Assembles (scale N h1) (place N tx ty p1) ∧
    Assembles (scale N h2) (place N tx ty p2)

/-- The pin part fits for some placement iff each pin is no larger than its
hole and the two pairs' offset differences are within the summed clearances. -/
theorem assembled_iff {h1 p1 h2 p2 : Part} (hs1 : p1.size ≤ h1.size) (hs2 : p2.size ≤ h2.size) :
    Assembled h1 p1 h2 p2 ↔
      nsq ((h1.dx - p1.dx) - (h2.dx - p2.dx)) ((h1.dy - p1.dy) - (h2.dy - p2.dy))
        ≤ ((h1.size - p1.size) + (h2.size - p2.size)) * ((h1.size - p1.size) + (h2.size - p2.size)) := by
  rw [← meet2_iff (by omega) (by omega)]
  constructor
  · rintro ⟨N, tx, ty, hN, a1, a2⟩
    rw [assembles_place_iff hN] at a1 a2
    exact ⟨N, tx, ty, hN, a1.2, a2.2⟩
  · rintro ⟨N, tx, ty, hN, a1, a2⟩
    refine ⟨N, tx, ty, hN, ?_, ?_⟩
    · rw [assembles_place_iff hN]; exact ⟨hs1, a1⟩
    · rw [assembles_place_iff hN]; exact ⟨hs2, a2⟩

/-- **No false pass.** If the exact check passes, every conforming pair of
parts assembles: hole part conforming to its group tolerance at any shift, pin
part likewise. -/
theorem assembles_of_ok {m : Mate2} (hwf : m.Wf) (hok : m.ok = true)
    {h1 h2 p1 p2 : Part}
    (hH : ∃ N tx ty, GroupConforms N tx ty [(m.fit1.hole, h1), (m.fit2.hole, h2)])
    (hP : ∃ N tx ty, GroupConforms N tx ty [(m.fit1.pin, p1), (m.fit2.pin, p2)]) :
    Assembled h1 p1 h2 p2 := by
  obtain ⟨⟨hH1, hP1, kH1, kP1⟩, ⟨hH2, hP2, kH2, kP2⟩⟩ := hwf
  obtain ⟨⟨ha1, hb1⟩, ⟨ha2, hb2⟩, hsH⟩ := (lower2_iff hH1 hH2).mp hH
  obtain ⟨⟨pa1, pb1⟩, ⟨pa2, pb2⟩, hsP⟩ := (lower2_iff hP1 hP2).mp hP
  unfold ok Fit.margin Feature.vc at hok
  simp only [decide_eq_true_eq, kH1, kP1, kH2, kP2] at hok
  have zH1 := Feature.zone_nonneg hH1 ha1 hb1
  have zH2 := Feature.zone_nonneg hH2 ha2 hb2
  have zP1 := Feature.zone_nonneg hP1 pa1 pb1
  have zP2 := Feature.zone_nonneg hP2 pa2 pb2
  have bH1 := Feature.hole_zone_le kH1 ha1
  have bH2 := Feature.hole_zone_le kH2 ha2
  have bP1 := Feature.pin_zone_le kP1 pb1
  have bP2 := Feature.pin_zone_le kP2 pb2
  rw [assembled_iff (by omega) (by omega)]
  have tri := nsq_sub_le (Int.add_nonneg zH1 zH2) (Int.add_nonneg zP1 zP2) hsH hsP
  have ex : h1.dx - h2.dx - (p1.dx - p2.dx) = h1.dx - p1.dx - (h2.dx - p2.dx) := by omega
  have ey : h1.dy - h2.dy - (p1.dy - p2.dy) = h1.dy - p1.dy - (h2.dy - p2.dy) := by omega
  rw [ex, ey] at tri
  have hsum : m.fit1.hole.zone h1.size + m.fit2.hole.zone h2.size
      + (m.fit1.pin.zone p1.size + m.fit2.pin.zone p2.size)
      ≤ (h1.size - p1.size) + (h2.size - p2.size) := by omega
  have := sq_le_sq (by omega) hsum
  omega

/-- **No false fail.** If the exact check fails, there are conforming parts,
each at its true position with no group shift needed, that cannot be assembled
at any placement. Each witness feature is displaced by exactly its stated
tolerance, so it also conforms to any upper-segment tolerance at least as
large. -/
theorem exists_blocked_of_not_ok {m : Mate2} (hwf : m.Wf) (hok : m.ok = false) :
    ∃ h1 p1 h2 p2, m.fit1.hole.Accepts h1 ∧ m.fit1.pin.Accepts p1 ∧
      m.fit2.hole.Accepts h2 ∧ m.fit2.pin.Accepts p2 ∧ ¬ Assembled h1 p1 h2 p2 := by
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
  · intro hA
    obtain ⟨N, tx, ty, hN, a1, a2⟩ := hA
    rw [assembles_place_iff hN] at a1 a2
    simp only at a1 a2
    unfold ok Fit.margin Feature.vc at hok
    simp only [decide_eq_false_iff_not, kH1, kP1, kH2, kP2] at hok
    have hc := meet2_close (by omega) (by omega) ⟨N, tx, ty, hN, a1.2, a2.2⟩
    simp only [nsq] at hc
    have K : 0 ≤ m.fit1.hole.lo - m.fit1.pin.hi + (m.fit2.hole.lo - m.fit2.pin.hi) := by omega
    have hlt : m.fit1.hole.lo - m.fit1.pin.hi + (m.fit2.hole.lo - m.fit2.pin.hi)
        < m.fit1.hole.tol + m.fit1.pin.tol + (m.fit2.hole.tol + m.fit2.pin.tol) := by omega
    have := sq_lt_sq K hlt
    have e : (-m.fit1.hole.tol - m.fit1.pin.tol - (m.fit2.hole.tol - -m.fit2.pin.tol))
        * (-m.fit1.hole.tol - m.fit1.pin.tol - (m.fit2.hole.tol - -m.fit2.pin.tol))
        = (m.fit1.hole.tol + m.fit1.pin.tol + (m.fit2.hole.tol + m.fit2.pin.tol))
          * (m.fit1.hole.tol + m.fit1.pin.tol + (m.fit2.hole.tol + m.fit2.pin.tol)) := by grind
    omega

end Mate2

/-! ## Two floating fasteners through two floating plates

Two bolts pass through two plates; neither plate is located except by the
bolts. Plate B may translate relative to plate A, and each bolt may sit
anywhere in its pair of holes. -/

/-- In the scene scaled by `N`, with plate B placed at `t / N`, one bolt passes
iff its two hole axes are within the two clearances summed. -/
theorem boltPasses_place_iff {N : Int} (hN : 0 < N) (tx ty : Int) {f : Int} {a b : Part}
    (ha : f ≤ a.size) (hb : f ≤ b.size) :
    BoltPasses (N * f) (scale N a) (place N tx ty b) ↔
      nsq (N * (a.dx - b.dx) - tx) (N * (a.dy - b.dy) - ty)
        ≤ (N * ((a.size - f) + (b.size - f))) * (N * ((a.size - f) + (b.size - f))) := by
  have ha' : N * f ≤ (scale N a).size := Int.mul_le_mul_of_nonneg_left ha (by omega)
  have hb' : N * f ≤ (place N tx ty b).size := Int.mul_le_mul_of_nonneg_left hb (by omega)
  rw [boltPasses_iff ha' hb']
  simp only [scale, place]
  have ex : N * a.dx - (N * b.dx + tx) = N * (a.dx - b.dx) - tx := by grind
  have ey : N * a.dy - (N * b.dy + ty) = N * (a.dy - b.dy) - ty := by grind
  have ec : N * a.size - N * f + (N * b.size - N * f) = N * ((a.size - f) + (b.size - f)) := by grind
  rw [ex, ey, ec]

/-- Plate B can be placed so that both bolts pass. -/
def PlatesAlign (f1 f2 : Int) (a1 b1 a2 b2 : Part) : Prop :=
  ∃ N tx ty, 0 < N ∧ BoltPasses (N * f1) (scale N a1) (place N tx ty b1) ∧
    BoltPasses (N * f2) (scale N a2) (place N tx ty b2)

theorem platesAlign_iff {f1 f2 : Int} {a1 b1 a2 b2 : Part}
    (h1a : f1 ≤ a1.size) (h1b : f1 ≤ b1.size) (h2a : f2 ≤ a2.size) (h2b : f2 ≤ b2.size) :
    PlatesAlign f1 f2 a1 b1 a2 b2 ↔
      nsq ((a1.dx - b1.dx) - (a2.dx - b2.dx)) ((a1.dy - b1.dy) - (a2.dy - b2.dy))
        ≤ ((a1.size - f1) + (b1.size - f1) + ((a2.size - f2) + (b2.size - f2)))
          * ((a1.size - f1) + (b1.size - f1) + ((a2.size - f2) + (b2.size - f2))) := by
  rw [← meet2_iff (by omega) (by omega)]
  constructor
  · rintro ⟨N, tx, ty, hN, p1, p2⟩
    rw [boltPasses_place_iff hN tx ty h1a h1b] at p1
    rw [boltPasses_place_iff hN tx ty h2a h2b] at p2
    exact ⟨N, tx, ty, hN, p1, p2⟩
  · rintro ⟨N, tx, ty, hN, p1, p2⟩
    exact ⟨N, tx, ty, hN, (boltPasses_place_iff hN tx ty h1a h1b).mpr p1,
      (boltPasses_place_iff hN tx ty h2a h2b).mpr p2⟩

/-- A two-bolt floating joint: bolt `i` passes hole `bolt i .holeA` in plate A and
`bolt i .holeB` in plate B. -/
structure FloatPattern2 where
  name  : String := ""
  bolt1 : FloatFit
  bolt2 : FloatFit
  deriving Repr, Inhabited

namespace FloatPattern2

def Wf (fp : FloatPattern2) : Prop := fp.bolt1.Wf ∧ fp.bolt2.Wf

instance (fp : FloatPattern2) : Decidable fp.Wf := inferInstanceAs (Decidable (_ ∧ _))

/-- Exact check: every bolt clears every least hole size, and the four virtual
conditions together clear the bolts. -/
def ok (fp : FloatPattern2) : Bool :=
  decide (fp.bolt1.f ≤ fp.bolt1.holeA.lo ∧ fp.bolt1.f ≤ fp.bolt1.holeB.lo ∧
    fp.bolt2.f ≤ fp.bolt2.holeA.lo ∧ fp.bolt2.f ≤ fp.bolt2.holeB.lo ∧
    0 ≤ fp.bolt1.slack + fp.bolt2.slack)

/-- Checking each bolt on its own is sufficient. -/
theorem ok_of_bolts {fp : FloatPattern2} (h1 : fp.bolt1.ok = true)
    (h2 : fp.bolt2.ok = true) : fp.ok = true := by
  unfold ok FloatFit.ok at *
  simp only [decide_eq_true_eq] at *
  omega

/-- **No false pass.** -/
theorem aligns_of_ok {fp : FloatPattern2} (hwf : fp.Wf) (hok : fp.ok = true) {a1 b1 a2 b2 : Part}
    (ha1 : fp.bolt1.holeA.Accepts a1) (hb1 : fp.bolt1.holeB.Accepts b1)
    (ha2 : fp.bolt2.holeA.Accepts a2) (hb2 : fp.bolt2.holeB.Accepts b2) :
    PlatesAlign fp.bolt1.f fp.bolt2.f a1 b1 a2 b2 := by
  obtain ⟨⟨wA1, wB1, kA1, kB1⟩, ⟨wA2, wB2, kA2, kB2⟩⟩ := hwf
  unfold ok FloatFit.slack Feature.vc at hok
  simp only [decide_eq_true_eq, kA1, kB1, kA2, kB2] at hok
  obtain ⟨x1, x2, x3⟩ := ha1
  obtain ⟨y1, y2, y3⟩ := hb1
  obtain ⟨u1, u2, u3⟩ := ha2
  obtain ⟨v1, v2, v3⟩ := hb2
  have zA1 := Feature.zone_nonneg wA1 x1 x2
  have zB1 := Feature.zone_nonneg wB1 y1 y2
  have zA2 := Feature.zone_nonneg wA2 u1 u2
  have zB2 := Feature.zone_nonneg wB2 v1 v2
  have bA1 := Feature.hole_zone_le kA1 x1
  have bB1 := Feature.hole_zone_le kB1 y1
  have bA2 := Feature.hole_zone_le kA2 u1
  have bB2 := Feature.hole_zone_le kB2 v1
  rw [platesAlign_iff (by omega) (by omega) (by omega) (by omega)]
  have d1 := nsq_sub_le zA1 zB1 x3 y3
  have d2 := nsq_sub_le zA2 zB2 u3 v3
  have tri := nsq_sub_le (Int.add_nonneg zA1 zB1) (Int.add_nonneg zA2 zB2) d1 d2
  have hsum : fp.bolt1.holeA.zone a1.size + fp.bolt1.holeB.zone b1.size
      + (fp.bolt2.holeA.zone a2.size + fp.bolt2.holeB.zone b2.size)
      ≤ (a1.size - fp.bolt1.f) + (b1.size - fp.bolt1.f)
        + ((a2.size - fp.bolt2.f) + (b2.size - fp.bolt2.f)) := by omega
  have := sq_le_sq (by omega) hsum
  omega

/-- **No false fail.** The witness spreads plate A's holes apart and pulls plate
B's together, each by its full stated tolerance, along the line of the bolts. -/
theorem exists_blocked_of_not_ok {fp : FloatPattern2} (hwf : fp.Wf) (hok : fp.ok = false) :
    ∃ a1 b1 a2 b2, fp.bolt1.holeA.Accepts a1 ∧ fp.bolt1.holeB.Accepts b1 ∧
      fp.bolt2.holeA.Accepts a2 ∧ fp.bolt2.holeB.Accepts b2 ∧
      ¬ PlatesAlign fp.bolt1.f fp.bolt2.f a1 b1 a2 b2 := by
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
  · intro hA
    obtain ⟨N, tx, ty, hN, p1, p2⟩ := hA
    unfold ok FloatFit.slack Feature.vc at hok
    simp only [decide_eq_false_iff_not, kA1, kB1, kA2, kB2] at hok
    -- A size failure blocks a bolt outright; otherwise the spread is too wide.
    have hs1 := p1.1; have hs2 := p1.2.1; have hs3 := p2.1; have hs4 := p2.2.1
    simp only [scale, place] at hs1 hs2 hs3 hs4
    have l1 := Int.le_of_mul_le_mul_left hs1 hN
    have l2 := Int.le_of_mul_le_mul_left hs2 hN
    have l3 := Int.le_of_mul_le_mul_left hs3 hN
    have l4 := Int.le_of_mul_le_mul_left hs4 hN
    have hal : PlatesAlign fp.bolt1.f fp.bolt2.f _ _ _ _ := ⟨N, tx, ty, hN, p1, p2⟩
    rw [platesAlign_iff l1 l2 l3 l4] at hal
    simp only [nsq] at hal
    have K : 0 ≤ fp.bolt1.holeA.lo - fp.bolt1.f + (fp.bolt1.holeB.lo - fp.bolt1.f)
        + (fp.bolt2.holeA.lo - fp.bolt2.f + (fp.bolt2.holeB.lo - fp.bolt2.f)) := by omega
    have hlt : fp.bolt1.holeA.lo - fp.bolt1.f + (fp.bolt1.holeB.lo - fp.bolt1.f)
        + (fp.bolt2.holeA.lo - fp.bolt2.f + (fp.bolt2.holeB.lo - fp.bolt2.f))
        < fp.bolt1.holeA.tol + fp.bolt1.holeB.tol + (fp.bolt2.holeA.tol + fp.bolt2.holeB.tol) := by
      omega
    have := sq_lt_sq K hlt
    have e : (-fp.bolt1.holeA.tol - fp.bolt1.holeB.tol - (fp.bolt2.holeA.tol - -fp.bolt2.holeB.tol))
        * (-fp.bolt1.holeA.tol - fp.bolt1.holeB.tol - (fp.bolt2.holeA.tol - -fp.bolt2.holeB.tol))
        = (fp.bolt1.holeA.tol + fp.bolt1.holeB.tol + (fp.bolt2.holeA.tol + fp.bolt2.holeB.tol))
          * (fp.bolt1.holeA.tol + fp.bolt1.holeB.tol + (fp.bolt2.holeA.tol + fp.bolt2.holeB.tol)) := by
      grind
    omega

theorem aligns_iff_ok {fp : FloatPattern2} (hwf : fp.Wf) :
    fp.ok = true ↔ ∀ a1 b1 a2 b2, fp.bolt1.holeA.Accepts a1 → fp.bolt1.holeB.Accepts b1 →
      fp.bolt2.holeA.Accepts a2 → fp.bolt2.holeB.Accepts b2 →
      PlatesAlign fp.bolt1.f fp.bolt2.f a1 b1 a2 b2 := by
  constructor
  · intro hok a1 b1 a2 b2 h1 h2 h3 h4; exact aligns_of_ok hwf hok h1 h2 h3 h4
  · intro hall
    cases hok : fp.ok
    · obtain ⟨a1, b1, a2, b2, h1, h2, h3, h4, hn⟩ := exists_blocked_of_not_ok hwf hok
      exact absurd (hall a1 b1 a2 b2 h1 h2 h3 h4) hn
    · rfl

end FloatPattern2

end Float
end TolStack
