/-
# TolStack.Datum

Stage 1D, part 2: datum feature shift and composite position frames.

## Datum feature shift

When a pattern is located to a datum feature of size referenced at its
maximum material boundary (MMB), the datum feature simulator is a fixed gauge
of MMB size. A datum hole made larger than its MMB, or a datum boss made
smaller, can rattle on that simulator, and the whole pattern moves with it.
That movement is **datum feature shift** (DFS). With diametral offsets, a datum
of actual size `s` may shift by up to `s − MMB` for a hole and `MMB − s` for a
boss, and the shift is one translation shared by every feature of the pattern.

Offsets of pattern features are measured from the datum feature's actual axis,
as a CMM aligned to the datum would report them. The pattern conforms when some
shift `t`, no longer than the allowed datum shift, puts every feature inside its
own zone: `‖t‖ ≤ D` and `‖p − t‖ ≤ zone`. Shifts are rational, as in
`TolStack.Float`.

## Results

* `dfs_of_accepts`: DFS only ever accepts more than inspecting at true position.
* `dfs_single_iff`: for one feature, DFS is **exactly** an extra bonus equal to
  the datum's departure from MMB. Proved in both directions.
* `dfs_spacing`: DFS never relaxes the spacing between two features of the
  pattern, because the shift is shared. Two features can each sit within
  `zone + D` of true position and still be rejected together.
* `DatumJoint.assembles_iff_ok`: **exact** for a joint where a datum boss on
  one part enters a datum hole on the other and one located pin enters one
  located hole, both located at MMB. The check is that the pattern fit's VC
  margin plus `MMB_hole − MMB_boss` is at least zero: the datum fit and the
  pattern fit trade margin.
* `datum_pattern_assembles`: any number of located features. If the datum
  boss's MMB is no larger than the datum hole's and every pattern fit passes its
  VC check, the parts assemble at an explicit placement. This is the formal
  content of "datum shift costs nothing at assembly".

## Composite position frames

A composite callout has an upper segment (pattern-locating zone, PLTZF) that
locates every feature to the datum reference frame at true position, and a
smaller lower segment (feature-relating zone, FRTZF) that the pattern may
translate as a group. The model fixes orientation (rotation) between the
segments, which corresponds to a lower segment referencing an orientation
datum, or to a single cross-section where rotation is held by other features.

* `Composite.accepts2_iff`: for two features the lower segment is exactly a
  spacing check, so a two-feature composite callout is decidable.
* `CompositeMate.assembles_iff_ok`: when two parts both carry composite
  callouts and mate only to each other, assembly depends **only on the lower
  segment**: the exact check is `Mate2` on the lower-segment tolerances, and
  the upper segment cannot affect the verdict however it is set.
-/
import TolStack.Float

namespace TolStack
namespace Datum

open Position Float

/-- `nsq a b ≤ R²` survives scaling by `M ≥ 0`. -/
theorem nsq_scale_le {a b R M : Int} (hM : 0 ≤ M) (h : nsq a b ≤ R * R) :
    nsq (M * a) (M * b) ≤ (M * R) * (M * R) := by
  rw [nsq_scale]
  have := Int.mul_le_mul_of_nonneg_left h (Int.mul_nonneg hM hM)
  have e : M * R * (M * R) = M * M * (R * R) := by grind
  rw [e]; exact this

/-! ## Datum features referenced at MMB -/

/-- A datum feature of size, referenced at its maximum material boundary. -/
structure DatumRef where
  label : String := ""
  kind  : Kind
  lo    : Int
  hi    : Int
  /-- Size of the datum feature simulator (µm). For a feature with no
  geometric tolerance of its own this is its MMC size. -/
  mmb   : Int
  deriving Repr, DecidableEq, Inhabited

namespace DatumRef

/-- Diametral shift allowed when the actual datum size is `s`. -/
def shift (d : DatumRef) (s : Int) : Int :=
  match d.kind with
  | .hole => s - d.mmb
  | .pin  => d.mmb - s

/-- Size band not inverted, and every size in the band clears the simulator. -/
def Wf (d : DatumRef) : Prop := d.lo ≤ d.hi ∧ 0 ≤ d.shift d.lo ∧ 0 ≤ d.shift d.hi

instance (d : DatumRef) : Decidable d.Wf := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem shift_nonneg {d : DatumRef} (hw : d.Wf) {s : Int} (h1 : d.lo ≤ s) (h2 : s ≤ d.hi) :
    0 ≤ d.shift s := by
  obtain ⟨_, a, b⟩ := hw
  unfold shift at *
  cases hk : d.kind <;> simp only [hk] at a b ⊢ <;> omega

end DatumRef

/-- The pattern `fp`, measured from the datum feature's actual axis, conforms
with the datum at actual size `ds` shifted by `t / N`. -/
def DfsConforms (d : DatumRef) (ds N tx ty : Int) (fp : List (Feature × Part)) : Prop :=
  d.lo ≤ ds ∧ ds ≤ d.hi ∧ nsq tx ty ≤ (N * d.shift ds) * (N * d.shift ds) ∧
    GroupConforms N tx ty fp

/-- Some admissible datum shift makes the pattern conform. -/
def DfsAccepts (d : DatumRef) (ds : Int) (fp : List (Feature × Part)) : Prop :=
  ∃ N tx ty, DfsConforms d ds N tx ty fp

/-- **DFS only accepts more.** -/
theorem dfs_of_accepts {d : DatumRef} {ds : Int} (h1 : d.lo ≤ ds) (h2 : ds ≤ d.hi)
    {fp : List (Feature × Part)} (h : ∀ x ∈ fp, x.1.Accepts x.2) : DfsAccepts d ds fp := by
  refine ⟨1, 0, 0, h1, h2, ?_, groupConforms_of_accepts h⟩
  have := sq_nonneg (1 * d.shift ds)
  simp only [nsq]; omega

/-- **For one feature, DFS is exactly a bonus equal to the datum's departure
from MMB.** -/
theorem dfs_single_iff {d : DatumRef} (hw : d.Wf) {f : Feature} (hf : f.Wf) {ds : Int} {p : Part} :
    DfsAccepts d ds [(f, p)] ↔
      (d.lo ≤ ds ∧ ds ≤ d.hi) ∧ (f.lo ≤ p.size ∧ p.size ≤ f.hi) ∧
      nsq p.dx p.dy ≤ (d.shift ds + f.zone p.size) * (d.shift ds + f.zone p.size) := by
  constructor
  · rintro ⟨N, tx, ty, h1, h2, ht, hN, hall⟩
    obtain ⟨a, b, c⟩ := hall (f, p) (by simp)
    refine ⟨⟨h1, h2⟩, ⟨a, b⟩, ?_⟩
    have hm : Meet2 0 0 (d.shift ds) p.dx p.dy (f.zone p.size) := by
      refine ⟨N, tx, ty, hN, ?_, c⟩
      have e : nsq (N * 0 - tx) (N * 0 - ty) = nsq tx ty := by simp only [nsq]; grind
      rw [e]; exact ht
    have := meet2_close (DatumRef.shift_nonneg hw h1 h2) (Feature.zone_nonneg hf a b) hm
    have e : nsq (0 - p.dx) (0 - p.dy) = nsq p.dx p.dy := by simp only [nsq]; grind
    rwa [e] at this
  · rintro ⟨⟨h1, h2⟩, ⟨a, b⟩, h⟩
    have e : nsq (0 - p.dx) (0 - p.dy) = nsq p.dx p.dy := by simp only [nsq]; grind
    obtain ⟨N, tx, ty, hN, c1, c2⟩ :=
      meet2_of_close (d1x := 0) (d1y := 0) (DatumRef.shift_nonneg hw h1 h2)
        (Feature.zone_nonneg hf a b) (by rw [e]; exact h)
    refine ⟨N, tx, ty, h1, h2, ?_, hN, fun x hx => ?_⟩
    · have e2 : nsq (N * 0 - tx) (N * 0 - ty) = nsq tx ty := by simp only [nsq]; grind
      rw [← e2]; exact c1
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      subst hx; exact ⟨a, b, c2⟩

/-- **DFS never relaxes feature-to-feature spacing.** The shift is shared, so
two features of the pattern stay within their summed zones of each other. -/
theorem dfs_spacing {d : DatumRef} {ds : Int} {f1 f2 : Feature} (hw1 : f1.Wf) (hw2 : f2.Wf)
    {p1 p2 : Part} {fp : List (Feature × Part)} (h1 : (f1, p1) ∈ fp) (h2 : (f2, p2) ∈ fp)
    (h : DfsAccepts d ds fp) :
    nsq (p1.dx - p2.dx) (p1.dy - p2.dy)
      ≤ (f1.zone p1.size + f2.zone p2.size) * (f1.zone p1.size + f2.zone p2.size) := by
  obtain ⟨N, tx, ty, _, _, _, hg⟩ := h
  exact group_spacing hw1 hw2 h1 h2 hg

/-! ## Mating datum features -/

/-- A datum hole of actual size `dsA` on part A and a datum boss of actual size
`dsB` on part B, each at its own axis (the origin of its pattern). -/
def datumPart (ds : Int) : Part := ⟨ds, 0, 0⟩

/-- **Datum shift costs nothing at assembly, any number of features.** Part A
locates hole features to a datum hole at MMB; part B locates pin features to a
datum boss at MMB. If the boss's MMB is no larger than the hole's and every
pattern fit passes its VC check, part B can be placed so that the boss enters
the datum hole and every pin enters its hole. The placement is explicit: the
difference of the two datum shifts. -/
theorem datum_pattern_assembles {dA dB : DatumRef} (wA : dA.Wf) (wB : dB.Wf)
    (kA : dA.kind = .hole) (kB : dB.kind = .pin) (hm : dB.mmb ≤ dA.mmb)
    {fits : List (Fit × Part × Part)} (hok : ∀ x ∈ fits, x.1.Wf ∧ x.1.ok = true)
    {dsA dsB : Int} (hA : DfsAccepts dA dsA (holesOf fits)) (hB : DfsAccepts dB dsB (pinsOf fits)) :
    ∃ N tx ty, 0 < N ∧ Assembles (scale N (datumPart dsA)) (place N tx ty (datumPart dsB)) ∧
      ∀ x ∈ fits, Assembles (scale N x.2.1) (place N tx ty x.2.2) := by
  obtain ⟨N1, t1x, t1y, a1, a2, a3, g1⟩ := hA
  obtain ⟨N2, t2x, t2y, b1, b2, b3, g2⟩ := hB
  have hN1 := g1.1
  have hN2 := g2.1
  have hN := Int.mul_pos hN1 hN2
  refine ⟨N1 * N2, N2 * t1x - N1 * t2x, N2 * t1y - N1 * t2y, hN, ?_,
    pattern_assembles_of_group hok g1 g2⟩
  have sA := DatumRef.shift_nonneg wA a1 a2
  have sB := DatumRef.shift_nonneg wB b1 b2
  have wA' := wA; have wB' := wB
  obtain ⟨_, lA, _⟩ := wA'
  obtain ⟨_, _, hB'⟩ := wB'
  unfold DatumRef.shift at sA sB a3 b3 lA hB'
  simp only [kA, kB] at sA sB a3 b3 lA hB'
  rw [assembles_place_iff hN]
  simp only [datumPart]
  refine ⟨by omega, ?_⟩
  have u := nsq_scale_le (M := N2) (Int.le_of_lt hN2) a3
  have v := nsq_scale_le (M := N1) (Int.le_of_lt hN1) b3
  have tri := nsq_sub_le (Int.mul_nonneg (Int.le_of_lt hN2) (Int.mul_nonneg (Int.le_of_lt hN1) sA))
    (Int.mul_nonneg (Int.le_of_lt hN1) (Int.mul_nonneg (Int.le_of_lt hN2) sB)) u v
  have ex : N1 * N2 * (0 - 0) - (N2 * t1x - N1 * t2x) = -(N2 * t1x - N1 * t2x) := by omega
  have ey : N1 * N2 * (0 - 0) - (N2 * t1y - N1 * t2y) = -(N2 * t1y - N1 * t2y) := by omega
  rw [ex, ey, nsq_neg]
  have hsum : N2 * (N1 * (dsA - dA.mmb)) + N1 * (N2 * (dB.mmb - dsB)) ≤ N1 * N2 * (dsA - dsB) := by
    have := Int.mul_le_mul_of_nonneg_left (show (dsA - dA.mmb) + (dB.mmb - dsB) ≤ dsA - dsB by omega)
      (Int.le_of_lt hN)
    have e1 : N2 * (N1 * (dsA - dA.mmb)) + N1 * (N2 * (dB.mmb - dsB))
        = N1 * N2 * ((dsA - dA.mmb) + (dB.mmb - dsB)) := by grind
    omega
  have := sq_le_sq (Int.add_nonneg (Int.mul_nonneg (Int.le_of_lt hN2) (Int.mul_nonneg (Int.le_of_lt hN1) sA))
    (Int.mul_nonneg (Int.le_of_lt hN1) (Int.mul_nonneg (Int.le_of_lt hN2) sB))) hsum
  omega

/-- A datum boss on part B into a datum hole on part A, plus one pin on B into one
hole on A, each located to its datum at MMB. -/
structure DatumJoint where
  name   : String := ""
  datumA : DatumRef
  datumB : DatumRef
  fit    : Fit
  deriving Repr, Inhabited

namespace DatumJoint

def Wf (j : DatumJoint) : Prop :=
  j.datumA.Wf ∧ j.datumB.Wf ∧ j.datumA.kind = .hole ∧ j.datumB.kind = .pin ∧ j.fit.Wf

instance (j : DatumJoint) : Decidable j.Wf := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

/-- Exact check: the boss clears the datum hole in size, the pin clears its hole
in size, and the pattern fit's VC margin plus `MMB_A − MMB_B` is not negative. -/
def ok (j : DatumJoint) : Bool :=
  decide (j.datumB.hi ≤ j.datumA.lo ∧ j.fit.pin.hi ≤ j.fit.hole.lo ∧
    0 ≤ j.fit.margin + (j.datumA.mmb - j.datumB.mmb))

/-- The usual separate checks are sufficient. -/
theorem ok_of_parts {j : DatumJoint} (hwf : j.Wf) (hm : j.datumB.mmb ≤ j.datumA.mmb)
    (hfit : j.fit.ok = true) : j.ok = true := by
  obtain ⟨⟨_, lA, _⟩, ⟨_, _, hB⟩, kA, kB, ⟨wH, wP, kH, kP⟩⟩ := hwf
  unfold DatumRef.shift at lA hB
  unfold ok Fit.margin Fit.ok Feature.vc at *
  simp only [decide_eq_true_eq, kA, kB, kH, kP] at *
  have := wH.2; have := wP.2
  omega

/-- Part B placed at `t / N` with the boss in the datum hole and the pin in its
hole. -/
def Assembled (dsA dsB : Int) (h p : Part) : Prop :=
  ∃ N tx ty, 0 < N ∧ Assembles (scale N (datumPart dsA)) (place N tx ty (datumPart dsB)) ∧
    Assembles (scale N h) (place N tx ty p)

theorem assembled_iff {dsA dsB : Int} {h p : Part} (hd : dsB ≤ dsA) (hs : p.size ≤ h.size) :
    Assembled dsA dsB h p ↔
      nsq (h.dx - p.dx) (h.dy - p.dy) ≤ ((dsA - dsB) + (h.size - p.size)) * ((dsA - dsB) + (h.size - p.size)) := by
  have e : nsq (0 - 0 - (h.dx - p.dx)) (0 - 0 - (h.dy - p.dy)) = nsq (h.dx - p.dx) (h.dy - p.dy) := by
    simp only [nsq]; grind
  rw [← e, ← meet2_iff (by omega) (by omega)]
  constructor
  · rintro ⟨N, tx, ty, hN, a1, a2⟩
    rw [assembles_place_iff hN] at a1 a2
    exact ⟨N, tx, ty, hN, a1.2, a2.2⟩
  · rintro ⟨N, tx, ty, hN, a1, a2⟩
    refine ⟨N, tx, ty, hN, ?_, ?_⟩
    · rw [assembles_place_iff hN]; exact ⟨hd, a1⟩
    · rw [assembles_place_iff hN]; exact ⟨hs, a2⟩

/-- **No false pass.** -/
theorem assembles_of_ok {j : DatumJoint} (hwf : j.Wf) (hok : j.ok = true) {dsA dsB : Int} {h p : Part}
    (hA : DfsAccepts j.datumA dsA [(j.fit.hole, h)]) (hB : DfsAccepts j.datumB dsB [(j.fit.pin, p)]) :
    Assembled dsA dsB h p := by
  obtain ⟨wA, wB, kA, kB, ⟨wH, wP, kH, kP⟩⟩ := hwf
  obtain ⟨⟨a1, a2⟩, ⟨h1, h2⟩, hh⟩ := (dfs_single_iff wA wH).mp hA
  obtain ⟨⟨b1, b2⟩, ⟨p1, p2⟩, hp⟩ := (dfs_single_iff wB wP).mp hB
  have sA := DatumRef.shift_nonneg wA a1 a2
  have sB := DatumRef.shift_nonneg wB b1 b2
  have zH := Feature.zone_nonneg wH h1 h2
  have zP := Feature.zone_nonneg wP p1 p2
  have bH := Feature.hole_zone_le kH h1
  have bP := Feature.pin_zone_le kP p2
  unfold DatumRef.shift at sA sB hh hp
  simp only [kA, kB] at sA sB hh hp
  unfold ok Fit.margin Feature.vc at hok
  simp only [decide_eq_true_eq, kH, kP] at hok
  rw [assembled_iff (by omega) (by omega)]
  have tri := nsq_sub_le (Int.add_nonneg sA zH) (Int.add_nonneg sB zP) hh hp
  have hsum : dsA - j.datumA.mmb + j.fit.hole.zone h.size + (j.datumB.mmb - dsB + j.fit.pin.zone p.size)
      ≤ (dsA - dsB) + (h.size - p.size) := by have := wH.2; have := wP.2; omega
  have := sq_le_sq (by omega) hsum
  omega

/-- **No false fail.** With both datum features at the size that lets them
shift furthest toward MMB-clearance (hole at least size, boss at greatest size)
and each located feature displaced by datum shift plus its full tolerance in
opposite directions, no placement assembles. -/
theorem exists_blocked_of_not_ok {j : DatumJoint} (hwf : j.Wf) (hok : j.ok = false) :
    ∃ dsA dsB h p, DfsAccepts j.datumA dsA [(j.fit.hole, h)] ∧
      DfsAccepts j.datumB dsB [(j.fit.pin, p)] ∧ ¬ Assembled dsA dsB h p := by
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
  · intro hA
    have hA' := hA
    obtain ⟨N, tx, ty, hN, a1, a2⟩ := hA'
    rw [assembles_place_iff hN] at a1 a2
    simp only [datumPart] at a1 a2
    rw [assembled_iff a1.1 a2.1] at hA
    simp only [nsq] at hA
    unfold ok Fit.margin Feature.vc at hok
    simp only [decide_eq_false_iff_not, kH, kP] at hok
    have K : 0 ≤ j.datumA.lo - j.datumB.hi + (j.fit.hole.lo - j.fit.pin.hi) := by
      omega
    have hlt : j.datumA.lo - j.datumB.hi + (j.fit.hole.lo - j.fit.pin.hi)
        < (j.datumA.lo - j.datumA.mmb + j.fit.hole.tol) + (j.datumB.mmb - j.datumB.hi + j.fit.pin.tol) := by
      omega
    have := sq_lt_sq K hlt
    have e : (j.datumA.lo - j.datumA.mmb + j.fit.hole.tol - -(j.datumB.mmb - j.datumB.hi + j.fit.pin.tol))
        * (j.datumA.lo - j.datumA.mmb + j.fit.hole.tol - -(j.datumB.mmb - j.datumB.hi + j.fit.pin.tol))
        = ((j.datumA.lo - j.datumA.mmb + j.fit.hole.tol) + (j.datumB.mmb - j.datumB.hi + j.fit.pin.tol))
          * ((j.datumA.lo - j.datumA.mmb + j.fit.hole.tol) + (j.datumB.mmb - j.datumB.hi + j.fit.pin.tol)) := by
      grind
    omega

theorem assembles_iff_ok {j : DatumJoint} (hwf : j.Wf) :
    j.ok = true ↔ ∀ dsA dsB h p, DfsAccepts j.datumA dsA [(j.fit.hole, h)] →
      DfsAccepts j.datumB dsB [(j.fit.pin, p)] → Assembled dsA dsB h p := by
  constructor
  · intro hok dsA dsB h p hA hB; exact assembles_of_ok hwf hok hA hB
  · intro hall
    cases hok : j.ok
    · obtain ⟨dsA, dsB, h, p, hA, hB, hn⟩ := exists_blocked_of_not_ok hwf hok
      exact absurd (hall dsA dsB h p hA hB) hn
    · rfl

end DatumJoint

/-! ## Composite position frames -/

/-- A composite position callout: the upper segment (`feature.tol`, the
pattern-locating zone) locates the feature to the full datum reference frame;
the lower segment (`frtz`, the feature-relating zone) relates the features of
the pattern to each other and may translate as a group. Both segments carry the
same size band and modifier. -/
structure Composite where
  feature : Feature
  /-- Feature-relating zone diameter (µm). -/
  frtz    : Int
  deriving Repr, Inhabited

namespace Composite

/-- The lower segment is no larger than the upper and not negative. -/
def Wf (c : Composite) : Prop := c.feature.Wf ∧ 0 ≤ c.frtz ∧ c.frtz ≤ c.feature.tol

instance (c : Composite) : Decidable c.Wf := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The lower segment as a feature of its own. -/
def lower (c : Composite) : Feature := { c.feature with tol := c.frtz }

theorem lower_wf {c : Composite} (hw : c.Wf) : c.lower.Wf := ⟨hw.1.1, hw.2.1⟩

/-- A part inside the lower-segment zone at true position is inside the upper
one too. -/
theorem accepts_of_lower {c : Composite} (hw : c.Wf) {p : Part} (h : c.lower.Accepts p) :
    c.feature.Accepts p := by
  obtain ⟨a, b, z⟩ := h
  refine ⟨a, b, ?_⟩
  have hn := Feature.zone_nonneg (lower_wf hw) a b
  have hle : c.lower.zone p.size ≤ c.feature.zone p.size := by
    unfold Feature.zone lower; have := hw.2.2; simp only [Feature.bonus] at *; omega
  have := sq_le_sq hn hle
  omega

/-- Two features conform to their composite callouts: each inside its upper
zone at true position, and both inside their lower zones after one shared
translation. -/
def Accepts2 (c1 c2 : Composite) (p1 p2 : Part) : Prop :=
  c1.feature.Accepts p1 ∧ c2.feature.Accepts p2 ∧
    ∃ N tx ty, GroupConforms N tx ty [(c1.lower, p1), (c2.lower, p2)]

/-- Inspection decision for a two-feature composite pattern. -/
def accepts2 (c1 c2 : Composite) (p1 p2 : Part) : Bool :=
  decide (c1.feature.Accepts p1 ∧ c2.feature.Accepts p2 ∧
    nsq (p1.dx - p2.dx) (p1.dy - p2.dy)
      ≤ (c1.lower.zone p1.size + c2.lower.zone p2.size) * (c1.lower.zone p1.size + c2.lower.zone p2.size))

/-- **For two features the lower segment is exactly a spacing check**, so
composite inspection of a two-feature pattern is decidable. -/
theorem accepts2_iff {c1 c2 : Composite} (hw1 : c1.Wf) (hw2 : c2.Wf) {p1 p2 : Part} :
    accepts2 c1 c2 p1 p2 = true ↔ Accepts2 c1 c2 p1 p2 := by
  unfold accepts2 Accepts2
  simp only [decide_eq_true_eq]
  rw [lower2_iff (lower_wf hw1) (lower_wf hw2)]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, ⟨h1.1, h1.2.1⟩, ⟨h2.1, h2.2.1⟩, h3⟩
  · rintro ⟨h1, h2, _, _, h3⟩
    exact ⟨h1, h2, h3⟩

end Composite

/-- Two holes on part A and two pins on part B, every feature under a composite
callout, the parts held only by the pattern. -/
structure CompositeMate where
  name  : String := ""
  hole1 : Composite
  hole2 : Composite
  pin1  : Composite
  pin2  : Composite
  deriving Repr, Inhabited

namespace CompositeMate

def Wf (m : CompositeMate) : Prop :=
  m.hole1.Wf ∧ m.hole2.Wf ∧ m.pin1.Wf ∧ m.pin2.Wf ∧
    m.hole1.feature.kind = .hole ∧ m.hole2.feature.kind = .hole ∧
    m.pin1.feature.kind = .pin ∧ m.pin2.feature.kind = .pin

instance (m : CompositeMate) : Decidable m.Wf :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

/-- The joint judged on lower-segment tolerances alone. -/
def lowerMate (m : CompositeMate) : Mate2 :=
  { name := m.name,
    fit1 := { hole := m.hole1.lower, pin := m.pin1.lower },
    fit2 := { hole := m.hole2.lower, pin := m.pin2.lower } }

def ok (m : CompositeMate) : Bool := m.lowerMate.ok

theorem lowerMate_wf {m : CompositeMate} (hw : m.Wf) : m.lowerMate.Wf := by
  obtain ⟨a, b, c, d, e, f, g, h⟩ := hw
  exact ⟨⟨Composite.lower_wf a, Composite.lower_wf c, e, g⟩,
    ⟨Composite.lower_wf b, Composite.lower_wf d, f, h⟩⟩

/-- **The upper segment never affects whether floating parts assemble.** -/
theorem ok_upper_independent (m : CompositeMate) (t1 t2 t3 t4 : Int) :
    ({ m with
        hole1 := { m.hole1 with feature := { m.hole1.feature with tol := t1 } },
        hole2 := { m.hole2 with feature := { m.hole2.feature with tol := t2 } },
        pin1 := { m.pin1 with feature := { m.pin1.feature with tol := t3 } },
        pin2 := { m.pin2 with feature := { m.pin2.feature with tol := t4 } } } : CompositeMate).ok
      = m.ok := rfl

/-- **No false pass.** -/
theorem assembles_of_ok {m : CompositeMate} (hw : m.Wf) (hok : m.ok = true) {h1 h2 p1 p2 : Part}
    (hH : Composite.Accepts2 m.hole1 m.hole2 h1 h2) (hP : Composite.Accepts2 m.pin1 m.pin2 p1 p2) :
    Mate2.Assembled h1 p1 h2 p2 :=
  Mate2.assembles_of_ok (lowerMate_wf hw) hok hH.2.2 hP.2.2

/-- **No false fail.** The blocking parts conform to both segments. -/
theorem exists_blocked_of_not_ok {m : CompositeMate} (hw : m.Wf) (hok : m.ok = false) :
    ∃ h1 h2 p1 p2, Composite.Accepts2 m.hole1 m.hole2 h1 h2 ∧
      Composite.Accepts2 m.pin1 m.pin2 p1 p2 ∧ ¬ Mate2.Assembled h1 p1 h2 p2 := by
  obtain ⟨h1, p1, h2, p2, a1, a2, a3, a4, hn⟩ := Mate2.exists_blocked_of_not_ok (lowerMate_wf hw) hok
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

theorem assembles_iff_ok {m : CompositeMate} (hw : m.Wf) :
    m.ok = true ↔ ∀ h1 h2 p1 p2, Composite.Accepts2 m.hole1 m.hole2 h1 h2 →
      Composite.Accepts2 m.pin1 m.pin2 p1 p2 → Mate2.Assembled h1 p1 h2 p2 := by
  constructor
  · intro hok h1 h2 p1 p2 hH hP; exact assembles_of_ok hw hok hH hP
  · intro hall
    cases hok : m.ok
    · obtain ⟨h1, h2, p1, p2, hH, hP, hn⟩ := exists_blocked_of_not_ok hw hok
      exact absurd (hall h1 h2 p1 p2 hH hP) hn
    · rfl

end CompositeMate

end Datum
end TolStack
