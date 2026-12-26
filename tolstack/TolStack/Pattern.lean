/-
# TolStack.Pattern

Stage 1G: the exact design check for a floating pattern of any size.

Two parts mate through `n` pins in `n` holes, each pattern located only to
itself (the lower segment of a composite callout, or a part held only by its
pattern), and the pin part may slide to wherever it fits. Stage 1D proved the
exact rule for two features (`Float.Mate2`): each pin clears its hole in size,
and the two virtual-condition margins sum to at least zero. For more features it
proved only that the per-fit rule (every margin at least zero) is sufficient.

This stage closes that gap for slides:

* `Pattern.passes_iff_ok`: **a floating pattern of any size assembles for every
  conforming pair of parts iff every pin clears its hole in size and every two
  fits' margins sum to at least zero.** So the exact rule for `n` features is
  the two-feature rule applied to every pair, and in particular at most one fit
  may run a negative margin, which every other fit must cover.

**Why pairs are enough.** Each pair alone is necessary, by the Stage 1D blocking
build for that pair with every other feature at true position. For sufficiency,
take the fit with the least margin `m`. The placement must put the pin part
within that fit's clearance disk; every other fit's clearance disk contains the
whole disk of radius `max(0, -m)` about the best-fit placement, because its
margin covers `-m`. Two disks meet when their centres are close enough
(`Float.meet2_of_close`), which gives an explicit rational placement, and the
triangle inequality does the rest. No Helly-type argument is needed.

Placements are translations here. Every theorem in this file is about slides;
for rotation see the note in the README (two features are exact under rotation
by `Rigid`, and the pairwise rule is necessary there too, but the any-size
rotation statement is not mechanized).
-/
import TolStack.Float

namespace TolStack
namespace Pattern

open Position Float

/-! ## Pairwise conditions over a list, by position -/

/-- Every two entries of the list, taken by position (so a repeated entry pairs
with itself), satisfy `0 ≤ μ a + μ b`. -/
def pairsBy {α : Type} (μ : α → Int) : List α → Bool
  | [] => true
  | a :: l => l.all (fun b => decide (0 ≤ μ a + μ b)) && pairsBy μ l

theorem pairsBy_imp {α : Type} {μ ν : α → Int} (hmn : ∀ a b, 0 ≤ μ a + μ b → 0 ≤ ν a + ν b) :
    ∀ l : List α, pairsBy μ l = true → pairsBy ν l = true
  | [] => fun _ => rfl
  | a :: l => by
    intro h
    simp only [pairsBy, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨fun b hb => hmn a b (h.1 b hb), pairsBy_imp hmn l h.2⟩

theorem pairsBy_map {α β : Type} (μ : β → Int) (g : α → β) :
    ∀ l : List α, pairsBy μ (l.map g) = pairsBy (fun a => μ (g a)) l
  | [] => rfl
  | a :: l => by simp only [List.map, pairsBy, List.all_map, pairsBy_map μ g l]; rfl

/-- The entry at a cut pairs with every other entry. -/
theorem pairsBy_split {α : Type} {μ : α → Int} {x : α} {t : List α} :
    ∀ s : List α, pairsBy μ (s ++ x :: t) = true → ∀ y ∈ s ++ t, 0 ≤ μ x + μ y
  | [], h, y, hy => by
    simp only [List.nil_append, pairsBy, Bool.and_eq_true, List.all_eq_true,
      decide_eq_true_eq] at h hy
    exact h.1 y hy
  | a :: s, h, y, hy => by
    simp only [List.cons_append, pairsBy, Bool.and_eq_true, List.all_eq_true,
      decide_eq_true_eq] at h
    simp only [List.cons_append, List.mem_cons] at hy
    rcases hy with rfl | hy
    · have := h.1 x (by simp)
      omega
    · exact pairsBy_split s h.2 y hy

/-- A failing pairwise check names two entries, by position, that fail. -/
theorem exists_pair_of_pairsBy_false {α : Type} {μ : α → Int} :
    ∀ l : List α, pairsBy μ l = false →
      ∃ s a m b t, l = s ++ a :: (m ++ b :: t) ∧ μ a + μ b < 0
  | [], h => by simp [pairsBy] at h
  | a :: l, h => by
    simp only [pairsBy, Bool.and_eq_false_iff, List.all_eq_false, decide_eq_true_eq] at h
    rcases h with ⟨b, hb, hneg⟩ | h
    · obtain ⟨m, t, rfl⟩ := List.append_of_mem hb
      exact ⟨[], a, m, b, t, by simp, by omega⟩
    · obtain ⟨s, a', m, b, t, rfl, hlt⟩ := exists_pair_of_pairsBy_false l h
      exact ⟨a :: s, a', m, b, t, by simp, hlt⟩

/-- A non-empty list has an entry whose weight is least. -/
theorem exists_min {α : Type} (μ : α → Int) :
    ∀ l : List α, l ≠ [] → ∃ x ∈ l, ∀ y ∈ l, μ x ≤ μ y
  | [], h => absurd rfl h
  | [a], _ => ⟨a, by simp, by simp⟩
  | a :: b :: l, _ => by
    obtain ⟨x, hx, hmin⟩ := exists_min μ (b :: l) (by simp)
    by_cases hax : μ a ≤ μ x
    · refine ⟨a, by simp, fun y hy => ?_⟩
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact Int.le_refl _
      · exact Int.le_trans hax (hmin y (by simpa using hy))
    · refine ⟨x, List.mem_cons_of_mem a hx, fun y hy => ?_⟩
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · omega
      · exact hmin y (by simpa using hy)

/-! ## The geometric core: many disks with one common point -/

/-- A clearance disk: centre `w` (the offset to cancel), allowed radius `c`,
worst-case wander `r` of the centre, and margin `m`, with `r + m ≤ c`. -/
structure Disk where
  wx : Int
  wy : Int
  r : Int
  c : Int
  m : Int

/-- **One placement for every disk.** If every centre lies within its wander
radius of the origin, every wander radius plus margin fits inside its clearance,
and every two margins sum to at least zero, there is a rational point `V / K`
inside every clearance disk. -/
theorem common_point (L : List Disk)
    (h : ∀ d ∈ L, nsq d.wx d.wy ≤ d.r * d.r ∧ 0 ≤ d.r ∧ 0 ≤ d.c ∧ d.r + d.m ≤ d.c)
    (hp : pairsBy Disk.m L = true) :
    ∃ K Vx Vy, 0 < K ∧ ∀ d ∈ L, nsq (K * d.wx - Vx) (K * d.wy - Vy) ≤ (K * d.c) * (K * d.c) := by
  by_cases hL : L = []
  · subst hL; exact ⟨1, 0, 0, by decide, by simp⟩
  obtain ⟨x, hx, hmin⟩ := exists_min Disk.m L hL
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hx
  have hpx := pairsBy_split s hp
  obtain ⟨xw, xr, xc, xm⟩ := h x hx
  -- The disk every other fit contains: radius ρ = max 0 (-m_min) about the origin.
  have hρ : 0 ≤ max 0 (-x.m) := Int.le_max_left _ _
  have hclose : nsq (x.wx - 0) (x.wy - 0) ≤ (x.c + max 0 (-x.m)) * (x.c + max 0 (-x.m)) := by
    simp only [Int.sub_zero]
    have : x.r ≤ x.c + max 0 (-x.m) := by have := Int.le_max_right 0 (-x.m); omega
    exact Int.le_trans xw (sq_le_sq xr this)
  obtain ⟨K, Vx, Vy, hK, h1, h2⟩ := meet2_of_close xc hρ hclose
  refine ⟨K, Vx, Vy, hK, fun d hd => ?_⟩
  simp only [List.mem_append, List.mem_cons] at hd
  have hother : d ∈ s ++ t → nsq (K * d.wx - Vx) (K * d.wy - Vy) ≤ (K * d.c) * (K * d.c) := by
    intro hdo
    have hin : d ∈ s ++ x :: t := by
      rcases List.mem_append.mp hdo with h' | h' <;> simp [h']
    obtain ⟨dw, dr, dc, dm⟩ := h d hin
    have hpair := hpx d hdo
    have hle := hmin d hin
    have hmρ : max 0 (-x.m) ≤ d.m := by
      rcases Int.le_total 0 x.m with h0 | h0
      · rw [Int.max_eq_left (by omega)]; omega
      · rw [Int.max_eq_right (by omega)]; omega
    have hKn : 0 ≤ K := Int.le_of_lt hK
    have hu : nsq (K * d.wx) (K * d.wy) ≤ (K * d.r) * (K * d.r) := by
      rw [nsq_scale]
      have := Int.mul_le_mul_of_nonneg_left dw (Int.mul_nonneg hKn hKn)
      have e : K * d.r * (K * d.r) = K * K * (d.r * d.r) := by grind
      rw [e]; exact this
    have hv : nsq Vx Vy ≤ (K * max 0 (-x.m)) * (K * max 0 (-x.m)) := by
      have := h2
      simp only [Int.mul_zero, Int.zero_sub] at this
      rwa [nsq_neg] at this
    have tri := nsq_sub_le (Int.mul_nonneg hKn dr) (Int.mul_nonneg hKn hρ) hu hv
    have hsum : K * d.r + K * max 0 (-x.m) ≤ K * d.c := by
      rw [← Int.mul_add]; exact Int.mul_le_mul_of_nonneg_left (by omega) hKn
    exact Int.le_trans tri (sq_le_sq (Int.add_nonneg (Int.mul_nonneg hKn dr)
      (Int.mul_nonneg hKn hρ)) hsum)
  rcases hd with hd | rfl | hd
  · exact hother (List.mem_append_left t hd)
  · exact h1
  · exact hother (List.mem_append_right s hd)

/-! ## Floating patterns -/

/-- Every pin clears its hole at maximum material. -/
def sizesOk (fs : List Fit) : Bool := fs.all fun f => decide (f.pin.hi ≤ f.hole.lo)

/-- Every two fits, by position, have VC margins summing to at least zero. -/
def pairsOk (fs : List Fit) : Bool := pairsBy Fit.margin fs

/-- **The exact design check for a floating pattern of any size.** -/
def ok (fs : List Fit) : Bool := sizesOk fs && pairsOk fs

/-- The per-fit rule: every fit passes its own virtual-condition check. -/
def okPerFit (fs : List Fit) : Bool := fs.all Fit.ok

/-- The per-fit rule is sufficient (and, from three features up, strictly
stronger than needed). -/
theorem ok_of_okPerFit {fs : List Fit} (hwf : ∀ f ∈ fs, f.Wf) (h : okPerFit fs = true) :
    ok fs = true := by
  simp only [okPerFit, List.all_eq_true] at h
  have hm : ∀ f ∈ fs, 0 ≤ f.margin := fun f hf => (Fit.ok_iff_margin f).mp (h f hf)
  simp only [ok, sizesOk, pairsOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro f hf
    obtain ⟨hH, hP, kH, kP⟩ := hwf f hf
    have := hm f hf
    unfold Fit.margin Feature.vc at this
    simp only [kH, kP] at this
    have := hH.2; have := hP.2; omega
  · -- every margin is non-negative, so every pair sums non-negative
    have : ∀ l : List Fit, (∀ f ∈ l, 0 ≤ f.margin) → pairsBy Fit.margin l = true := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons a l ih =>
        intro hl
        simp only [pairsBy, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
        exact ⟨fun b hb => by have := hl a (by simp); have := hl b (by simp [hb]); omega,
          ih (fun f hf => hl f (by simp [hf]))⟩
    exact this fs hm

/-- The pin part, placed at `t / N` relative to the hole part, puts every pin
in its hole. -/
def Assembled (fits : List (Fit × Part × Part)) : Prop :=
  ∃ N tx ty, 0 < N ∧ ∀ x ∈ fits, Assembles (scale N x.2.1) (place N tx ty x.2.2)

/-- **The design passes**: every pair of conforming parts assembles. A build
`bs` lists, for each fit, the hole and pin as made; each pattern conforms to its
group tolerance at some shift of its own. -/
def Passes (fs : List Fit) : Prop :=
  ∀ bs : List (Fit × Part × Part), bs.map (·.1) = fs →
    (∃ N tx ty, GroupConforms N tx ty (holesOf bs)) →
    (∃ N tx ty, GroupConforms N tx ty (pinsOf bs)) → Assembled bs

/-- The offset between a hole and its pin, in the frame where both patterns'
group shifts are cancelled, is within the two zones. -/
theorem pair_offset {fit : Fit} (hwf : fit.Wf) {h p : Part} {N1 t1x t1y N2 t2x t2y : Int}
    (hN1 : 0 < N1) (hN2 : 0 < N2)
    (hh1 : fit.hole.lo ≤ h.size) (hh2 : h.size ≤ fit.hole.hi)
    (hh3 : nsq (N1 * h.dx - t1x) (N1 * h.dy - t1y)
      ≤ (N1 * fit.hole.zone h.size) * (N1 * fit.hole.zone h.size))
    (hp1 : fit.pin.lo ≤ p.size) (hp2 : p.size ≤ fit.pin.hi)
    (hp3 : nsq (N2 * p.dx - t2x) (N2 * p.dy - t2y)
      ≤ (N2 * fit.pin.zone p.size) * (N2 * fit.pin.zone p.size)) :
    nsq (N1 * N2 * (h.dx - p.dx) - (N2 * t1x - N1 * t2x))
        (N1 * N2 * (h.dy - p.dy) - (N2 * t1y - N1 * t2y))
      ≤ (N1 * N2 * (fit.hole.zone h.size + fit.pin.zone p.size))
        * (N1 * N2 * (fit.hole.zone h.size + fit.pin.zone p.size)) := by
  obtain ⟨hwH, hwP, _, _⟩ := hwf
  have zH := Feature.zone_nonneg hwH hh1 hh2
  have zP := Feature.zone_nonneg hwP hp1 hp2
  have hN := Int.mul_pos hN1 hN2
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
  have e2 : N1 * N2 * fit.hole.zone h.size + N1 * N2 * fit.pin.zone p.size
      = N1 * N2 * (fit.hole.zone h.size + fit.pin.zone p.size) := by grind
  rw [e2] at tri
  exact tri

/-- **No false pass, any number of features.** -/
theorem assembled_of_ok {bs : List (Fit × Part × Part)} (hwf : ∀ x ∈ bs, x.1.Wf)
    (hok : ok (bs.map (·.1)) = true) {N1 t1x t1y N2 t2x t2y : Int}
    (hH : GroupConforms N1 t1x t1y (holesOf bs)) (hP : GroupConforms N2 t2x t2y (pinsOf bs)) :
    Assembled bs := by
  obtain ⟨hN1, hallH⟩ := hH
  obtain ⟨hN2, hallP⟩ := hP
  simp only [ok, Bool.and_eq_true, sizesOk, List.all_eq_true, List.mem_map,
    decide_eq_true_eq, pairsOk] at hok
  obtain ⟨hsz, hpr⟩ := hok
  have hM := Int.mul_pos hN1 hN2
  have hMn : 0 ≤ N1 * N2 := Int.le_of_lt hM
  let T0x := N2 * t1x - N1 * t2x
  let T0y := N2 * t1y - N1 * t2y
  let toDisk : Fit × Part × Part → Disk := fun x =>
    ⟨N1 * N2 * (x.2.1.dx - x.2.2.dx) - T0x, N1 * N2 * (x.2.1.dy - x.2.2.dy) - T0y,
     N1 * N2 * (x.1.hole.zone x.2.1.size + x.1.pin.zone x.2.2.size),
     N1 * N2 * (x.2.1.size - x.2.2.size), N1 * N2 * x.1.margin⟩
  have hdisk : ∀ d ∈ bs.map toDisk,
      nsq d.wx d.wy ≤ d.r * d.r ∧ 0 ≤ d.r ∧ 0 ≤ d.c ∧ d.r + d.m ≤ d.c := by
    intro d hd
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
    obtain ⟨a1, b1, c1⟩ := hallH (x.1.hole, x.2.1) (List.mem_map.mpr ⟨x, hx, rfl⟩)
    obtain ⟨a2, b2, c2⟩ := hallP (x.1.pin, x.2.2) (List.mem_map.mpr ⟨x, hx, rfl⟩)
    dsimp only at a1 b1 c1 a2 b2 c2
    have hw := hwf x hx
    obtain ⟨hwH, hwP, kH, kP⟩ := hw
    have zH := Feature.zone_nonneg hwH a1 b1
    have zP := Feature.zone_nonneg hwP a2 b2
    have bH := Feature.hole_zone_le kH a1
    have bP := Feature.pin_zone_le kP b2
    have hs := hsz x.1 ⟨x, hx, rfl⟩
    have hmg : x.1.hole.zone x.2.1.size + x.1.pin.zone x.2.2.size + x.1.margin
        ≤ x.2.1.size - x.2.2.size := by
      unfold Fit.margin Feature.vc; simp only [kH, kP]; omega
    refine ⟨pair_offset ⟨hwH, hwP, kH, kP⟩ hN1 hN2 a1 b1 c1 a2 b2 c2,
      Int.mul_nonneg hMn (by omega), Int.mul_nonneg hMn (by omega), ?_⟩
    show N1 * N2 * (x.1.hole.zone x.2.1.size + x.1.pin.zone x.2.2.size) + N1 * N2 * x.1.margin
      ≤ N1 * N2 * (x.2.1.size - x.2.2.size)
    rw [← Int.mul_add]; exact Int.mul_le_mul_of_nonneg_left hmg hMn
  have hpd : pairsBy Disk.m (bs.map toDisk) = true := by
    rw [pairsBy_map]
    have h0 : pairsBy (fun x : Fit × Part × Part => x.1.margin) bs = true := by
      have := hpr; rw [pairsBy_map] at this; exact this
    refine pairsBy_imp (fun a b hab => ?_) bs h0
    show 0 ≤ N1 * N2 * a.1.margin + N1 * N2 * b.1.margin
    rw [← Int.mul_add]; exact Int.mul_nonneg hMn hab
  obtain ⟨K, Vx, Vy, hK, hall⟩ := common_point (bs.map toDisk) hdisk hpd
  refine ⟨K * (N1 * N2), K * T0x + Vx, K * T0y + Vy, Int.mul_pos hK hM, fun x hx => ?_⟩
  have := hall (toDisk x) (List.mem_map.mpr ⟨x, hx, rfl⟩)
  have hs := hsz x.1 ⟨x, hx, rfl⟩
  obtain ⟨a1, _, _⟩ := hallH (x.1.hole, x.2.1) (List.mem_map.mpr ⟨x, hx, rfl⟩)
  obtain ⟨_, b2, _⟩ := hallP (x.1.pin, x.2.2) (List.mem_map.mpr ⟨x, hx, rfl⟩)
  dsimp only at a1 b2
  rw [assembles_place_iff (Int.mul_pos hK hM)]
  refine ⟨by omega, ?_⟩
  have ex : K * (N1 * N2) * (x.2.1.dx - x.2.2.dx) - (K * T0x + Vx)
      = K * (toDisk x).wx - Vx := by simp only [toDisk]; grind
  have ey : K * (N1 * N2) * (x.2.1.dy - x.2.2.dy) - (K * T0y + Vy)
      = K * (toDisk x).wy - Vy := by simp only [toDisk]; grind
  have ec : K * (N1 * N2) * (x.2.1.size - x.2.2.size) = K * (toDisk x).c := by
    simp only [toDisk]; grind
  rw [ex, ey, ec]
  exact this

/-- An at-maximum-material build at true position for one fit. -/
def mmcBuild (f : Fit) : Fit × Part × Part := (f, ⟨f.hole.lo, 0, 0⟩, ⟨f.pin.hi, 0, 0⟩)

theorem mmcBuild_accepts {f : Fit} (hwf : f.Wf) :
    f.hole.Accepts (mmcBuild f).2.1 ∧ f.pin.Accepts (mmcBuild f).2.2 := by
  obtain ⟨hH, hP, _, _⟩ := hwf
  refine ⟨⟨Int.le_refl _, hH.1, ?_⟩, ⟨hP.1, Int.le_refl _, ?_⟩⟩
  · simp only [mmcBuild, nsq, Int.mul_zero, Int.add_zero]; exact sq_nonneg _
  · simp only [mmcBuild, nsq, Int.mul_zero, Int.add_zero]; exact sq_nonneg _

theorem map_fst_mmcBuild : ∀ l : List Fit, (l.map mmcBuild).map (·.1) = l
  | [] => rfl
  | a :: l => by simp only [List.map]; rw [map_fst_mmcBuild l]; rfl

/-- Builds whose every feature conforms at its own true position conform as
groups too. -/
theorem groups_of_accepts {bs : List (Fit × Part × Part)}
    (h : ∀ x ∈ bs, x.1.hole.Accepts x.2.1 ∧ x.1.pin.Accepts x.2.2) :
    GroupConforms 1 0 0 (holesOf bs) ∧ GroupConforms 1 0 0 (pinsOf bs) := by
  constructor
  · apply groupConforms_of_accepts
    intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; exact (h x hx).1
  · apply groupConforms_of_accepts
    intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; exact (h x hx).2

/-- **No false fail, any number of features.** If the check fails, there is a
build, every feature conforming at its own true position, that no slide of the
pin part assembles. -/
theorem exists_blocked_of_not_ok {fs : List Fit} (hwf : ∀ f ∈ fs, f.Wf) (hok : ok fs = false) :
    ∃ bs : List (Fit × Part × Part), bs.map (·.1) = fs ∧
      (∀ x ∈ bs, x.1.hole.Accepts x.2.1 ∧ x.1.pin.Accepts x.2.2) ∧ ¬ Assembled bs := by
  simp only [ok, Bool.and_eq_false_iff] at hok
  rcases hok with hs | hp
  · -- A pin larger than its hole at maximum material.
    simp only [sizesOk, List.all_eq_false, decide_eq_true_eq] at hs
    obtain ⟨a, ha, hlt⟩ := hs
    refine ⟨fs.map mmcBuild, map_fst_mmcBuild fs, fun x hx => ?_, ?_⟩
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx; exact mmcBuild_accepts (hwf f hf)
    · rintro ⟨N, tx, ty, hN, hall⟩
      have := hall (mmcBuild a) (List.mem_map.mpr ⟨a, ha, rfl⟩)
      rw [assembles_place_iff hN] at this
      simp only [mmcBuild] at this
      omega
  · -- Two fits whose margins cannot cover each other.
    obtain ⟨s, a, m, b, t, rfl, hlt⟩ := exists_pair_of_pairsBy_false fs hp
    have hwa := hwf a (by simp)
    have hwb := hwf b (by simp)
    have hm2 : Mate2.ok ⟨"", a, b⟩ = false := by
      simp only [Mate2.ok, decide_eq_false_iff_not]; omega
    obtain ⟨h1, p1, h2, p2, ah1, ap1, ah2, ap2, hblk⟩ :=
      Mate2.exists_blocked_of_not_ok (m := ⟨"", a, b⟩) ⟨hwa, hwb⟩ hm2
    refine ⟨s.map mmcBuild ++ (a, h1, p1) :: (m.map mmcBuild ++ (b, h2, p2) :: t.map mmcBuild),
      by simp only [List.map_append, List.map_cons, map_fst_mmcBuild], fun x hx => ?_, ?_⟩
    · simp only [List.mem_append, List.mem_cons, List.mem_map] at hx
      rcases hx with ⟨f, hf, rfl⟩ | rfl | ⟨f, hf, rfl⟩ | rfl | ⟨f, hf, rfl⟩
      · exact mmcBuild_accepts (hwf f (by simp [hf]))
      · exact ⟨ah1, ap1⟩
      · exact mmcBuild_accepts (hwf f (by simp [hf]))
      · exact ⟨ah2, ap2⟩
      · exact mmcBuild_accepts (hwf f (by simp [hf]))
    · rintro ⟨N, tx, ty, hN, hall⟩
      exact hblk ⟨N, tx, ty, hN, hall (a, h1, p1) (by simp), hall (b, h2, p2) (by simp)⟩

/-- **Exact, for patterns of any size.** -/
theorem passes_iff_ok {fs : List Fit} (hwf : ∀ f ∈ fs, f.Wf) : Passes fs ↔ ok fs = true := by
  constructor
  · intro hpass
    cases hok : ok fs
    · obtain ⟨bs, hmap, hacc, hblk⟩ := exists_blocked_of_not_ok hwf hok
      obtain ⟨gH, gP⟩ := groups_of_accepts hacc
      exact absurd (hpass bs hmap ⟨1, 0, 0, gH⟩ ⟨1, 0, 0, gP⟩) hblk
    · rfl
  · intro hok bs hmap ⟨N1, t1x, t1y, hH⟩ ⟨N2, t2x, t2y, hP⟩
    subst hmap
    exact assembled_of_ok (fun x hx => hwf x.1 (List.mem_map.mpr ⟨x, hx, rfl⟩)) hok hH hP

end Pattern
end TolStack
