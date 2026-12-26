/-
# TolStack.Implicit

Stage 1H: vector loops whose closure has no closed form.

Stage 1F certifies a loop output that can be written as a ratio of polynomials.
Most real loops cannot. A four-bar linkage's output angle is a root of a
quadratic, so it involves a square root; a ball resting on two rollers of
different sizes is the same. What such a loop does have is a closure
residual: a polynomial `F(x, y)` in the toleranced inputs `x` and the unknown
output `y` that is zero exactly when the parts fit together.

**The certificate.** Fix a branch, a range `[Ylo, Yhi]` of the unknown that
the assembly can physically take, and a claimed band `[lo, hi]` inside it.
Three interval checks, each a split tree checked by `Interval.checkPosC`
(plain interval bounds, or the centred bound of `TolStack.Centered`, on each
leaf):

* `F < 0` whenever `y ∈ [Ylo, lo]`,
* `F > 0` whenever `y ∈ [hi, Yhi]`,
* the divided difference `(F(x, y₂) - F(x, y₁)) / (y₂ - y₁)` is positive
  whenever `y₁, y₂ ∈ [lo, hi]`.

This is the one-dimensional form of the interval Newton test: a sign change
brackets the root and a derivative bound that excludes zero makes it unique.
The divided difference stands in for the derivative so that nothing needs a
mean value theorem: it is built from `F` by `Expr.dd`, and `dd_identity` is a
purely algebraic statement about it.

**What is proved,** at every rational point of the tolerance box:

* `closure_mem_band`: every closure on the branch lies strictly inside
  `(lo, hi)`;
* `closure_unique`: a build has at most one closure on the branch;
* `bracket`: for every build, `F` is negative at `y = lo` and positive at
  `y = hi`;
* `closure_lt` and `closure_gt`: a build with `F > 0` at some `v` in the
  band has its closure below `v`, and one with `F < 0` above. Integer
  witness builds use these to show each end of the band is attained to a
  stated resolution.

The one paper step: that a closure exists at all, for a real build, follows
from `bracket` by the intermediate value theorem, which needs the reals. See
LIMITATIONS.md. Newton's method appears only in the Python search for a band;
Lean never sees it.
-/

import TolStack.Centered

namespace TolStack

namespace Implicit

open Interval

/-- An integer build lies in a box of inputs. -/
def inputsIn (bx : Box) (w : List Int) : Bool :=
  (List.range bx.length).all fun i => decide ((bget bx i).lo ≤ pget w i ∧ pget w i ≤ (bget bx i).hi)

/-- One box of inputs sits inside another, coordinate by coordinate. -/
def boxSub (inner outer : Box) : Bool :=
  (List.range inner.length).all fun i =>
    decide ((bget outer i).lo ≤ (bget inner i).lo ∧ (bget inner i).hi ≤ (bget outer i).hi)

/-! ## Implicit loops -/

/-- A loop closed by `F = 0`. Variables `0 … bx.length - 1` are the toleranced
inputs and the unknown, which is variable `y`; its interval in `bx` is the
branch, the range the assembly can physically take. -/
structure Loop where
  F : Expr
  bx : Box
  y : Nat
  deriving Repr, Inhabited

/-- A band certificate: a split tree for each of the three checks. -/
structure Cert3 where
  below : Cert
  above : Cert
  mono : Cert
  deriving Repr, Inhabited

namespace Loop

/-- The fresh variable holding the second value of the unknown. -/
def y2 (L : Loop) : Nat := L.bx.length

/-- Branch below the band, `y ∈ [Ylo, lo]`. -/
def belowBox (L : Loop) (lo : Int) : Box := bset L.bx L.y ⟨(bget L.bx L.y).lo, lo⟩

/-- Branch above the band, `y ∈ [hi, Yhi]`. -/
def aboveBox (L : Loop) (hi : Int) : Box := bset L.bx L.y ⟨hi, (bget L.bx L.y).hi⟩

/-- The band, for one value of the unknown. -/
def bandBox (L : Loop) (lo hi : Int) : Box := bset L.bx L.y ⟨lo, hi⟩

/-- The band, for two values of the unknown, the second in variable `y2`. -/
def pairBox (L : Loop) (lo hi : Int) : Box := L.bandBox lo hi ++ [⟨lo, hi⟩]

/-- The divided difference of the residual in the unknown. -/
def slope (L : Loop) : Expr := L.F.dd L.y L.y2

/-- **The checker.** Well formed (the unknown is a box variable, the band
sits inside the branch, `F` does not mention the fresh variable), then the
three interval checks. -/
def check (L : Loop) (lo hi : Int) (c : Cert3) : Bool :=
  decide (L.y < L.bx.length) && decide ((bget L.bx L.y).lo ≤ lo) && decide (lo ≤ hi) &&
  decide (hi ≤ (bget L.bx L.y).hi) && L.F.avoids L.y2 &&
  checkPosC (.neg L.F) (L.belowBox lo) c.below && checkPosC L.F (L.aboveBox hi) c.above &&
  checkPosC L.slope (L.pairBox lo hi) c.mono

/-- A closure: a rational point `n / q` of the box at which the loop closes. -/
def Closes (L : Loop) (q : Int) (n : List Int) : Prop :=
  0 < q ∧ InBox q L.bx n ∧ L.F.evalS q n = 0

structure Facts (L : Loop) (lo hi : Int) : Prop where
  hy : L.y < L.bx.length
  hlo : (bget L.bx L.y).lo ≤ lo
  hlh : lo ≤ hi
  hhi : hi ≤ (bget L.bx L.y).hi
  hav : L.F.avoids L.y2 = true
  below : ∀ q n, 0 < q → InBox q (L.belowBox lo) n → 0 < (Expr.neg L.F).evalS q n
  above : ∀ q n, 0 < q → InBox q (L.aboveBox hi) n → 0 < L.F.evalS q n
  mono : ∀ q n, 0 < q → InBox q (L.pairBox lo hi) n → 0 < L.slope.evalS q n

/-- The cheap part of `check`: the loop and band are well formed. -/
def wellFormed (L : Loop) (lo hi : Int) : Bool :=
  decide (L.y < L.bx.length) && decide ((bget L.bx L.y).lo ≤ lo) && decide (lo ≤ hi) &&
  decide (hi ≤ (bget L.bx L.y).hi) && L.F.avoids L.y2

/-- The same facts from the four parts of `check` proved separately, so that
each interval check is its own kernel computation. -/
theorem facts_of_parts {L : Loop} {lo hi : Int} {cb ca cm : Cert} (hw : L.wellFormed lo hi = true)
    (hb : checkPosC (.neg L.F) (L.belowBox lo) cb = true) (ha : checkPosC L.F (L.aboveBox hi) ca = true)
    (hm : checkPosC L.slope (L.pairBox lo hi) cm = true) : L.Facts lo hi := by
  simp only [wellFormed, Bool.and_eq_true, decide_eq_true_eq] at hw
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hw
  exact ⟨h1, h2, h3, h4, h5, fun q n hq hn => checkPosC_sound hq _ cb hb hn,
    fun q n hq hn => checkPosC_sound hq _ ca ha hn,
    fun q n hq hn => checkPosC_sound hq _ cm hm hn⟩

theorem facts_of_check {L : Loop} {lo hi : Int} {c : Cert3} (h : L.check lo hi c = true) :
    L.Facts lo hi := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  exact ⟨h1, h2, h3, h4, h5, fun q n hq hn => checkPosC_sound hq _ c.below h6 hn,
    fun q n hq hn => checkPosC_sound hq _ c.above h7 hn,
    fun q n hq hn => checkPosC_sound hq _ c.mono h8 hn⟩

/-! ## What a certificate proves -/

theorem pos_of_mul_eq_pos {x p y : Int} (hp : 0 < p) (hy : 0 < y) (h : x * p = y) : 0 < x := by
  rcases Int.lt_or_le 0 x with hx | hx
  · exact hx
  · have := Int.mul_le_mul_of_nonneg_right hx (Int.le_of_lt hp)
    rw [Int.zero_mul, h] at this
    omega

variable {L : Loop} {lo hi : Int}

/-- **Every closure on the branch lies strictly inside the band.** -/
theorem closure_mem_band (hf : L.Facts lo hi) {q : Int} {n : List Int} (hc : L.Closes q n) :
    q * lo < pget n L.y ∧ pget n L.y < q * hi := by
  obtain ⟨hq, hn, h0⟩ := hc
  constructor
  · rcases Int.lt_or_le (q * lo) (pget n L.y) with h | h
    · exact h
    · have hb : InBox q (L.belowBox lo) n := inBox_bset hn hf.hy ⟨(hn L.y).1, h⟩
      have := hf.below q n hq hb
      simp only [Expr.evalS, h0] at this
      omega
  · rcases Int.lt_or_le (pget n L.y) (q * hi) with h | h
    · exact h
    · have hb : InBox q (L.aboveBox hi) n := inBox_bset hn hf.hy ⟨h, (hn L.y).2⟩
      have := hf.above q n hq hb
      omega

/-- **The bracket.** For every build, the residual is negative with the
unknown at the low end of the band and positive at the high end. By the
intermediate value theorem (a paper step) every real build therefore has a
closure inside the band. -/
theorem bracket (hf : L.Facts lo hi) {q : Int} {n : List Int} (hq : 0 < q) (hn : InBox q L.bx n) :
    L.F.evalS q (pset n L.y (q * lo)) < 0 ∧ 0 < L.F.evalS q (pset n L.y (q * hi)) := by
  have hq0 : 0 ≤ q := Int.le_of_lt hq
  constructor
  · have hb : InBox q (L.belowBox lo) (pset n L.y (q * lo)) := by
      intro k
      by_cases hk : k = L.y
      · subst hk
        simp only [Loop.belowBox, bget_bset_eq L.bx _ hf.hy, pget_pset_eq]
        exact ⟨Int.mul_le_mul_of_nonneg_left hf.hlo hq0, Int.le_refl _⟩
      · simp only [Loop.belowBox, bget_bset_ne L.bx hk, pget_pset_ne n _ hk]
        exact hn k
    have := hf.below q _ hq hb
    simp only [Expr.evalS] at this
    omega
  · have hb : InBox q (L.aboveBox hi) (pset n L.y (q * hi)) := by
      intro k
      by_cases hk : k = L.y
      · subst hk
        simp only [Loop.aboveBox, bget_bset_eq L.bx _ hf.hy, pget_pset_eq]
        exact ⟨Int.le_refl _, Int.mul_le_mul_of_nonneg_left hf.hhi hq0⟩
      · simp only [Loop.aboveBox, bget_bset_ne L.bx hk, pget_pset_ne n _ hk]
        exact hn k
    exact hf.above q _ hq hb

/-- **Monotone across the band.** Two points of the band with the same
inputs: the one with the larger unknown has the larger residual. -/
theorem mono (hf : L.Facts lo hi) {q : Int} {n₁ n₂ : List Int} (hq : 0 < q)
    (h₁ : InBox q (L.bandBox lo hi) n₁) (h₂ : InBox q (L.bandBox lo hi) n₂)
    (hx : ∀ k, k ≠ L.y → pget n₁ k = pget n₂ k) (hlt : pget n₁ L.y < pget n₂ L.y) :
    L.F.evalS q n₁ < L.F.evalS q n₂ := by
  have hlen : (L.bandBox lo hi).length = L.y2 := by simp [Loop.bandBox, length_bset, Loop.y2]
  have hyy : L.y ≠ L.y2 := by simp only [Loop.y2]; have := hf.hy; omega
  let m := pset n₁ L.y2 (pget n₂ L.y)
  have hm : InBox q (L.pairBox lo hi) m := by
    intro k
    rcases Nat.lt_or_ge k L.y2 with hk | hk
    · simp only [Loop.pairBox]
      rw [bget_append_lt _ _ k (by omega), pget_pset_ne n₁ _ (by omega)]
      exact h₁ k
    · simp only [Loop.pairBox]
      rw [bget_append_ge _ _ k (by omega), hlen]
      rcases Nat.eq_or_lt_of_le hk with he | hgt
      · subst he
        have hmy : pget m L.y2 = pget n₂ L.y := pget_pset_eq _ _ _
        simp only [Nat.sub_self, bget]
        rw [hmy]
        have := h₂ L.y
        simp only [Loop.bandBox, bget_bset_eq L.bx _ hf.hy] at this
        exact this
      · have hz : bget [(⟨lo, hi⟩ : Iv)] (k - L.y2) = ⟨0, 0⟩ :=
          bget_of_ge _ _ (by simp; omega)
        rw [hz, pget_pset_ne n₁ _ (by omega)]
        have := h₁ k
        rw [bget_of_ge _ k (by omega)] at this
        exact this
  have hid := Expr.dd_identity L.y L.y2 q m L.F
  have hs : (L.F.subst L.y L.y2).evalS q m = L.F.evalS q n₂ :=
    Expr.evalS_subst L.y L.y2 q (pget_pset_eq _ _ _)
      (fun k hk1 hk2 => by rw [pget_pset_ne n₁ _ hk2]; exact hx k hk1) L.F hf.hav
  have hc : L.F.evalS q m = L.F.evalS q n₁ :=
    Expr.evalS_congr L.y2 q (fun k hk => pget_pset_ne n₁ _ hk) L.F hf.hav
  rw [hs, hc, pget_pset_eq, pget_pset_ne n₁ _ hyy] at hid
  have hS := hf.mono q m hq hm
  have hpos : 0 < (pget n₂ L.y - pget n₁ L.y) * (L.F.dd L.y L.y2).evalS q m * qp q L.F.deg :=
    Int.mul_pos (Int.mul_pos (by omega) hS) (qp_pos hq _)
  have := pos_of_mul_eq_pos (qp_pos hq _) hpos hid
  omega

theorem inBox_band (hf : L.Facts lo hi) {q : Int} {n : List Int} (hc : L.Closes q n) :
    InBox q (L.bandBox lo hi) n := by
  have hb := closure_mem_band hf hc
  exact inBox_bset hc.2.1 hf.hy ⟨Int.le_of_lt hb.1, Int.le_of_lt hb.2⟩

/-- **At most one closure per build.** Two closures with the same inputs
(over a common denominator, which any two rational points have) put the
unknown at the same value. -/
theorem closure_unique (hf : L.Facts lo hi) {q : Int} {n₁ n₂ : List Int}
    (h₁ : L.Closes q n₁) (h₂ : L.Closes q n₂) (hx : ∀ k, k ≠ L.y → pget n₁ k = pget n₂ k) :
    pget n₁ L.y = pget n₂ L.y := by
  have b₁ := inBox_band hf h₁
  have b₂ := inBox_band hf h₂
  rcases Int.lt_trichotomy (pget n₁ L.y) (pget n₂ L.y) with h | h | h
  · have := mono hf h₁.1 b₁ b₂ hx h; rw [h₁.2.2, h₂.2.2] at this; omega
  · exact h
  · have := mono hf h₁.1 b₂ b₁ (fun k hk => (hx k hk).symm) h
    rw [h₁.2.2, h₂.2.2] at this; omega

/-- The residual at the rational point whose inputs are an integer build
`w` read over denominator `q`, with the unknown at `v`, has the sign of the
residual at the integer point. -/
theorem evalS_build {q : Int} {n w : List Int} {v : Int} (y : Nat)
    (hx : ∀ k, k ≠ y → pget n k = q * pget w k) (F : Expr) :
    F.evalS q (pset n y (q * v)) = qp q F.deg * F.eval (pset w y v) := by
  have he : ∀ k, pget (pset n y (q * v)) k = pget (pscale q (pset w y v)) k := by
    intro k
    rw [pget_pscale]
    by_cases hk : k = y
    · subst hk; simp [pget_pset_eq]
    · rw [pget_pset_ne n _ hk, pget_pset_ne w _ hk]; exact hx k hk
  rw [Expr.evalS_ext q he F]
  have := Expr.evalS_scale q 1 (pset w y v) F
  rw [Int.mul_one] at this
  rw [this, Expr.evalS_one]

theorem qp_mul_pos_iff {q x : Int} (hq : 0 < q) (k : Nat) : 0 < qp q k * x ↔ 0 < x := by
  constructor
  · intro h
    exact pos_of_mul_eq_pos (qp_pos hq k) h (Int.mul_comm _ _)
  · intro h; exact Int.mul_pos (qp_pos hq k) h

/-- **A witness from below.** If an integer build has a positive residual
with the unknown at `v` in the band, every closure of that build, at any
denominator, has the unknown below `v`. -/
theorem closure_lt (hf : L.Facts lo hi) {w : List Int} {v : Int} (hv : lo ≤ v ∧ v ≤ hi)
    (hw : 0 < L.F.eval (pset w L.y v)) {q : Int} {n : List Int} (hc : L.Closes q n)
    (hx : ∀ k, k ≠ L.y → pget n k = q * pget w k) : pget n L.y < q * v := by
  have hq := hc.1
  have hp : 0 < L.F.evalS q (pset n L.y (q * v)) := by
    rw [evalS_build L.y hx L.F]; exact (qp_mul_pos_iff hq _).2 hw
  rcases Int.lt_or_le (pget n L.y) (q * v) with h | h
  · exact h
  · exfalso
    rcases Int.lt_or_eq_of_le h with h | h
    · have hpb : InBox q (L.bandBox lo hi) (pset n L.y (q * v)) := by
        intro k
        by_cases hk : k = L.y
        · subst hk
          simp only [Loop.bandBox, bget_bset_eq L.bx _ hf.hy, pget_pset_eq]
          exact ⟨Int.mul_le_mul_of_nonneg_left hv.1 (Int.le_of_lt hq),
            Int.mul_le_mul_of_nonneg_left hv.2 (Int.le_of_lt hq)⟩
        · simp only [Loop.bandBox, bget_bset_ne L.bx hk, pget_pset_ne n _ hk]
          exact hc.2.1 k
      have := mono hf hq hpb (inBox_band hf hc)
        (fun k hk => pget_pset_ne n _ hk) (by rw [pget_pset_eq]; exact h)
      rw [hc.2.2] at this; omega
    · have he : ∀ k, pget (pset n L.y (q * v)) k = pget n k := by
        intro k
        by_cases hk : k = L.y
        · subst hk; rw [pget_pset_eq, h]
        · exact pget_pset_ne n _ hk
      rw [Expr.evalS_ext q he, hc.2.2] at hp
      omega

/-- **A witness from above.** A negative residual at `v` puts every closure
of that build above `v`. -/
theorem closure_gt (hf : L.Facts lo hi) {w : List Int} {v : Int} (hv : lo ≤ v ∧ v ≤ hi)
    (hw : L.F.eval (pset w L.y v) < 0) {q : Int} {n : List Int} (hc : L.Closes q n)
    (hx : ∀ k, k ≠ L.y → pget n k = q * pget w k) : q * v < pget n L.y := by
  have hq := hc.1
  have hp : 0 < - L.F.evalS q (pset n L.y (q * v)) := by
    rw [evalS_build L.y hx L.F, ← Int.mul_neg]; exact (qp_mul_pos_iff hq _).2 (by omega)
  rcases Int.lt_or_le (q * v) (pget n L.y) with h | h
  · exact h
  · exfalso
    rcases Int.lt_or_eq_of_le h with h | h
    · have hpb : InBox q (L.bandBox lo hi) (pset n L.y (q * v)) := by
        intro k
        by_cases hk : k = L.y
        · subst hk
          simp only [Loop.bandBox, bget_bset_eq L.bx _ hf.hy, pget_pset_eq]
          exact ⟨Int.mul_le_mul_of_nonneg_left hv.1 (Int.le_of_lt hq),
            Int.mul_le_mul_of_nonneg_left hv.2 (Int.le_of_lt hq)⟩
        · simp only [Loop.bandBox, bget_bset_ne L.bx hk, pget_pset_ne n _ hk]
          exact hc.2.1 k
      have := mono hf hq (inBox_band hf hc) hpb
        (fun k hk => (pget_pset_ne n _ hk).symm) (by rw [pget_pset_eq]; exact h)
      rw [hc.2.2] at this; omega
    · have he : ∀ k, pget (pset n L.y (q * v)) k = pget n k := by
        intro k
        by_cases hk : k = L.y
        · subst hk; rw [pget_pset_eq, h]
        · exact pget_pset_ne n _ hk
      rw [Expr.evalS_ext q he, hc.2.2] at hp
      omega

/-- **A design window met**: every closure lies inside any window that
contains the band. -/
theorem closure_mem_window (hf : L.Facts lo hi) {wlo whi : Int} (h1 : wlo ≤ lo) (h2 : hi ≤ whi)
    {q : Int} {n : List Int} (hc : L.Closes q n) : q * wlo < pget n L.y ∧ pget n L.y < q * whi := by
  have hb := closure_mem_band hf hc
  have a := Int.mul_le_mul_of_nonneg_left h1 (Int.le_of_lt hc.1)
  have b := Int.mul_le_mul_of_nonneg_left h2 (Int.le_of_lt hc.1)
  omega

/-- The band at integer points, in ordinary arithmetic: an integer build
that closes the loop has its unknown strictly inside `(lo, hi)`. -/
theorem band_int (hf : L.Facts lo hi) {n : List Int}
    (hn : ∀ i, (bget L.bx i).lo ≤ pget n i ∧ pget n i ≤ (bget L.bx i).hi)
    (h0 : L.F.eval n = 0) : lo < pget n L.y ∧ pget n L.y < hi := by
  have hc : L.Closes 1 n := ⟨by decide, inBox_one hn, by rw [Expr.evalS_one]; exact h0⟩
  have := closure_mem_band hf hc
  omega

end Loop

end Implicit
end TolStack
