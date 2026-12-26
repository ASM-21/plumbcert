/-
# TolStack.Coupled

Stage 1I: vector loops with two coupled unknowns.

A four-bar with both its coupler angle and its rocker angle unknown closes by
two residuals, the two components of the loop: `F₁ = F₂ = 0`. Each involves
both unknowns, so neither can be solved for alone, and Stage 1H's one-residual
certificate does not apply.

**The band.** An exclusion tree over the branch box: every leaf either lies
inside the claimed band box, or carries an expression from a fixed list, each
of which vanishes at every closure (the residuals, their negatives, and two
integer combinations `G = C F`), that is positive on the leaf. No closure can
be in such a leaf, so every closure lies in the band (`closure_mem_band`).

**Uniqueness.** Two closures with the same inputs, `y` and `y'`. Change the
first unknown, then the second: by `dd_identity` twice, each residual changes
by `h₁ · Gᵢ₁ + h₂ · Gᵢ₂` with `h = y' - y` and `Gᵢⱼ` divided differences,
all evaluated at one point that holds both closures. Both changes are zero,
so `h` solves a 2 by 2 linear system. If its determinant keeps one sign on
every leaf of a tree over pairs of points in the band, `h = 0`
(`closure_unique`). This is the two-dimensional interval Newton test for
uniqueness, again with slopes in place of derivatives.

**Existence,** for an integer build, is the Poincaré–Miranda theorem applied
to sign conditions on the faces of a small box (`Miranda`), which Lean checks.
The theorem itself, like the intermediate value theorem in Stage 1H, needs the
reals and is a paper step. `combo_zero_inv` makes the combinations exactly as
good as the residuals there: when `det C ≠ 0`, `G = 0` forces `F = 0`.
-/
import TolStack.Implicit

namespace TolStack
namespace Interval

/-! ## A tree checker with any leaf test -/

/-- Split tree with a leaf test `t`. -/
def checkTree (t : Box → Bool) : Box → Cert → Bool
  | bx, .leaf => t bx
  | bx, .split i m l r => checkTree t (lower bx i m) l && checkTree t (upper bx i m) r

/-- A point of the box lies in some leaf whose test passed. -/
theorem checkTree_sound {t : Box → Bool} {q : Int} :
    ∀ (bx : Box) (c : Cert) {n : List Int}, checkTree t bx c = true → InBox q bx n →
      ∃ b, t b = true ∧ InBox q b n
  | bx, .leaf, _, h, hn => ⟨bx, h, hn⟩
  | bx, .split i m l r, n, h, hn => by
    simp only [checkTree, Bool.and_eq_true] at h
    rcases inBox_halves hn i m with h' | h'
    · exact checkTree_sound _ l h.1 h'
    · exact checkTree_sound _ r h.2 h'

theorem checkTree_split {t : Box → Bool} {bx : Box} {i : Nat} {m : Int} {l r : Cert}
    (hl : checkTree t (lower bx i m) l = true) (hr : checkTree t (upper bx i m) r = true) :
    checkTree t bx (.split i m l r) = true := by
  simp only [checkTree, hl, hr, Bool.and_self]

/-! ## Variables below a bound -/

namespace Expr

/-- Every variable of `e` is below `L`. -/
def vlt (L : Nat) : Expr → Bool
  | const _ => true
  | var k => decide (k < L)
  | add a b => a.vlt L && b.vlt L
  | neg a => a.vlt L
  | mul a b => a.vlt L && b.vlt L

theorem avoids_of_vlt {L j : Nat} (hj : L ≤ j) : ∀ e : Expr, e.vlt L = true → e.avoids j = true
  | const _, _ => rfl
  | var k, h => by
    simp only [vlt, decide_eq_true_eq] at h
    simp only [avoids, bne_iff_ne, ne_eq]; omega
  | add a b, h => by
    simp only [vlt, Bool.and_eq_true] at h
    simp only [avoids, avoids_of_vlt hj a h.1, avoids_of_vlt hj b h.2, Bool.and_self]
  | neg a, h => by simp only [vlt] at h; simp only [avoids, avoids_of_vlt hj a h]
  | mul a b, h => by
    simp only [vlt, Bool.and_eq_true] at h
    simp only [avoids, avoids_of_vlt hj a h.1, avoids_of_vlt hj b h.2, Bool.and_self]

theorem avoids_subst {i k j : Nat} (hkj : k ≠ j) : ∀ e : Expr, e.avoids j = true → (e.subst i k).avoids j = true
  | const _, _ => rfl
  | var v, h => by
    simp only [avoids, bne_iff_ne, ne_eq] at h
    by_cases hv : v = i
    · simp [subst, hv, avoids, hkj]
    · simp [subst, hv, avoids, h]
  | add a b, h => by
    simp only [avoids, Bool.and_eq_true] at h
    simp only [subst, avoids, avoids_subst hkj a h.1, avoids_subst hkj b h.2, Bool.and_self]
  | neg a, h => by simp only [avoids] at h; simp only [subst, avoids, avoids_subst hkj a h]
  | mul a b, h => by
    simp only [avoids, Bool.and_eq_true] at h
    simp only [subst, avoids, avoids_subst hkj a h.1, avoids_subst hkj b h.2, Bool.and_self]

theorem evalS_congr_lt {L : Nat} (q : Int) {m n : List Int} (hk : ∀ k, k < L → pget m k = pget n k) :
    ∀ e : Expr, e.vlt L = true → e.evalS q m = e.evalS q n
  | const _, _ => rfl
  | var k, h => by
    simp only [vlt, decide_eq_true_eq] at h
    simp [evalS, hk k h]
  | add a b, h => by
    simp only [vlt, Bool.and_eq_true] at h
    simp only [evalS, evalS_congr_lt q hk a h.1, evalS_congr_lt q hk b h.2]
  | neg a, h => by simp only [vlt] at h; simp only [evalS, evalS_congr_lt q hk a h]
  | mul a b, h => by
    simp only [vlt, Bool.and_eq_true] at h
    simp only [evalS, evalS_congr_lt q hk a h.1, evalS_congr_lt q hk b h.2]

end Expr

/-- A product of two scaled intervals lies in the scaled corner range. -/
theorem prod_bounds {x y c d xl xh yl yh : Int} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hx : c * xl ≤ x ∧ x ≤ c * xh) (hy : d * yl ≤ y ∧ y ≤ d * yh) :
    c * d * min4 (xl * yl) (xl * yh) (xh * yl) (xh * yh) ≤ x * y ∧
    x * y ≤ c * d * max4 (xl * yl) (xl * yh) (xh * yl) (xh * yh) := by
  have cr := corner hx.1 hx.2 hy.1 hy.2
  have hcd : 0 ≤ c * d := Int.mul_nonneg hc hd
  have e : ∀ u v : Int, c * u * (d * v) = c * d * (u * v) := by
    intro u v; simp only [Int.mul_assoc, Int.mul_left_comm]
  simp only [e] at cr
  rw [min4_mul hcd, max4_mul hcd] at cr
  exact cr

end Interval

namespace Coupled

open Interval Expr

/-! ## Combinations of residuals -/

/-- `c₁ f₁ + c₂ f₂`. -/
def lincomb (c₁ : Int) (f₁ : Expr) (c₂ : Int) (f₂ : Expr) : Expr :=
  .add (.mul (.const c₁) f₁) (.mul (.const c₂) f₂)

theorem lincomb_zero {q : Int} {n : List Int} {f₁ f₂ : Expr} (c₁ c₂ : Int)
    (h₁ : f₁.evalS q n = 0) (h₂ : f₂.evalS q n = 0) : (lincomb c₁ f₁ c₂ f₂).evalS q n = 0 := by
  simp [lincomb, evalS, h₁, h₂]

theorem lincomb_eval {q : Int} {n : List Int} {f₁ f₂ : Expr} (c₁ c₂ : Int) :
    (lincomb c₁ f₁ c₂ f₂).evalS q n
      = qp q (max f₁.deg f₂.deg - f₁.deg) * (c₁ * f₁.evalS q n)
        + qp q (max f₁.deg f₂.deg - f₂.deg) * (c₂ * f₂.evalS q n) := by
  simp [lincomb, evalS, deg]

/-- **A combination with an invertible matrix loses nothing.** If
`c₁₁ c₂₂ ≠ c₁₂ c₂₁`, the two combinations vanish only where both residuals do. -/
theorem combo_zero_inv {q : Int} {n : List Int} {f₁ f₂ : Expr} {c₁₁ c₁₂ c₂₁ c₂₂ : Int}
    (hq : 0 < q) (hdet : c₁₁ * c₂₂ - c₁₂ * c₂₁ ≠ 0)
    (h₁ : (lincomb c₁₁ f₁ c₁₂ f₂).evalS q n = 0) (h₂ : (lincomb c₂₁ f₁ c₂₂ f₂).evalS q n = 0) :
    f₁.evalS q n = 0 ∧ f₂.evalS q n = 0 := by
  rw [lincomb_eval] at h₁ h₂
  have hA : 0 < qp q (max f₁.deg f₂.deg - f₁.deg) := qp_pos hq _
  have hB : 0 < qp q (max f₁.deg f₂.deg - f₂.deg) := qp_pos hq _
  generalize qp q (max f₁.deg f₂.deg - f₁.deg) = A at h₁ h₂ hA
  generalize qp q (max f₁.deg f₂.deg - f₂.deg) = B at h₁ h₂ hB
  generalize f₁.evalS q n = u at h₁ h₂ ⊢
  generalize f₂.evalS q n = v at h₁ h₂ ⊢
  have e1 : (c₁₁ * c₂₂ - c₁₂ * c₂₁) * (A * u) = 0 := by grind
  have e2 : (c₁₁ * c₂₂ - c₁₂ * c₂₁) * (B * v) = 0 := by grind
  have hu := (Int.mul_eq_zero.mp ((Int.mul_eq_zero.mp e1).resolve_left hdet)).resolve_left (by omega)
  have hv := (Int.mul_eq_zero.mp ((Int.mul_eq_zero.mp e2).resolve_left hdet)).resolve_left (by omega)
  exact ⟨hu, hv⟩

/-! ## Boxes inside boxes -/

/-- One box inside another, coordinate by coordinate, over both lengths. -/
def boxIn (inner outer : Box) : Bool :=
  (List.range (max inner.length outer.length)).all fun i =>
    decide ((bget outer i).lo ≤ (bget inner i).lo ∧ (bget inner i).hi ≤ (bget outer i).hi)

theorem inBox_of_boxIn {q : Int} {a b : Box} {n : List Int} (hq : 0 ≤ q) (h : boxIn a b = true)
    (hn : InBox q a n) : InBox q b n := by
  intro i
  by_cases hi : i < max a.length b.length
  · simp only [boxIn, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
    have := h i hi
    have h1 := Int.mul_le_mul_of_nonneg_left this.1 hq
    have h2 := Int.mul_le_mul_of_nonneg_left this.2 hq
    have := hn i
    omega
  · rw [bget_of_ge b i (by omega)]
    have := hn i
    rw [bget_of_ge a i (by omega)] at this
    exact this

/-! ## Loops with two unknowns -/

/-- An exclusion tree: a leaf is inside the band, or excluded by expression
`k` of the loop's list. -/
inductive XCert where
  | inner
  | excl (k : Nat)
  | split (i : Nat) (m : Int) (l r : XCert)
  deriving Repr, Inhabited

/-- Two residuals in inputs and two unknowns `y₁`, `y₂`; their intervals in
`bx` are the branch. `C` gives the two combinations `G = C F`. -/
structure Loop2 where
  F₁ : Expr
  F₂ : Expr
  bx : Box
  y₁ : Nat
  y₂ : Nat
  c₁₁ : Int
  c₁₂ : Int
  c₂₁ : Int
  c₂₂ : Int
  deriving Repr, Inhabited

namespace Loop2

variable (L : Loop2)

def G₁ : Expr := lincomb L.c₁₁ L.F₁ L.c₁₂ L.F₂
def G₂ : Expr := lincomb L.c₂₁ L.F₁ L.c₂₂ L.F₂

/-- The expressions that may exclude a leaf. Each vanishes at every closure. -/
def excl : List Expr := [L.F₁, .neg L.F₁, L.F₂, .neg L.F₂, L.G₁, .neg L.G₁, L.G₂, .neg L.G₂]

/-- A closure: a rational point `n / q` of the box where both residuals vanish. -/
def Closes (q : Int) (n : List Int) : Prop :=
  0 < q ∧ InBox q L.bx n ∧ L.F₁.evalS q n = 0 ∧ L.F₂.evalS q n = 0

/-- The band box: the branch narrowed to `[lo₁, hi₁] × [lo₂, hi₂]`. -/
def bandBox (lo₁ hi₁ lo₂ hi₂ : Int) : Box := bset (bset L.bx L.y₁ ⟨lo₁, hi₁⟩) L.y₂ ⟨lo₂, hi₂⟩

/-- Pairs of points of the band: the second point's unknowns in variables
`bx.length` and `bx.length + 1`. -/
def pairBox (lo₁ hi₁ lo₂ hi₂ : Int) : Box := L.bandBox lo₁ hi₁ lo₂ hi₂ ++ [⟨lo₁, hi₁⟩, ⟨lo₂, hi₂⟩]

/-- The exclusion checker. -/
def checkX (B : Box) : Box → XCert → Bool
  | bx, .inner => boxIn bx B
  | bx, .excl k => leafPos (L.excl.getD k (.const 0)) bx
  | bx, .split i m l r => checkX B (lower bx i m) l && checkX B (upper bx i m) r

theorem checkX_split {B bx : Box} {i : Nat} {m : Int} {l r : XCert}
    (hl : L.checkX B (lower bx i m) l = true) (hr : L.checkX B (upper bx i m) r = true) :
    L.checkX B bx (.split i m l r) = true := by
  simp only [checkX, hl, hr, Bool.and_self]

variable {L}

theorem excl_zero {q : Int} {n : List Int} (h₁ : L.F₁.evalS q n = 0) (h₂ : L.F₂.evalS q n = 0) :
    ∀ k, (L.excl.getD k (.const 0)).evalS q n = 0 := by
  have g₁ : L.G₁.evalS q n = 0 := lincomb_zero _ _ h₁ h₂
  have g₂ : L.G₂.evalS q n = 0 := lincomb_zero _ _ h₁ h₂
  intro k
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k
  all_goals simp [excl, evalS, h₁, h₂, g₁, g₂]

theorem checkX_sound {B : Box} {q : Int} (hq : 0 < q) :
    ∀ (bx : Box) (c : XCert) {n : List Int}, L.checkX B bx c = true → InBox q bx n →
      L.F₁.evalS q n = 0 → L.F₂.evalS q n = 0 → InBox q B n
  | bx, .inner, _, h, hn, _, _ => inBox_of_boxIn (Int.le_of_lt hq) h hn
  | bx, .excl k, _, h, hn, h₁, h₂ => by
    have := leafPos_sound hq hn h
    rw [excl_zero h₁ h₂ k] at this
    omega
  | bx, .split i m l r, n, h, hn, h₁, h₂ => by
    simp only [checkX, Bool.and_eq_true] at h
    rcases inBox_halves hn i m with h' | h'
    · exact checkX_sound hq _ l h.1 h' h₁ h₂
    · exact checkX_sound hq _ r h.2 h' h₁ h₂

/-! ## Uniqueness -/

variable (L)

/-- The slope in the first unknown, second value in variable `bx.length`. -/
def slope₁ (f : Expr) : Expr := f.dd L.y₁ L.bx.length

/-- The slope in the second unknown, after the first has moved; second value
in variable `bx.length + 1`. -/
def slope₂ (f : Expr) : Expr := (f.subst L.y₁ L.bx.length).dd L.y₂ (L.bx.length + 1)

/-- Leaf test: the 2 by 2 determinant of the slope intervals keeps one sign. -/
def detLeaf (bx : Box) : Bool :=
  let a := (L.slope₁ L.F₁).ieval bx
  let b := (L.slope₂ L.F₁).ieval bx
  let c := (L.slope₁ L.F₂).ieval bx
  let d := (L.slope₂ L.F₂).ieval bx
  decide (max4 (b.lo * c.lo) (b.lo * c.hi) (b.hi * c.lo) (b.hi * c.hi)
      < min4 (a.lo * d.lo) (a.lo * d.hi) (a.hi * d.lo) (a.hi * d.hi)) ||
    decide (max4 (a.lo * d.lo) (a.lo * d.hi) (a.hi * d.lo) (a.hi * d.hi)
      < min4 (b.lo * c.lo) (b.lo * c.hi) (b.hi * c.lo) (b.hi * c.hi))

/-- Well formed: the unknowns are two different variables of the box and the
residuals use no variable past the box. -/
def wellFormed : Bool :=
  decide (L.y₁ < L.bx.length) && decide (L.y₂ < L.bx.length) && decide (L.y₁ ≠ L.y₂) &&
    L.F₁.vlt L.bx.length && L.F₂.vlt L.bx.length

variable {L}

/-- One residual along the two-step path between two closures. -/
theorem row {f : Expr} (hw : L.wellFormed = true) (hf : f.vlt L.bx.length = true)
    {q : Int} (hq : 0 < q) {n₁ n₂ : List Int}
    (h₁ : f.evalS q n₁ = 0) (h₂ : f.evalS q n₂ = 0)
    (hx : ∀ k, k ≠ L.y₁ → k ≠ L.y₂ → pget n₁ k = pget n₂ k) (m : List Int)
    (hmdef : m = pset (pset n₁ L.bx.length (pget n₂ L.y₁)) (L.bx.length + 1) (pget n₂ L.y₂)) :
    (pget n₂ L.y₁ - pget n₁ L.y₁) *
        ((L.slope₁ f).evalS q m * qp q ((L.slope₂ f).deg + 1)) +
      (pget n₂ L.y₂ - pget n₁ L.y₂) *
        ((L.slope₂ f).evalS q m * qp q ((L.slope₁ f).deg + 1)) = 0 := by
  · simp only [wellFormed, Bool.and_eq_true, decide_eq_true_eq] at hw
    obtain ⟨⟨⟨⟨hy1, hy2⟩, hne⟩, _⟩, _⟩ := hw
    have hav0 : f.avoids L.bx.length = true := avoids_of_vlt (Nat.le_refl _) f hf
    have hav1 : f.avoids (L.bx.length + 1) = true := avoids_of_vlt (by omega) f hf
    have hm1 : pget m L.bx.length = pget n₂ L.y₁ := by
      rw [hmdef]
      rw [pget_pset_ne _ _ (show L.bx.length ≠ L.bx.length + 1 by omega), pget_pset_eq]
    have hm2 : pget m (L.bx.length + 1) = pget n₂ L.y₂ := by
      rw [hmdef]
      rw [pget_pset_eq]
    have hmk : ∀ k, k < L.bx.length → pget m k = pget n₁ k := by
      intro k hk
      rw [hmdef]
      rw [pget_pset_ne _ _ (show k ≠ L.bx.length + 1 by omega), pget_pset_ne _ _ (show k ≠ L.bx.length by omega)]
    -- first step
    have A := dd_identity L.y₁ L.bx.length q m f
    have e0 : f.evalS q m = f.evalS q n₁ := evalS_congr_lt q hmk f hf
    rw [e0, h₁, hm1, hmk _ hy1] at A
    -- second step
    let f' := f.subst L.y₁ L.bx.length
    have hav1' : f'.avoids (L.bx.length + 1) = true := avoids_subst (by omega) f hav1
    have B := dd_identity L.y₂ (L.bx.length + 1) q m f'
    rw [hm2, hmk _ hy2] at B
    -- the end of the path is the second closure
    let m' := pset m L.y₂ (pget m (L.bx.length + 1))
    let m'' := pset m' L.y₁ (pget m' L.bx.length)
    have s1 : (f'.subst L.y₂ (L.bx.length + 1)).evalS q m = f'.evalS q m' :=
      evalS_subst L.y₂ (L.bx.length + 1) q (by simp only [m', pget_pset_eq])
        (fun k hk1 hk2 => by simp only [m', pget_pset_ne _ _ hk1]) f' hav1'
    have s2 : f'.evalS q m' = f.evalS q m'' :=
      evalS_subst L.y₁ L.bx.length q (by simp only [m'', pget_pset_eq])
        (fun k hk1 hk2 => by simp only [m'', pget_pset_ne _ _ hk1]) f hav0
    have s3 : f.evalS q m'' = f.evalS q n₂ := by
      apply evalS_congr_lt q _ f hf
      intro k hk
      by_cases k1 : k = L.y₁
      · subst k1
        simp only [m'', pget_pset_eq, m', pget_pset_ne _ _ (show L.bx.length ≠ L.y₂ by omega)]
        exact hm1
      · by_cases k2 : k = L.y₂
        · subst k2
          simp only [m'', pget_pset_ne _ _ k1, m', pget_pset_eq]
          exact hm2
        · simp only [m'', pget_pset_ne _ _ k1, m', pget_pset_ne _ _ k2]
          rw [hmk k hk]; exact hx k k1 k2
    have hend : (f'.subst L.y₂ (L.bx.length + 1)).evalS q m = 0 := by rw [s1, s2, s3, h₂]
    rw [hend] at B
    rw [deg_subst] at B
    -- combine
    have hq0 : 0 < qp q f.deg := qp_pos hq _
    have key : qp q f.deg * ((pget n₂ L.y₁ - pget n₁ L.y₁) *
        ((L.slope₁ f).evalS q m * qp q ((L.slope₂ f).deg + 1)) +
      (pget n₂ L.y₂ - pget n₁ L.y₂) *
        ((L.slope₂ f).evalS q m * qp q ((L.slope₁ f).deg + 1))) = 0 := by
      simp only [slope₁, slope₂]
      simp only [f'] at A B
      grind
    rcases Int.mul_eq_zero.mp key with h | h
    · omega
    · exact h

/-- Two linear equations with a non-zero determinant have only the zero
solution. -/
theorem two_by_two {a b c d h k : Int} (e1 : a * h + b * k = 0) (e2 : c * h + d * k = 0)
    (hdet : a * d - b * c ≠ 0) : h = 0 ∧ k = 0 := by
  have eh : (a * d - b * c) * h = 0 := by grind
  have ek : (a * d - b * c) * k = 0 := by grind
  exact ⟨(Int.mul_eq_zero.mp eh).resolve_left hdet, (Int.mul_eq_zero.mp ek).resolve_left hdet⟩

/-! ## What a certificate proves -/

/-- What a checked certificate gives, for the band `[lo₁, hi₁] × [lo₂, hi₂]`. -/
structure Facts (L : Loop2) (lo₁ hi₁ lo₂ hi₂ : Int) : Prop where
  hw : L.wellFormed = true
  band : ∀ q n, 0 < q → InBox q L.bx n → L.F₁.evalS q n = 0 → L.F₂.evalS q n = 0 →
    InBox q (L.bandBox lo₁ hi₁ lo₂ hi₂) n
  pairs : ∀ q m, InBox q (L.pairBox lo₁ hi₁ lo₂ hi₂) m → ∃ b, L.detLeaf b = true ∧ InBox q b m

theorem facts_of_parts {lo₁ hi₁ lo₂ hi₂ : Int} {cx : XCert} {cu : Cert}
    (hw : L.wellFormed = true) (hx : L.checkX (L.bandBox lo₁ hi₁ lo₂ hi₂) L.bx cx = true)
    (hu : checkTree L.detLeaf (L.pairBox lo₁ hi₁ lo₂ hi₂) cu = true) : L.Facts lo₁ hi₁ lo₂ hi₂ :=
  ⟨hw, fun _ _ hq hn h₁ h₂ => checkX_sound hq _ cx hx hn h₁ h₂,
    fun _ _ hm => checkTree_sound _ cu hu hm⟩

variable {lo₁ hi₁ lo₂ hi₂ : Int}

theorem wf_parts (hw : L.wellFormed = true) :
    L.y₁ < L.bx.length ∧ L.y₂ < L.bx.length ∧ L.y₁ ≠ L.y₂ ∧
      L.F₁.vlt L.bx.length = true ∧ L.F₂.vlt L.bx.length = true := by
  simp only [wellFormed, Bool.and_eq_true, decide_eq_true_eq] at hw
  obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ := hw
  exact ⟨a, b, c, d, e⟩

theorem bget_band₁ (hw : L.wellFormed = true) :
    bget (L.bandBox lo₁ hi₁ lo₂ hi₂) L.y₁ = ⟨lo₁, hi₁⟩ := by
  obtain ⟨h1, h2, hne, _, _⟩ := wf_parts hw
  simp only [bandBox]
  rw [bget_bset_ne _ hne, bget_bset_eq _ _ h1]

theorem bget_band₂ (hw : L.wellFormed = true) :
    bget (L.bandBox lo₁ hi₁ lo₂ hi₂) L.y₂ = ⟨lo₂, hi₂⟩ := by
  obtain ⟨h1, h2, hne, _, _⟩ := wf_parts hw
  simp only [bandBox]
  rw [bget_bset_eq _ _ (by rw [length_bset]; exact h2)]

theorem length_band : (L.bandBox lo₁ hi₁ lo₂ hi₂).length = L.bx.length := by
  simp [bandBox, length_bset]

/-- **Every closure lies in the band**, both unknowns, at every rational point
of the box. -/
theorem closure_mem_band (hf : L.Facts lo₁ hi₁ lo₂ hi₂) {q : Int} {n : List Int}
    (hc : L.Closes q n) :
    (q * lo₁ ≤ pget n L.y₁ ∧ pget n L.y₁ ≤ q * hi₁) ∧
      (q * lo₂ ≤ pget n L.y₂ ∧ pget n L.y₂ ≤ q * hi₂) := by
  have hb := hf.band q n hc.1 hc.2.1 hc.2.2.1 hc.2.2.2
  have a := hb L.y₁
  have b := hb L.y₂
  rw [bget_band₁ hf.hw] at a
  rw [bget_band₂ hf.hw] at b
  exact ⟨a, b⟩

/-- **One closure per build.** Two closures with the same inputs (over a
common denominator) have the same two unknowns. -/
theorem closure_unique (hf : L.Facts lo₁ hi₁ lo₂ hi₂) {q : Int} {n₁ n₂ : List Int}
    (h₁ : L.Closes q n₁) (h₂ : L.Closes q n₂)
    (hx : ∀ k, k ≠ L.y₁ → k ≠ L.y₂ → pget n₁ k = pget n₂ k) :
    pget n₁ L.y₁ = pget n₂ L.y₁ ∧ pget n₁ L.y₂ = pget n₂ L.y₂ := by
  have hq := h₁.1
  obtain ⟨hy1, hy2, hne, hv1, hv2⟩ := wf_parts hf.hw
  have b₁ := hf.band q n₁ hq h₁.2.1 h₁.2.2.1 h₁.2.2.2
  have b₂ := hf.band q n₂ hq h₂.2.1 h₂.2.2.1 h₂.2.2.2
  let m := pset (pset n₁ L.bx.length (pget n₂ L.y₁)) (L.bx.length + 1) (pget n₂ L.y₂)
  have hm1 : pget m L.bx.length = pget n₂ L.y₁ := by
    show pget (pset (pset n₁ L.bx.length (pget n₂ L.y₁)) (L.bx.length + 1) (pget n₂ L.y₂)) L.bx.length = _
    rw [pget_pset_ne _ _ (show L.bx.length ≠ L.bx.length + 1 by omega), pget_pset_eq]
  have hm2 : pget m (L.bx.length + 1) = pget n₂ L.y₂ := by
    show pget (pset (pset n₁ L.bx.length (pget n₂ L.y₁)) (L.bx.length + 1) (pget n₂ L.y₂)) (L.bx.length + 1) = _
    rw [pget_pset_eq]
  have hmk : ∀ k, k ≠ L.bx.length → k ≠ L.bx.length + 1 → pget m k = pget n₁ k := by
    intro k k1 k2
    show pget (pset (pset n₁ L.bx.length (pget n₂ L.y₁)) (L.bx.length + 1) (pget n₂ L.y₂)) k = _
    rw [pget_pset_ne _ _ k2, pget_pset_ne _ _ k1]
  have hmb : InBox q (L.pairBox lo₁ hi₁ lo₂ hi₂) m := by
    intro k
    simp only [pairBox]
    rcases Nat.lt_or_ge k L.bx.length with hk | hk
    · rw [bget_append_lt _ _ k (by rw [length_band]; exact hk), hmk k (by omega) (by omega)]
      exact b₁ k
    · rw [bget_append_ge _ _ k (by rw [length_band]; exact hk), length_band]
      rcases Nat.eq_or_lt_of_le hk with he | hgt
      · subst he
        simp only [Nat.sub_self, bget]
        rw [hm1]
        have := b₂ L.y₁; rw [bget_band₁ hf.hw] at this; exact this
      · rcases Nat.eq_or_lt_of_le (show L.bx.length + 1 ≤ k by omega) with he | hgt2
        · subst he
          simp only [show L.bx.length + 1 - L.bx.length = 1 by omega, bget]
          rw [hm2]
          have := b₂ L.y₂; rw [bget_band₂ hf.hw] at this; exact this
        · rw [bget_of_ge _ _ (by simp; omega), hmk k (by omega) (by omega)]
          have := b₁ k
          rw [bget_of_ge _ k (by rw [length_band]; omega)] at this
          exact this
  obtain ⟨b, hdet, hbm⟩ := hf.pairs q m hmb
  have r₁ := row hf.hw hv1 hq h₁.2.2.1 h₂.2.2.1 hx m rfl
  have r₂ := row hf.hw hv2 hq h₁.2.2.2 h₂.2.2.2 hx m rfl
  -- interval bounds on the four slopes at `m`
  have i11 := ieval_sound hq hbm (L.slope₁ L.F₁)
  have i12 := ieval_sound hq hbm (L.slope₂ L.F₁)
  have i21 := ieval_sound hq hbm (L.slope₁ L.F₂)
  have i22 := ieval_sound hq hbm (L.slope₂ L.F₂)
  -- scaled entries share one positive factor per row
  have scale : ∀ g₁ g₂ : Nat, qp q g₁ * qp q (g₂ + 1) = qp q g₂ * qp q (g₁ + 1) := by
    intro g₁ g₂; rw [← qp_add, ← qp_add]; congr 1; omega
  have ent : ∀ {G : Int} {lo hi : Int} (g g' : Nat), qp q g * lo ≤ G ∧ G ≤ qp q g * hi →
      qp q g * qp q (g' + 1) * lo ≤ G * qp q (g' + 1) ∧ G * qp q (g' + 1) ≤ qp q g * qp q (g' + 1) * hi := by
    intro G lo hi g g' h
    have hp := qp_nonneg hq (g' + 1)
    have a := Int.mul_le_mul_of_nonneg_right h.1 hp
    have b := Int.mul_le_mul_of_nonneg_right h.2 hp
    constructor
    · calc qp q g * qp q (g' + 1) * lo = qp q g * lo * qp q (g' + 1) := by
            simp only [Int.mul_assoc, Int.mul_comm (qp q (g' + 1))]
        _ ≤ _ := a
    · calc G * qp q (g' + 1) ≤ qp q g * hi * qp q (g' + 1) := b
        _ = _ := by simp only [Int.mul_assoc, Int.mul_comm (qp q (g' + 1))]
  generalize hg11 : (L.slope₁ L.F₁).deg = g11 at i11 r₁
  generalize hg12 : (L.slope₂ L.F₁).deg = g12 at i12 r₁
  generalize hg21 : (L.slope₁ L.F₂).deg = g21 at i21 r₂
  generalize hg22 : (L.slope₂ L.F₂).deg = g22 at i22 r₂
  have e11 := ent g11 g12 i11
  have e12 := ent g12 g11 i12
  have e21 := ent g21 g22 i21
  have e22 := ent g22 g21 i22
  rw [← scale g11 g12] at e12
  rw [← scale g21 g22] at e22
  generalize (L.slope₁ L.F₁).evalS q m * qp q (g12 + 1) = a11 at e11 r₁
  generalize (L.slope₂ L.F₁).evalS q m * qp q (g11 + 1) = a12 at e12 r₁
  generalize (L.slope₁ L.F₂).evalS q m * qp q (g22 + 1) = a21 at e21 r₂
  generalize (L.slope₂ L.F₂).evalS q m * qp q (g21 + 1) = a22 at e22 r₂
  have c1p : 0 ≤ qp q g11 * qp q (g12 + 1) := Int.mul_nonneg (qp_nonneg hq _) (qp_nonneg hq _)
  have c2p : 0 ≤ qp q g21 * qp q (g22 + 1) := Int.mul_nonneg (qp_nonneg hq _) (qp_nonneg hq _)
  have c12 : 0 < qp q g11 * qp q (g12 + 1) * (qp q g21 * qp q (g22 + 1)) :=
    Int.mul_pos (Int.mul_pos (qp_pos hq _) (qp_pos hq _)) (Int.mul_pos (qp_pos hq _) (qp_pos hq _))
  have P := prod_bounds c1p c2p e11 e22
  have Q := prod_bounds c1p c2p e12 e21
  generalize qp q g11 * qp q (g12 + 1) * (qp q g21 * qp q (g22 + 1)) = K at P Q c12
  -- the leaf test makes the determinant non-zero
  have hd : a11 * a22 - a12 * a21 ≠ 0 := by
    simp only [detLeaf, Bool.or_eq_true, decide_eq_true_eq] at hdet
    rcases hdet with h | h
    · have := Int.mul_lt_mul_of_pos_left h c12
      omega
    · have := Int.mul_lt_mul_of_pos_left h c12
      omega
  have := two_by_two (h := pget n₂ L.y₁ - pget n₁ L.y₁) (k := pget n₂ L.y₂ - pget n₁ L.y₂)
    (a := a11) (b := a12) (c := a21) (d := a22)
    (by rw [← r₁]; simp only [Int.mul_comm]) (by rw [← r₂]; simp only [Int.mul_comm]) hd
  omega

/-! ## Existence: sign conditions on the faces of a box -/

/-- A box with the inputs fixed at an integer build `w` and the two unknowns,
which come right after the inputs, in `i₁ × i₂`. -/
def faceBox (w : List Int) (i₁ i₂ : Iv) : Box := w.map (fun t => (⟨t, t⟩ : Iv)) ++ [i₁, i₂]

/-- **Poincaré–Miranda conditions** for the combinations `G` on the box
`[lo₁, hi₁] × [lo₂, hi₂]` at build `w`, at every rational point of each face:
`G₁` is negative on the face `y₁ = lo₁` and positive on `y₁ = hi₁`, and `G₂`
likewise in `y₂`. By the Poincaré–Miranda theorem (a paper step) `G`, and so
`F` when `det C ≠ 0`, has a zero in the box. -/
structure Miranda (L : Loop2) (w : List Int) (lo₁ hi₁ lo₂ hi₂ : Int) : Prop where
  layout : L.y₁ = w.length ∧ L.y₂ = w.length + 1
  g₁lo : ∀ q n, 0 < q → InBox q (faceBox w ⟨lo₁, lo₁⟩ ⟨lo₂, hi₂⟩) n → L.G₁.evalS q n < 0
  g₁hi : ∀ q n, 0 < q → InBox q (faceBox w ⟨hi₁, hi₁⟩ ⟨lo₂, hi₂⟩) n → 0 < L.G₁.evalS q n
  g₂lo : ∀ q n, 0 < q → InBox q (faceBox w ⟨lo₁, hi₁⟩ ⟨lo₂, lo₂⟩) n → L.G₂.evalS q n < 0
  g₂hi : ∀ q n, 0 < q → InBox q (faceBox w ⟨lo₁, hi₁⟩ ⟨hi₂, hi₂⟩) n → 0 < L.G₂.evalS q n

theorem miranda_of_check {w : List Int} {c₁ c₂ c₃ c₄ : Cert}
    (hl : decide (L.y₁ = w.length ∧ L.y₂ = w.length + 1) = true)
    (h₁ : checkPosC (.neg L.G₁) (faceBox w ⟨lo₁, lo₁⟩ ⟨lo₂, hi₂⟩) c₁ = true)
    (h₂ : checkPosC L.G₁ (faceBox w ⟨hi₁, hi₁⟩ ⟨lo₂, hi₂⟩) c₂ = true)
    (h₃ : checkPosC (.neg L.G₂) (faceBox w ⟨lo₁, hi₁⟩ ⟨lo₂, lo₂⟩) c₃ = true)
    (h₄ : checkPosC L.G₂ (faceBox w ⟨lo₁, hi₁⟩ ⟨hi₂, hi₂⟩) c₄ = true) :
    L.Miranda w lo₁ hi₁ lo₂ hi₂ := by
  refine ⟨of_decide_eq_true hl, ?_, ?_, ?_, ?_⟩
  · intro q n hq hn
    have := checkPosC_sound hq _ c₁ h₁ hn
    simp only [evalS] at this; omega
  · intro q n hq hn; exact checkPosC_sound hq _ c₂ h₂ hn
  · intro q n hq hn
    have := checkPosC_sound hq _ c₃ h₃ hn
    simp only [evalS] at this; omega
  · intro q n hq hn; exact checkPosC_sound hq _ c₄ h₄ hn

end Loop2
end Coupled
end TolStack
