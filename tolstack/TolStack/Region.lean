/-
# TolStack.Region

Stage 1K, part 1: a bound over a region cut out by inequalities.

Stages 1F to 1J prove bands over a box, or over the closures of a loop inside
a box. A part held on fixed locating pins is neither: it rattles. Its pose is
any point where every pin still fits inside its hole, so the set of poses is a
region of the box cut out by inequalities `g₁ ≥ 0, …, gₖ ≥ 0`, not a box and
not a closure. This module proves a target `T` positive at every rational
point of such a region.

**The certificate** is a tree of splits like Stage 1J's exclusion tree. Each
leaf carries integer weights `μ, λ₁, …, λₖ` with `μ ≥ 0` and every `λᵢ ≤ 0`,
and passes when the combination

`μ T + λ₁ g₁ + … + λₖ gₖ`

is positive on it (by the plain or the centred interval bound of Stage 1H).
At a point of the region every `λᵢ gᵢ ≤ 0`, so `μ T` is positive, and so is
`T`. The three kinds of leaf the search uses are special cases: `T` alone
(`μ = 1`, the rest zero) where the target clears by itself, one `-gᵢ`
(`μ = 0`) where the leaf lies outside the region, and a true combination near
the place where the target is tightest, with the weights read off the
Karush–Kuhn–Tucker conditions at the leaf's centre. The weights are search
hints, like split points: a poor choice costs a certificate, never a false
one.

The combination is Stage 1J's `comb`, so its value is
`Σₖ cₖ wₖ fₖ` with positive degree weights `wₖ` (`CoupledN.comb_eval`); that
is all the soundness proof needs.
-/
import TolStack.CoupledN

namespace TolStack
namespace Region

open Interval Expr CoupledN

/-- A split tree whose leaves carry weights: the target's first, then one per
constraint. -/
inductive LCert where
  | leaf (w : List Int)
  | split (i : Nat) (m : Int) (l r : LCert)
  deriving Repr, Inhabited

/-- A region of a box: the points where every constraint is non-negative. -/
structure Region where
  bx : Box
  cons : List Expr
  deriving Repr, Inhabited

namespace Region

variable (R : Region)

/-- A rational point `m / q` of the region. -/
def Feasible (q : Int) (m : List Int) : Prop :=
  0 < q ∧ InBox q R.bx m ∧ ∀ g, g ∈ R.cons → 0 ≤ g.evalS q m

/-- The weights are admissible: one per expression, the target's not
negative, every constraint's not positive. -/
def wOk : List Int → Bool
  | [] => false
  | μ :: ls => decide (ls.length = R.cons.length) && decide (0 ≤ μ) && ls.all (fun c => decide (c ≤ 0))

/-- The leaf test: admissible weights, and the combination positive on the
leaf. -/
def lagLeaf (T : Expr) (w : List Int) (b : Box) : Bool :=
  R.wOk w && leafPos (comb w (T :: R.cons)) b

/-- The checker. -/
def checkL (T : Expr) : Box → LCert → Bool
  | b, .leaf w => R.lagLeaf T w b
  | b, .split i m l r => checkL T (lower b i m) l && checkL T (upper b i m) r

/-- A split certificate checks if both halves do. Lets a big tree be checked
in pieces. -/
theorem checkL_split {T : Expr} {b : Box} {i : Nat} {m : Int} {l r : LCert}
    (hl : R.checkL T (lower b i m) l = true) (hr : R.checkL T (upper b i m) r = true) :
    R.checkL T b (.split i m l r) = true := by
  simp only [checkL, hl, hr, Bool.and_self]

variable {R}

theorem getD_nonpos {ls : List Int} (h : ls.all (fun c => decide (c ≤ 0)) = true) (j : Nat) :
    ls.getD j 0 ≤ 0 := by
  rcases LoopN.getD_mem_or (d := (0 : Int)) ls j with hm | hm
  · simp only [List.all_eq_true, decide_eq_true_eq] at h
    exact h _ hm
  · rw [hm]; exact Int.le_refl 0

theorem cons_nonneg {q : Int} {m : List Int} (hg : ∀ g, g ∈ R.cons → 0 ≤ g.evalS q m) (j : Nat) :
    0 ≤ (R.cons.getD j (.const 0)).evalS q m := by
  rcases LoopN.getD_mem_or (d := Expr.const 0) R.cons j with hm | hm
  · exact hg _ hm
  · rw [hm]; exact Int.le_refl 0

/-- **The leaf test is sound.** At a point of the region inside a passing
leaf, the target is positive. -/
theorem lagLeaf_sound {T : Expr} {w : List Int} {b : Box} {q : Int} {m : List Int} (hq : 0 < q)
    (hg : ∀ g, g ∈ R.cons → 0 ≤ g.evalS q m) (hb : InBox q b m) (h : R.lagLeaf T w b = true) :
    0 < T.evalS q m := by
  simp only [lagLeaf, Bool.and_eq_true] at h
  obtain ⟨hw, hp⟩ := h
  have hpos := leafPos_sound hq hb hp
  cases w with
  | nil => simp [wOk] at hw
  | cons μ ls =>
    simp only [wOk, Bool.and_eq_true, decide_eq_true_eq] at hw
    obtain ⟨⟨hlen, hμ⟩, hneg⟩ := hw
    have hl : (μ :: ls).length = (T :: R.cons).length := by simp [hlen]
    rw [comb_eval q m _ _ hl] at hpos
    simp only [List.length_cons] at hpos
    rw [sumTo_succ_left] at hpos
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hpos
    have hrest : sumTo R.cons.length (fun j => ls.getD j 0 *
        (wt q (T :: R.cons) (j + 1) * (R.cons.getD j (.const 0)).evalS q m)) ≤ 0 := by
      have := sumTo_le (f := fun j => ls.getD j 0 *
          (wt q (T :: R.cons) (j + 1) * (R.cons.getD j (.const 0)).evalS q m)) (g := fun _ => 0)
        R.cons.length (fun j hj => by
          have hc := getD_nonpos hneg j
          have hwt := wt_pos hq (T :: R.cons) (j + 1) (by simp; omega)
          have hv := cons_nonneg hg j
          exact Int.mul_nonpos_of_nonpos_of_nonneg hc (Int.mul_nonneg (Int.le_of_lt hwt) hv))
      rwa [sumTo_zero R.cons.length (fun _ _ => rfl)] at this
    have h0 : 0 < μ * (wt q (T :: R.cons) 0 * T.evalS q m) := by omega
    have hw0 := wt_pos hq (T :: R.cons) 0 (by simp)
    apply Classical.byContradiction
    intro hT
    have hT' : T.evalS q m ≤ 0 := by omega
    have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hw0) hT'
    have := Int.mul_nonpos_of_nonneg_of_nonpos hμ this
    omega

/-- **Soundness of the tree.** -/
theorem checkL_sound {T : Expr} {q : Int} {m : List Int} (hq : 0 < q)
    (hg : ∀ g, g ∈ R.cons → 0 ≤ g.evalS q m) :
    ∀ (b : Box) (c : LCert), R.checkL T b c = true → InBox q b m → 0 < T.evalS q m
  | b, .leaf w, h, hb => lagLeaf_sound hq hg hb h
  | b, .split i x l r, h, hb => by
    simp only [checkL, Bool.and_eq_true] at h
    rcases inBox_halves hb i x with h' | h'
    · exact checkL_sound hq hg _ l h.1 h'
    · exact checkL_sound hq hg _ r h.2 h'

/-- **A checked certificate proves the target positive at every rational
point of the region.** -/
theorem pos_of_check {T : Expr} {c : LCert} (h : R.checkL T R.bx c = true)
    {q : Int} {m : List Int} (hf : R.Feasible q m) : 0 < T.evalS q m :=
  checkL_sound hf.1 hf.2.2 R.bx c h hf.2.1

end Region
end Region
end TolStack
