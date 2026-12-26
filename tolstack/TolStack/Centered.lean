/-
# TolStack.Centered

Stage 1H, part 2: a centered form for interval bounds, proved with divided
differences.

Plain interval evaluation (`Expr.ieval`) is first order in the width of the
box: a variable that appears twice is treated as two independent ones, and the
error that causes shrinks only in proportion to the box. Near the edge of a
certified band the margin is a single resolution step, so first-order error
needs an impossible number of splits.

The centered form evaluates the expression exactly at an integer point `m` of
the box and adds a bound on how far it can move:

`e(x) = e(m) + Σₖ (xₖ - mₖ) · Gₖ`,

where `Gₖ` is the divided difference of `e` in variable `k`, taken along a
path that changes one coordinate at a time. Each `Gₖ` is bounded by plain
interval evaluation, so the error is the product of two widths: second order.
This is the mean value form of interval analysis, but with divided
differences in place of derivatives, so it needs no mean value theorem. The
telescoping sum is proved at every rational point by `dd_identity`.

`checkPosC` is `Interval.checkPos` with this leaf test added: a leaf passes if
either the plain lower bound or the centered lower bound is positive.
-/
import TolStack.Divided

namespace TolStack
namespace Interval

open Expr

/-! ## The centre of a box -/

/-- The integer centre of a box, rounded down. -/
def centre (bx : Box) : List Int := bx.map fun v => (v.lo + v.hi) / 2

theorem pget_map : ∀ (bx : Box) (f : Iv → Int) (k : Nat),
    pget (bx.map f) k = if k < bx.length then f (bget bx k) else 0
  | [], _, _ => by simp [pget]
  | _ :: _, _, 0 => by simp [pget, bget]
  | _ :: b, f, k + 1 => by
    simp only [List.map_cons, pget, bget, List.length_cons]
    rw [pget_map b f k]
    by_cases h : k < b.length
    · simp [h]
    · simp [h]

theorem pget_append_lt : ∀ (a b : List Int) (k : Nat), k < a.length → pget (a ++ b) k = pget a k
  | [], _, _, h => absurd h (by simp)
  | _ :: _, _, 0, _ => rfl
  | _ :: a, b, k + 1, h => pget_append_lt a b k (by simp at h; omega)

theorem pget_append_ge : ∀ (a b : List Int) (k : Nat), a.length ≤ k → pget (a ++ b) k = pget b (k - a.length)
  | [], _, _, _ => by simp
  | _ :: _, _, 0, h => absurd h (by simp)
  | _ :: a, b, k + 1, h => by
    simp only [List.cons_append, pget, List.length_cons]
    rw [pget_append_ge a b k (by simp at h; omega)]
    congr 1; omega

/-! ## Mixed points along the path -/

/-- The point that takes `n`'s coordinates below `k` and the centre's, read
over denominator `q`, from `k` on; `len` coordinates, zero past them. -/
def mix (q : Int) (n m : List Int) (len k : Nat) : List Int :=
  (List.range len).map fun i => if i < k then pget n i else q * pget m i

theorem pget_range_map (f : Nat → Int) : ∀ (len k : Nat),
    pget ((List.range len).map f) k = if k < len then f k else 0 := by
  intro len
  induction len with
  | zero => intro k; simp [pget]
  | succ l ih =>
    intro k
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil]
    by_cases hk : k < l
    · rw [pget_append_lt _ _ k (by simp; omega), ih k]
      simp [hk, Nat.lt_succ_of_lt hk]
    · rw [pget_append_ge _ _ k (by simp; omega)]
      simp only [List.length_map, List.length_range]
      by_cases he : k = l
      · subst he; simp [pget]
      · have : k - l ≠ 0 := by omega
        obtain ⟨r, hr⟩ : ∃ r, k - l = r + 1 := ⟨k - l - 1, by omega⟩
        rw [hr]; simp [pget]; omega

theorem pget_mix (q : Int) (n m : List Int) (len k i : Nat) :
    pget (mix q n m len k) i = if i < len then (if i < k then pget n i else q * pget m i) else 0 :=
  pget_range_map _ len i

/-! ## The bound for one step -/

/-- Lower bound for `(x_k - m_k) * G_k` over the box, `G_k` bounded by plain
interval evaluation with the second value of `k` in variable `bx.length`. -/
def stepLo (e : Expr) (bx : Box) (m : List Int) (k : Nat) : Int :=
  let J := bx.length
  let g := (e.dd k J).ieval (bx ++ [bget bx k])
  let dl := (bget bx k).lo - pget m k
  let dh := (bget bx k).hi - pget m k
  min4 (dl * g.lo) (dl * g.hi) (dh * g.lo) (dh * g.hi)

/-- The centred lower bound after the first `k` coordinates. -/
def cLo (e : Expr) (bx : Box) (m : List Int) : Nat → Int
  | 0 => e.eval m
  | k + 1 => cLo e bx m k + stepLo e bx m k

theorem le_of_mul_le_mul_pos {a b p : Int} (hp : 0 < p) (h : a * p ≤ b * p) : a ≤ b := by
  rcases Int.lt_or_le b a with hab | hab
  · have := Int.mul_lt_mul_of_pos_right hab hp; omega
  · exact hab

/-- **The telescoping bound.** At every rational point `n / q` of the box,
`e` at the mixed point after `k` coordinates is at least `q ^ deg e` times the
centred lower bound so far. -/
theorem cLo_sound {e : Expr} {bx : Box} {q : Int} {n : List Int} (hq : 0 < q)
    (hn : InBox q bx n) (hav : e.avoids bx.length = true)
    (hm : ∀ i, (bget bx i).lo ≤ pget (centre bx) i ∧ pget (centre bx) i ≤ (bget bx i).hi) :
    ∀ k, k ≤ bx.length →
      qp q e.deg * cLo e bx (centre bx) k ≤ e.evalS q (mix q n (centre bx) bx.length k)
  | 0, _ => by
    simp only [cLo]
    have he : ∀ i, pget (mix q n (centre bx) bx.length 0) i = pget (pscale q (centre bx)) i := by
      intro i
      rw [pget_mix, pget_pscale]
      by_cases hi : i < bx.length
      · simp [hi]
      · simp [hi, centre, pget_map]
    have hsc := evalS_scale q 1 (centre bx) e
    rw [Int.mul_one] at hsc
    rw [evalS_ext q he, hsc, evalS_one]
    exact Int.le_refl _
  | k + 1, hk => by
    have ih := cLo_sound hq hn hav hm k (by omega)
    simp only [cLo]
    let J := bx.length
    let P := mix q n (centre bx) J k
    let P' := mix q n (centre bx) J (k + 1)
    let M := pset P J (pget n k)
    have hkJ : k ≠ J := by simp only [J]; omega
    have hid := dd_identity k J q M e
    have hs : (e.subst k J).evalS q M = e.evalS q P' :=
      evalS_subst k J q (by simp only [M, P', pget_pset_eq, pget_mix]; simp [J]; omega)
        (fun i hi1 hi2 => by
          simp only [M, P, P', pget_pset_ne _ _ hi2, pget_mix]
          by_cases h1 : i < J
          · simp only [h1, if_true]
            by_cases h2 : i < k
            · simp [h2, Nat.lt_succ_of_lt h2]
            · have : ¬ i < k + 1 := by omega
              simp [h2, this]
          · simp [h1]) e hav
    have hc : e.evalS q M = e.evalS q P :=
      evalS_congr J q (fun i hi => pget_pset_ne _ _ hi) e hav
    have hMk : pget M k = q * pget (centre bx) k := by
      simp only [M, P, pget_pset_ne _ _ hkJ, pget_mix]; simp [J]; omega
    have hMJ : pget M J = pget n k := pget_pset_eq _ _ _
    rw [hs, hc, hMJ, hMk] at hid
    -- the point `M` lies in the box with the extra coordinate
    have hMbox : InBox q (bx ++ [bget bx k]) M := by
      intro i
      rcases Nat.lt_or_ge i J with hi | hi
      · rw [bget_append_lt _ _ i hi]
        simp only [M, P, pget_pset_ne _ _ (show i ≠ J by omega), pget_mix, hi, if_true]
        by_cases h2 : i < k
        · simp only [h2, if_true]; exact hn i
        · simp only [h2, if_false]
          exact ⟨Int.mul_le_mul_of_nonneg_left (hm i).1 (Int.le_of_lt hq),
            Int.mul_le_mul_of_nonneg_left (hm i).2 (Int.le_of_lt hq)⟩
      · rw [bget_append_ge _ _ i hi]
        rcases Nat.eq_or_lt_of_le hi with he | hgt
        · subst he
          simp only [J, Nat.sub_self]
          simp only [bget]
          rw [show pget M bx.length = pget n k from hMJ]
          exact hn k
        · have hz : bget [bget bx k] (i - J) = ⟨0, 0⟩ := bget_of_ge _ _ (by simp; omega)
          rw [hz]
          simp only [M, P, pget_pset_ne _ _ (show i ≠ J by omega), pget_mix,
            show ¬ i < J by omega, if_false]
          simp
    have hg := ieval_sound hq hMbox (e.dd k J)
    -- bound the step `(n_k - q m_k) * G`
    have hd1 : q * ((bget bx k).lo - pget (centre bx) k) ≤ pget n k - q * pget (centre bx) k := by
      have := (hn k).1; rw [Int.mul_sub]; omega
    have hd2 : pget n k - q * pget (centre bx) k ≤ q * ((bget bx k).hi - pget (centre bx) k) := by
      have := (hn k).2; rw [Int.mul_sub]; omega
    have cr := (corner hd1 hd2 hg.1 hg.2).1
    have hk0 : 0 ≤ q * qp q (e.dd k J).deg := Int.mul_nonneg (Int.le_of_lt hq) (qp_nonneg hq _)
    have ee : ∀ a b : Int, q * a * (qp q (e.dd k J).deg * b) = q * qp q (e.dd k J).deg * (a * b) := by
      intro a b; simp only [Int.mul_assoc, Int.mul_left_comm]
    simp only [ee] at cr
    rw [min4_mul hk0] at cr
    -- `stepLo` is that min4
    have hst : stepLo e bx (centre bx) k = min4
        (((bget bx k).lo - pget (centre bx) k) * ((e.dd k J).ieval (bx ++ [bget bx k])).lo)
        (((bget bx k).lo - pget (centre bx) k) * ((e.dd k J).ieval (bx ++ [bget bx k])).hi)
        (((bget bx k).hi - pget (centre bx) k) * ((e.dd k J).ieval (bx ++ [bget bx k])).lo)
        (((bget bx k).hi - pget (centre bx) k) * ((e.dd k J).ieval (bx ++ [bget bx k])).hi) := rfl
    rw [← hst] at cr
    -- divide the identity by `q ^ (deg G + 1)`
    have hP : 0 < qp q ((e.dd k J).deg + 1) := qp_pos hq _
    have hq1 : qp q ((e.dd k J).deg + 1) = q * qp q (e.dd k J).deg := rfl
    have key : stepLo e bx (centre bx) k * qp q e.deg * qp q ((e.dd k J).deg + 1)
        ≤ (e.evalS q P' - e.evalS q P) * qp q ((e.dd k J).deg + 1) := by
      rw [hid, hq1]
      have hd := qp_nonneg hq e.deg
      have := Int.mul_le_mul_of_nonneg_right cr hd
      have e1 : stepLo e bx (centre bx) k * qp q e.deg * (q * qp q (e.dd k J).deg)
          = q * qp q (e.dd k J).deg * stepLo e bx (centre bx) k * qp q e.deg := by
        simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      have e2 : (pget n k - q * pget (centre bx) k) * evalS q M (e.dd k J) * qp q e.deg
          = (pget n k - q * pget (centre bx) k) * evalS q M (e.dd k J) * qp q e.deg := rfl
      rw [e1]
      exact this
    have step := le_of_mul_le_mul_pos hP key
    have e3 : qp q e.deg * (cLo e bx (centre bx) k + stepLo e bx (centre bx) k)
        = qp q e.deg * cLo e bx (centre bx) k + stepLo e bx (centre bx) k * qp q e.deg := by
      rw [Int.mul_add, Int.mul_comm (stepLo _ _ _ _)]
    rw [e3]
    simp only [P, P', J] at step ih ⊢
    omega

theorem centre_mem {bx : Box} (h : ∀ i, (bget bx i).lo ≤ (bget bx i).hi) :
    ∀ i, (bget bx i).lo ≤ pget (centre bx) i ∧ pget (centre bx) i ≤ (bget bx i).hi := by
  intro i
  simp only [centre, pget_map]
  by_cases hi : i < bx.length
  · simp only [hi, if_true]; have := h i; omega
  · simp only [hi, if_false]; rw [bget_of_ge bx i (by omega)]; simp

/-- Every interval of a box that holds a rational point is non-empty. -/
theorem nonempty_of_inBox {q : Int} {bx : Box} {n : List Int} (hq : 0 < q) (hn : InBox q bx n) :
    ∀ i, (bget bx i).lo ≤ (bget bx i).hi := by
  intro i
  have := hn i
  rcases Int.lt_or_le (bget bx i).hi (bget bx i).lo with h | h
  · have := Int.mul_lt_mul_of_pos_left h hq; omega
  · exact h

/-- **The centred bound.** If `e` avoids the spare variable and the centred
lower bound is positive, `e` is positive at every rational point of the box. -/
theorem centred_sound {e : Expr} {bx : Box} {q : Int} {n : List Int} (hq : 0 < q)
    (hn : InBox q bx n) (hav : e.avoids bx.length = true)
    (hpos : 0 < cLo e bx (centre bx) bx.length) : 0 < e.evalS q n := by
  have hm := centre_mem (nonempty_of_inBox hq hn)
  have h := cLo_sound hq hn hav hm bx.length (Nat.le_refl _)
  have he : ∀ i, pget (mix q n (centre bx) bx.length bx.length) i = pget n i := by
    intro i
    rw [pget_mix]
    by_cases hi : i < bx.length
    · simp [hi]
    · simp only [hi, if_false]
      have := hn i
      rw [bget_of_ge bx i (by omega)] at this
      simp at this; omega
  rw [evalS_ext q he] at h
  exact Int.lt_of_lt_of_le (Int.mul_pos (qp_pos hq _) hpos) h

/-! ## The checker with centred leaves -/

/-- A leaf passes if the plain or the centred lower bound is positive. -/
def leafPos (e : Expr) (bx : Box) : Bool :=
  decide (0 < (e.ieval bx).lo) ||
    (e.avoids bx.length && decide (0 < cLo e bx (centre bx) bx.length))

theorem leafPos_sound {e : Expr} {bx : Box} {q : Int} {n : List Int} (hq : 0 < q)
    (hn : InBox q bx n) (h : leafPos e bx = true) : 0 < e.evalS q n := by
  simp only [leafPos, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨ha, h⟩
  · exact Int.lt_of_lt_of_le (Int.mul_pos (qp_pos hq _) h) (ieval_sound hq hn e).1
  · exact centred_sound hq hn ha h

/-- `checkPos` with centred leaves. -/
def checkPosC (e : Expr) : Box → Cert → Bool
  | bx, .leaf => leafPos e bx
  | bx, .split i m l r => checkPosC e (lower bx i m) l && checkPosC e (upper bx i m) r

/-- A split certificate checks if both halves do. Lets a big tree be checked
in pieces, each its own kernel computation. -/
theorem checkPosC_split {e : Expr} {bx : Box} {i : Nat} {m : Int} {l r : Cert}
    (hl : checkPosC e (lower bx i m) l = true) (hr : checkPosC e (upper bx i m) r = true) :
    checkPosC e bx (.split i m l r) = true := by
  simp only [checkPosC, hl, hr, Bool.and_self]

/-- **Soundness.** If the certificate checks, the expression is positive at
every rational point of the box. -/
theorem checkPosC_sound {e : Expr} {q : Int} (hq : 0 < q) :
    ∀ (bx : Box) (c : Cert) {n : List Int}, checkPosC e bx c = true → InBox q bx n → 0 < e.evalS q n
  | bx, .leaf, n, h, hn => leafPos_sound hq hn h
  | bx, .split i m l r, n, h, hn => by
    simp only [checkPosC, Bool.and_eq_true] at h
    rcases inBox_halves hn i m with h' | h'
    · exact checkPosC_sound hq _ l h.1 h'
    · exact checkPosC_sound hq _ r h.2 h'

end Interval
end TolStack
