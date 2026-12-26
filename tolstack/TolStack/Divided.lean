/-
# TolStack.Divided

Stage 1H, part 1: renaming a variable, divided differences, and the identity
that ties them together, at every rational point. Used by the centred
interval bound (`TolStack.Centered`) and by the uniqueness half of the
implicit-loop certificate (`TolStack.Implicit`).

`Expr.dd i j e` is built structurally, like a derivative, but it is exact:
`e[i := j] - e = (x_j - x_i) * dd e` as polynomials, with no limit taken. So
everything a derivative bound would give through the mean value theorem, a
divided-difference bound gives through algebra alone.
-/
import TolStack.Interval

namespace TolStack
namespace Interval

/-! ## Substitution and divided differences -/

namespace Expr

/-- Rename variable `i` to `j`. -/
def subst (i j : Nat) : Expr → Expr
  | const c => const c
  | var k => if k = i then var j else var k
  | add a b => add (a.subst i j) (b.subst i j)
  | neg a => neg (a.subst i j)
  | mul a b => mul (a.subst i j) (b.subst i j)

theorem deg_subst (i j : Nat) : ∀ e : Expr, (e.subst i j).deg = e.deg
  | const _ => rfl
  | var k => by by_cases h : k = i <;> simp [subst, deg, h]
  | add a b => by simp [subst, deg, deg_subst i j a, deg_subst i j b]
  | neg a => by simp [subst, deg, deg_subst i j a]
  | mul a b => by simp [subst, deg, deg_subst i j a, deg_subst i j b]

/-- The divided difference of `e` in variable `i`, with the second value of
`i` held in variable `j`: as polynomials,
`e[i := j] - e = (x_j - x_i) * dd e`. -/
def dd (i j : Nat) : Expr → Expr
  | const _ => const 0
  | var k => if k = i then const 1 else const 0
  | add a b => add (a.dd i j) (b.dd i j)
  | neg a => neg (a.dd i j)
  | mul a b => add (mul (a.dd i j) (b.subst i j)) (mul a (b.dd i j))

/-- `e` does not mention variable `j`. -/
def avoids (j : Nat) : Expr → Bool
  | const _ => true
  | var k => k != j
  | add a b => a.avoids j && b.avoids j
  | neg a => a.avoids j
  | mul a b => a.avoids j && b.avoids j

/-- **The divided-difference identity**, at every rational point `m / q`,
denominators cleared: with `h = m_j - m_i`,
`(e[i := j] - e) * q ^ (deg (dd e) + 1) = h * dd e * q ^ deg e`. -/
theorem dd_identity (i j : Nat) (q : Int) (m : List Int) : ∀ e : Expr,
    ((e.subst i j).evalS q m - e.evalS q m) * qp q ((e.dd i j).deg + 1)
      = (pget m j - pget m i) * (e.dd i j).evalS q m * qp q e.deg
  | const c => by simp [subst, dd, evalS, deg, qp]
  | var k => by
    by_cases h : k = i
    · subst h; simp [subst, dd, evalS, deg, qp]
    · simp [subst, dd, evalS, deg, qp, h]
  | neg a => by
    have ih := dd_identity i j q m a
    simp only [subst, dd, evalS, deg]
    grind
  | add a b => by
    have iha := dd_identity i j q m a
    have ihb := dd_identity i j q m b
    simp only [subst, dd, evalS, deg, deg_subst]
    generalize hD : max a.deg b.deg = D
    generalize hE : max (a.dd i j).deg (b.dd i j).deg = E
    have hal : a.deg ≤ D := hD ▸ Nat.le_max_left _ _
    have hbl : b.deg ≤ D := hD ▸ Nat.le_max_right _ _
    have hea : (a.dd i j).deg ≤ E := hE ▸ Nat.le_max_left _ _
    have heb : (b.dd i j).deg ≤ E := hE ▸ Nat.le_max_right _ _
    have pa : qp q D = qp q (D - a.deg) * qp q a.deg := qp_split q hal
    have pb : qp q D = qp q (D - b.deg) * qp q b.deg := qp_split q hbl
    have ea : qp q (E + 1) = qp q (E - (a.dd i j).deg) * qp q ((a.dd i j).deg + 1) := by
      rw [← qp_add]; congr 1; omega
    have eb : qp q (E + 1) = qp q (E - (b.dd i j).deg) * qp q ((b.dd i j).deg + 1) := by
      rw [← qp_add]; congr 1; omega
    generalize qp q (E + 1) = QE at ea eb ⊢
    generalize qp q D = QD at pa pb ⊢
    subst ea pa
    grind
  | mul a b => by
    have iha := dd_identity i j q m a
    have ihb := dd_identity i j q m b
    simp only [subst, dd, evalS, deg, deg_subst]
    generalize hE : max ((a.dd i j).deg + b.deg) (a.deg + (b.dd i j).deg) = E
    have h1 : (a.dd i j).deg + b.deg ≤ E := hE ▸ Nat.le_max_left _ _
    have h2 : a.deg + (b.dd i j).deg ≤ E := hE ▸ Nat.le_max_right _ _
    have e1 : qp q (E + 1) = qp q (E - ((a.dd i j).deg + b.deg)) * qp q b.deg
        * qp q ((a.dd i j).deg + 1) := by
      rw [← qp_add, ← qp_add]; congr 1; omega
    have e2 : qp q (E + 1) = qp q (E - (a.deg + (b.dd i j).deg)) * qp q a.deg
        * qp q ((b.dd i j).deg + 1) := by
      rw [← qp_add, ← qp_add]; congr 1; omega
    have hq : qp q (a.deg + b.deg) = qp q a.deg * qp q b.deg := qp_add q _ _
    rw [hq]
    generalize qp q (E + 1) = QE at e1 e2 ⊢
    subst e1
    grind

/-- Renaming `i` to `j` and reading `j` as the second value of `i`: the
renamed expression at `m` is the original at the point `n` whose `i`
coordinate is `m_j`, provided `e` does not already mention `j`. -/
theorem evalS_subst (i j : Nat) (q : Int) {m n : List Int}
    (hj : pget m j = pget n i) (hk : ∀ k, k ≠ i → k ≠ j → pget m k = pget n k) :
    ∀ e : Expr, e.avoids j = true → (e.subst i j).evalS q m = e.evalS q n
  | const _, _ => rfl
  | var k, h => by
    simp only [avoids, bne_iff_ne, ne_eq] at h
    by_cases hki : k = i
    · subst hki; simp [subst, evalS, hj]
    · simp [subst, evalS, hki, hk k hki h]
  | add a b, h => by
    simp only [avoids, Bool.and_eq_true] at h
    simp only [subst, evalS, deg_subst, evalS_subst i j q hj hk a h.1, evalS_subst i j q hj hk b h.2]
  | neg a, h => by
    simp only [avoids] at h
    simp only [subst, evalS, evalS_subst i j q hj hk a h]
  | mul a b, h => by
    simp only [avoids, Bool.and_eq_true] at h
    simp only [subst, evalS, evalS_subst i j q hj hk a h.1, evalS_subst i j q hj hk b h.2]

/-- `evalS` reads a point only through its coordinates, and never a
coordinate the expression avoids. -/
theorem evalS_congr (j : Nat) (q : Int) {m n : List Int}
    (hk : ∀ k, k ≠ j → pget m k = pget n k) :
    ∀ e : Expr, e.avoids j = true → e.evalS q m = e.evalS q n
  | const _, _ => rfl
  | var k, h => by
    simp only [avoids, bne_iff_ne, ne_eq] at h
    simp [evalS, hk k h]
  | add a b, h => by
    simp only [avoids, Bool.and_eq_true] at h
    simp only [evalS, evalS_congr j q hk a h.1, evalS_congr j q hk b h.2]
  | neg a, h => by
    simp only [avoids] at h
    simp only [evalS, evalS_congr j q hk a h]
  | mul a b, h => by
    simp only [avoids, Bool.and_eq_true] at h
    simp only [evalS, evalS_congr j q hk a h.1, evalS_congr j q hk b h.2]

/-- Same, with every coordinate agreeing. -/
theorem evalS_ext (q : Int) {m n : List Int} (hk : ∀ k, pget m k = pget n k) :
    ∀ e : Expr, e.evalS q m = e.evalS q n
  | const _ => rfl
  | var k => by simp [evalS, hk k]
  | add a b => by simp only [evalS, evalS_ext q hk a, evalS_ext q hk b]
  | neg a => by simp only [evalS, evalS_ext q hk a]
  | mul a b => by simp only [evalS, evalS_ext q hk a, evalS_ext q hk b]

end Expr

/-! ## Points and boxes -/

/-- Set coordinate `j` of a point, padding with zeros if the point is short. -/
def pset : List Int → Nat → Int → List Int
  | [], 0, v => [v]
  | [], j + 1, v => 0 :: pset [] j v
  | _ :: n, 0, v => v :: n
  | x :: n, j + 1, v => x :: pset n j v

theorem pget_pset_eq : ∀ (n : List Int) (j : Nat) (v : Int), pget (pset n j v) j = v
  | [], 0, _ => rfl
  | [], j + 1, v => pget_pset_eq [] j v
  | _ :: _, 0, _ => rfl
  | _ :: n, j + 1, v => pget_pset_eq n j v

theorem pget_pset_ne : ∀ (n : List Int) {j k : Nat} (v : Int), k ≠ j → pget (pset n j v) k = pget n k
  | [], 0, 0, _, h => absurd rfl h
  | [], 0, _ + 1, _, _ => by simp [pset, pget]
  | [], _ + 1, 0, _, _ => rfl
  | [], j + 1, k + 1, v, h => by
    show pget (pset [] j v) k = pget [] k
    exact pget_pset_ne [] v (by omega)
  | _ :: _, 0, 0, _, h => absurd rfl h
  | _ :: _, 0, _ + 1, _, _ => rfl
  | _ :: _, _ + 1, 0, _, _ => rfl
  | _ :: n, j + 1, k + 1, v, h => pget_pset_ne n v (by omega)

theorem bget_append_lt : ∀ (b c : Box) (k : Nat), k < b.length → bget (b ++ c) k = bget b k
  | [], _, _, h => absurd h (by simp)
  | _ :: _, _, 0, _ => rfl
  | _ :: b, c, k + 1, h => bget_append_lt b c k (by simp at h; omega)

theorem bget_append_ge : ∀ (b c : Box) (k : Nat), b.length ≤ k → bget (b ++ c) k = bget c (k - b.length)
  | [], _, _, _ => by simp
  | _ :: _, _, 0, h => absurd h (by simp)
  | _ :: b, c, k + 1, h => by
    simp only [List.cons_append, bget, List.length_cons]
    rw [bget_append_ge b c k (by simp at h; omega)]
    congr 1; omega

theorem bget_of_ge : ∀ (b : Box) (i : Nat), b.length ≤ i → bget b i = ⟨0, 0⟩
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd h (by simp)
  | _ :: b, i + 1, h => bget_of_ge b i (by simp at h; omega)

theorem length_bset : ∀ (b : Box) (i : Nat) (v : Iv), (bset b i v).length = b.length
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: b, i + 1, v => by simp [bset, length_bset b i v]

/-- Narrow one coordinate's interval to one the point still satisfies. -/
theorem inBox_bset {q : Int} {bx : Box} {n : List Int} {i : Nat} {v : Iv}
    (hn : InBox q bx n) (hi : i < bx.length) (h : q * v.lo ≤ pget n i ∧ pget n i ≤ q * v.hi) :
    InBox q (bset bx i v) n := by
  intro k
  by_cases hk : k = i
  · subst hk; rw [bget_bset_eq bx k hi]; exact h
  · rw [bget_bset_ne bx hk]; exact hn k

end Interval
end TolStack
