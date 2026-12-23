/-
# TolStack.Interval

Stage 1F, part 1: certified bounds for polynomial expressions over a box.

A 2D vector loop with angles does not close linearly. Once each angle is
written through its half-angle tangent and the closure is solved, the output
is a ratio of polynomials in the toleranced inputs. Bounding it over the
tolerance box is then a question about the sign of a polynomial on a box,
which is what this module checks.

**The method.** Interval evaluation of an expression over a box gives a range
that contains every value the expression takes there. It is loose, because a
variable that appears twice is treated as two independent variables, so a
certificate also carries a tree of splits. The checker evaluates every leaf
box and passes only if each leaf's lower bound is non-negative. The split
points are untrusted: any split is sound, a good one just makes the tree small.
The Python side searches for a tree; Lean only checks it.

**Rational points, no rationals.** The claim is about every rational point in
the box, not only the integer ones, without a rational-number library. A point
`x = n / q` is given by integer numerators `n` and one positive denominator
`q`, and `Expr.evalS q n e` is `q ^ deg e * e (n / q)`, an integer. Two lemmas
pin that reading down: `evalS_one` (at `q = 1` it is ordinary evaluation) and
`evalS_scale` (writing the same point as `(k n) / (k q)` multiplies it by
`k ^ deg e`, so its sign does not depend on how the point is written). Real
points then follow by continuity, which is a paper step: see LIMITATIONS.md.

Interval bounds over boxes in proof assistants are well established (the
Flyspeck nonlinear inequalities, Isabelle's `approximation`). What is new here
is only the use: tolerance vector loops, in core Lean with no dependency.
-/

namespace TolStack
namespace Interval

/-! ## Powers, with our own recursion so the lemmas are ours -/

/-- `qp q k = q ^ k`. -/
def qp (q : Int) : Nat → Int
  | 0 => 1
  | k + 1 => q * qp q k

theorem qp_pos {q : Int} (hq : 0 < q) : ∀ k, 0 < qp q k
  | 0 => by simp [qp]
  | k + 1 => by simp only [qp]; exact Int.mul_pos hq (qp_pos hq k)

theorem qp_nonneg {q : Int} (hq : 0 < q) (k : Nat) : 0 ≤ qp q k :=
  Int.le_of_lt (qp_pos hq k)

theorem qp_add (q : Int) (a : Nat) : ∀ b, qp q (a + b) = qp q a * qp q b
  | 0 => by simp [qp]
  | b + 1 => by
    show q * qp q (a + b) = qp q a * (q * qp q b)
    rw [qp_add q a b, ← Int.mul_assoc, Int.mul_comm q, Int.mul_assoc]

theorem qp_one : ∀ k, qp 1 k = 1
  | 0 => rfl
  | k + 1 => by simp [qp, qp_one k]

theorem qp_mul (k q : Int) : ∀ d, qp (k * q) d = qp k d * qp q d
  | 0 => by simp [qp]
  | d + 1 => by
    show k * q * qp (k * q) d = k * qp k d * (q * qp q d)
    rw [qp_mul k q d]
    simp only [Int.mul_assoc, Int.mul_left_comm q]

/-- `q ^ d = q ^ (d - a) * q ^ a` whenever `a ≤ d`. -/
theorem qp_split (q : Int) {a d : Nat} (h : a ≤ d) : qp q d = qp q (d - a) * qp q a := by
  rw [← qp_add]; congr 1; omega

/-! ## Expressions -/

/-- Polynomial expressions with integer coefficients over variables `0, 1, …`. -/
inductive Expr where
  | const (c : Int)
  | var (i : Nat)
  | add (a b : Expr)
  | neg (a : Expr)
  | mul (a b : Expr)
  deriving Repr, Inhabited

namespace Expr

def sub (a b : Expr) : Expr := add a (neg b)

/-- Formal degree, the exponent of `q` in the homogenized evaluation. -/
def deg : Expr → Nat
  | const _ => 0
  | var _ => 1
  | add a b => max a.deg b.deg
  | neg a => a.deg
  | mul a b => a.deg + b.deg

end Expr

/-- Coordinate `i` of a point, `0` past the end. -/
def pget : List Int → Nat → Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: n, i + 1 => pget n i

/-- Scale every numerator by `k`. -/
def pscale (k : Int) (n : List Int) : List Int := n.map (k * ·)

theorem pget_pscale (k : Int) : ∀ (n : List Int) (i : Nat), pget (pscale k n) i = k * pget n i
  | [], _ => by simp [pscale, pget]
  | _ :: _, 0 => by simp [pscale, pget]
  | _ :: n, i + 1 => by simp only [pscale, List.map, pget]; exact pget_pscale k n i

namespace Expr

/-- `q ^ deg e * e (n / q)`: the expression at the rational point `n / q`,
cleared of denominators. -/
def evalS (q : Int) (n : List Int) : Expr → Int
  | const c => c
  | var i => pget n i
  | add a b =>
      qp q (max a.deg b.deg - a.deg) * a.evalS q n
        + qp q (max a.deg b.deg - b.deg) * b.evalS q n
  | neg a => - a.evalS q n
  | mul a b => a.evalS q n * b.evalS q n

/-- Ordinary evaluation at an integer point. -/
def eval (n : List Int) : Expr → Int
  | const c => c
  | var i => pget n i
  | add a b => a.eval n + b.eval n
  | neg a => - a.eval n
  | mul a b => a.eval n * b.eval n

/-- At denominator one, the homogenized evaluation is ordinary evaluation. -/
theorem evalS_one (n : List Int) : ∀ e : Expr, e.evalS 1 n = e.eval n
  | const _ => rfl
  | var _ => rfl
  | add a b => by simp only [evalS, eval, qp_one, Int.one_mul, evalS_one n a, evalS_one n b]
  | neg a => by simp only [evalS, eval, evalS_one n a]
  | mul a b => by simp only [evalS, eval, evalS_one n a, evalS_one n b]

/-- Writing the same rational point as `(k n) / (k q)` scales the value by
`k ^ deg e`. So the sign of `evalS` belongs to the point, not to how the point
is written. -/
theorem evalS_scale (k q : Int) (n : List Int) :
    ∀ e : Expr, e.evalS (k * q) (pscale k n) = qp k e.deg * e.evalS q n
  | const _ => by simp [evalS, deg, qp]
  | var i => by simp [evalS, deg, qp, pget_pscale]
  | add a b => by
    simp only [evalS, deg, evalS_scale k q n a, evalS_scale k q n b, qp_mul]
    generalize hD : max a.deg b.deg = D
    have hal : a.deg ≤ D := hD ▸ Nat.le_max_left _ _
    have hbl : b.deg ≤ D := hD ▸ Nat.le_max_right _ _
    have ha := qp_split k hal
    have hb := qp_split k hbl
    have e1 : qp k (D - a.deg) * qp q (D - a.deg) * (qp k a.deg * evalS q n a)
        = qp k D * (qp q (D - a.deg) * evalS q n a) := by
      rw [ha]; simp only [Int.mul_assoc, Int.mul_left_comm]
    have e2 : qp k (D - b.deg) * qp q (D - b.deg) * (qp k b.deg * evalS q n b)
        = qp k D * (qp q (D - b.deg) * evalS q n b) := by
      rw [hb]; simp only [Int.mul_assoc, Int.mul_left_comm]
    rw [e1, e2, Int.mul_add]
  | neg a => by simp [evalS, deg, evalS_scale k q n a, Int.mul_neg]
  | mul a b => by
    simp only [evalS, deg, evalS_scale k q n a, evalS_scale k q n b, qp_add]
    simp only [Int.mul_assoc, Int.mul_left_comm]

end Expr

/-! ## Intervals and boxes -/

structure Iv where
  lo : Int
  hi : Int
  deriving Repr, Inhabited, DecidableEq

abbrev Box := List Iv

/-- Interval `i` of a box, the degenerate `[0, 0]` past the end. -/
def bget : Box → Nat → Iv
  | [], _ => ⟨0, 0⟩
  | x :: _, 0 => x
  | _ :: b, i + 1 => bget b i

/-- Replace interval `i` (no change past the end). -/
def bset : Box → Nat → Iv → Box
  | [], _, _ => []
  | _ :: b, 0, v => v :: b
  | x :: b, i + 1, v => x :: bset b i v

theorem bget_bset_ne {v : Iv} : ∀ (b : Box) {i j : Nat}, j ≠ i → bget (bset b i v) j = bget b j
  | [], _, _, _ => rfl
  | _ :: _, 0, 0, h => absurd rfl h
  | _ :: _, 0, _ + 1, _ => rfl
  | _ :: _, _ + 1, 0, _ => rfl
  | _ :: b, i + 1, j + 1, h => bget_bset_ne b (i := i) (j := j) (by omega)

theorem bget_bset_eq {v : Iv} : ∀ (b : Box) (i : Nat), i < b.length → bget (bset b i v) i = v
  | [], _, h => absurd h (by simp)
  | _ :: _, 0, _ => rfl
  | _ :: b, i + 1, h => bget_bset_eq b i (by simp at h; omega)

theorem bset_of_ge {v : Iv} : ∀ (b : Box) (i : Nat), b.length ≤ i → bset b i v = b
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd h (by simp)
  | x :: b, i + 1, h => by
    simp only [bset]; rw [bset_of_ge b i (by simp at h; omega)]

/-- The rational point `n / q` lies in the box: every coordinate, including
the ones past the end of the box, which must be zero. -/
def InBox (q : Int) (b : Box) (n : List Int) : Prop :=
  ∀ i, q * (bget b i).lo ≤ pget n i ∧ pget n i ≤ q * (bget b i).hi

def min4 (a b c d : Int) : Int := min (min a b) (min c d)
def max4 (a b c d : Int) : Int := max (max a b) (max c d)

namespace Expr

/-- Interval evaluation over a box. -/
def ieval (bx : Box) : Expr → Iv
  | const c => ⟨c, c⟩
  | var i => bget bx i
  | add a b => ⟨(a.ieval bx).lo + (b.ieval bx).lo, (a.ieval bx).hi + (b.ieval bx).hi⟩
  | neg a => ⟨-(a.ieval bx).hi, -(a.ieval bx).lo⟩
  | mul a b =>
      let x := a.ieval bx
      let y := b.ieval bx
      ⟨min4 (x.lo * y.lo) (x.lo * y.hi) (x.hi * y.lo) (x.hi * y.hi),
       max4 (x.lo * y.lo) (x.lo * y.hi) (x.hi * y.lo) (x.hi * y.hi)⟩

end Expr

/-! ## The product rule -/

/-- A product lies between the least and greatest corner products. -/
theorem corner {x y xl xh yl yh : Int} (hx1 : xl ≤ x) (hx2 : x ≤ xh) (hy1 : yl ≤ y) (hy2 : y ≤ yh) :
    min4 (xl * yl) (xl * yh) (xh * yl) (xh * yh) ≤ x * y ∧
    x * y ≤ max4 (xl * yl) (xl * yh) (xh * yl) (xh * yh) := by
  have hA : (xl * y ≤ x * y ∧ x * y ≤ xh * y) ∨ (xh * y ≤ x * y ∧ x * y ≤ xl * y) := by
    rcases Int.le_total 0 y with h | h
    · exact Or.inl ⟨Int.mul_le_mul_of_nonneg_right hx1 h, Int.mul_le_mul_of_nonneg_right hx2 h⟩
    · exact Or.inr ⟨Int.mul_le_mul_of_nonpos_right hx2 h, Int.mul_le_mul_of_nonpos_right hx1 h⟩
  have hB : ∀ z, (z * yl ≤ z * y ∧ z * y ≤ z * yh) ∨ (z * yh ≤ z * y ∧ z * y ≤ z * yl) := by
    intro z
    rcases Int.le_total 0 z with h | h
    · exact Or.inl ⟨Int.mul_le_mul_of_nonneg_left hy1 h, Int.mul_le_mul_of_nonneg_left hy2 h⟩
    · exact Or.inr ⟨Int.mul_le_mul_of_nonpos_left h hy2, Int.mul_le_mul_of_nonpos_left h hy1⟩
  have h1 := hB xl
  have h2 := hB xh
  unfold min4 max4
  omega

theorem min_mul_nonneg {k : Int} (hk : 0 ≤ k) (a b : Int) : min (k * a) (k * b) = k * min a b := by
  rcases Int.le_total a b with h | h
  · rw [Int.min_eq_left h, Int.min_eq_left (Int.mul_le_mul_of_nonneg_left h hk)]
  · rw [Int.min_eq_right h, Int.min_eq_right (Int.mul_le_mul_of_nonneg_left h hk)]

theorem max_mul_nonneg {k : Int} (hk : 0 ≤ k) (a b : Int) : max (k * a) (k * b) = k * max a b := by
  rcases Int.le_total a b with h | h
  · rw [Int.max_eq_right h, Int.max_eq_right (Int.mul_le_mul_of_nonneg_left h hk)]
  · rw [Int.max_eq_left h, Int.max_eq_left (Int.mul_le_mul_of_nonneg_left h hk)]

theorem min4_mul {k : Int} (hk : 0 ≤ k) (a b c d : Int) :
    min4 (k * a) (k * b) (k * c) (k * d) = k * min4 a b c d := by
  simp only [min4, min_mul_nonneg hk]

theorem max4_mul {k : Int} (hk : 0 ≤ k) (a b c d : Int) :
    max4 (k * a) (k * b) (k * c) (k * d) = k * max4 a b c d := by
  simp only [max4, max_mul_nonneg hk]

/-! ## Soundness of interval evaluation -/

/-- **Interval evaluation encloses the expression** at every rational point of
the box. -/
theorem ieval_sound {q : Int} {bx : Box} {n : List Int} (hq : 0 < q) (hn : InBox q bx n) :
    ∀ e : Expr, qp q e.deg * (e.ieval bx).lo ≤ e.evalS q n ∧
                e.evalS q n ≤ qp q e.deg * (e.ieval bx).hi
  | .const c => by simp [Expr.evalS, Expr.ieval, Expr.deg, qp]
  | .var i => by
    have := hn i
    simp only [Expr.evalS, Expr.ieval, Expr.deg, qp, Int.mul_one]
    exact this
  | .neg a => by
    have ih := ieval_sound hq hn a
    simp only [Expr.evalS, Expr.ieval, Expr.deg, Int.mul_neg]
    omega
  | .add a b => by
    have iha := ieval_sound hq hn a
    have ihb := ieval_sound hq hn b
    simp only [Expr.evalS, Expr.ieval, Expr.deg]
    generalize hD : max a.deg b.deg = D
    have hal : a.deg ≤ D := hD ▸ Nat.le_max_left _ _
    have hbl : b.deg ≤ D := hD ▸ Nat.le_max_right _ _
    have ka := qp_nonneg hq (D - a.deg)
    have kb := qp_nonneg hq (D - b.deg)
    have a1 := Int.mul_le_mul_of_nonneg_left iha.1 ka
    have a2 := Int.mul_le_mul_of_nonneg_left iha.2 ka
    have b1 := Int.mul_le_mul_of_nonneg_left ihb.1 kb
    have b2 := Int.mul_le_mul_of_nonneg_left ihb.2 kb
    rw [← Int.mul_assoc, ← qp_split q hal] at a1 a2
    rw [← Int.mul_assoc, ← qp_split q hbl] at b1 b2
    rw [Int.mul_add, Int.mul_add]
    omega
  | .mul a b => by
    have iha := ieval_sound hq hn a
    have ihb := ieval_sound hq hn b
    have c := corner iha.1 iha.2 ihb.1 ihb.2
    simp only [Expr.evalS, Expr.ieval, Expr.deg, qp_add]
    have hk : 0 ≤ qp q a.deg * qp q b.deg := Int.mul_nonneg (qp_nonneg hq _) (qp_nonneg hq _)
    rw [← min4_mul hk, ← max4_mul hk]
    have e : ∀ u v : Int, qp q a.deg * qp q b.deg * (u * v) = (qp q a.deg * u) * (qp q b.deg * v) := by
      intro u v; simp only [Int.mul_assoc, Int.mul_left_comm]
    simp only [e]
    exact c

/-! ## Split certificates -/

/-- A certificate: a tree of splits. `split i m l r` cuts variable `i` at `m`;
`l` covers the part at or below `m` and `r` the part at or above it. -/
inductive Cert where
  | leaf
  | split (i : Nat) (m : Int) (l r : Cert)
  deriving Repr, Inhabited

/-- The two halves of a box cut at `m` on variable `i`. -/
def lower (bx : Box) (i : Nat) (m : Int) : Box := bset bx i ⟨(bget bx i).lo, m⟩
def upper (bx : Box) (i : Nat) (m : Int) : Box := bset bx i ⟨m, (bget bx i).hi⟩

/-- Every rational point lies in one of the two halves. -/
theorem inBox_halves {q : Int} {bx : Box} {n : List Int} (hn : InBox q bx n) (i : Nat) (m : Int) :
    InBox q (lower bx i m) n ∨ InBox q (upper bx i m) n := by
  by_cases hlen : i < bx.length
  · rcases Int.le_total (pget n i) (q * m) with h | h
    · left
      intro j
      by_cases hj : j = i
      · subst hj; simp only [lower, bget_bset_eq bx j hlen]; exact ⟨(hn j).1, h⟩
      · simp only [lower, bget_bset_ne bx hj]; exact hn j
    · right
      intro j
      by_cases hj : j = i
      · subst hj; simp only [upper, bget_bset_eq bx j hlen]; exact ⟨h, (hn j).2⟩
      · simp only [upper, bget_bset_ne bx hj]; exact hn j
  · left
    simp only [lower, bset_of_ge bx i (by omega)]
    exact hn

/-- The checker: every leaf box must have a non-negative interval lower bound.
Split points are not checked, because every split is sound. -/
def check (e : Expr) : Box → Cert → Bool
  | bx, .leaf => decide (0 ≤ (e.ieval bx).lo)
  | bx, .split i m l r => check e (lower bx i m) l && check e (upper bx i m) r

/-- Strict version: every leaf lower bound must be positive. -/
def checkPos (e : Expr) : Box → Cert → Bool
  | bx, .leaf => decide (0 < (e.ieval bx).lo)
  | bx, .split i m l r => checkPos e (lower bx i m) l && checkPos e (upper bx i m) r

/-- **Soundness.** If the certificate checks, the expression is non-negative
at every rational point of the box. -/
theorem check_sound {e : Expr} {q : Int} (hq : 0 < q) :
    ∀ (bx : Box) (c : Cert) {n : List Int}, check e bx c = true → InBox q bx n → 0 ≤ e.evalS q n
  | bx, .leaf, n, h, hn => by
    simp only [check, decide_eq_true_eq] at h
    exact Int.le_trans (Int.mul_nonneg (qp_nonneg hq _) h) (ieval_sound hq hn e).1
  | bx, .split i m l r, n, h, hn => by
    simp only [check, Bool.and_eq_true] at h
    rcases inBox_halves hn i m with h' | h'
    · exact check_sound hq _ l h.1 h'
    · exact check_sound hq _ r h.2 h'

/-- **Strict soundness.** Positive at every rational point of the box. -/
theorem checkPos_sound {e : Expr} {q : Int} (hq : 0 < q) :
    ∀ (bx : Box) (c : Cert) {n : List Int}, checkPos e bx c = true → InBox q bx n → 0 < e.evalS q n
  | bx, .leaf, n, h, hn => by
    simp only [checkPos, decide_eq_true_eq] at h
    exact Int.lt_of_lt_of_le (Int.mul_pos (qp_pos hq _) h) (ieval_sound hq hn e).1
  | bx, .split i m l r, n, h, hn => by
    simp only [checkPos, Bool.and_eq_true] at h
    rcases inBox_halves hn i m with h' | h'
    · exact checkPos_sound hq _ l h.1 h'
    · exact checkPos_sound hq _ r h.2 h'

/-- Integer points are rational points with denominator one. -/
theorem inBox_one {bx : Box} {n : List Int}
    (h : ∀ i, (bget bx i).lo ≤ pget n i ∧ pget n i ≤ (bget bx i).hi) : InBox 1 bx n := by
  intro i; simp only [Int.one_mul]; exact h i

end Interval
end TolStack
