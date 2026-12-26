/-
# TolStack.CoupledN

Stage 1J: vector loops with any number of coupled unknowns.

Stage 1I closed two residuals in two unknowns and proved uniqueness with a
2 by 2 interval determinant. Past two unknowns a determinant of intervals is
the wrong tool: its expansion has `n!` terms and loses the dependency between
them. This stage replaces it with a test that works for every `n` and needs
no determinant at all.

**Layout.** The variables are the toleranced inputs `0 … p - 1`, then the `n`
unknowns `p … p + n - 1`; their intervals `br` are the branch. The residuals
`F` are any list of expressions; `C` is an integer matrix and the combinations
`G = C F` (one per row) vanish at every closure.

**The band.** As in Stage 1I, an exclusion tree over the branch box: every
leaf lies inside the claimed band box, or carries a residual, a combination,
or the negative of one, that is positive on it (`closure_mem_band`).

**Uniqueness.** Two closures with the same inputs. Move the unknowns from the
first closure to the second one at a time. By `dd_identity`, each step changes
a combination `Gᵢ` by `hⱼ · Sᵢⱼ`, with `h` the difference of the closures and
`Sᵢⱼ` a divided difference, all read at one point that holds both closures.
The changes telescope: `Σⱼ Sᵢⱼ hⱼ = 0` for every row `i` (`row_sum`). If on
every leaf of a tree over pairs of points of the band each row of the slope
matrix is **strictly diagonally dominant**, `|Sᵢᵢ| > Σⱼ≠ᵢ |Sᵢⱼ|` for every
value the intervals allow, then `h = 0` (`dom_zero`, `closure_unique`): take
the largest `|hᵢ|`; row `i` gives `|Sᵢᵢ| |hᵢ| ≤ Σⱼ≠ᵢ |Sᵢⱼ| |hᵢ|`. With `C` near
the inverse of the slope matrix at the nominal closure, `G = C F` makes the
slope matrix near a multiple of the identity, which is what the test needs.
This is the interval Newton (Krawczyk) uniqueness test, again with slopes in
place of derivatives, and with no determinant in it.

**Existence,** for an integer build, is the Poincaré–Miranda theorem on a
small box: `Gᵢ < 0` on the face `yᵢ = loᵢ` and `Gᵢ > 0` on `yᵢ = hiᵢ`, for
every `i`, at every rational point of each face (`Miranda`, checked in Lean).
The theorem itself needs the reals and is a paper step. `combo_zero_inv`
makes the combinations exactly as good as the residuals: an integer matrix `D`
with `D C = s I`, `s ≠ 0`, checked by computation, shows `G = 0` forces
`F = 0`.
-/
import TolStack.Coupled

namespace TolStack
namespace CoupledN

open Interval Expr Coupled

/-! ## Finite sums and absolute values -/

/-- `Σ_{j < k} f j`. -/
def sumTo : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | k + 1, f => sumTo k f + f k

theorem sumTo_congr {f g : Nat → Int} : ∀ (k : Nat), (∀ j, j < k → f j = g j) → sumTo k f = sumTo k g
  | 0, _ => rfl
  | k + 1, h => by
    simp only [sumTo]
    rw [sumTo_congr k (fun j hj => h j (by omega)), h k (by omega)]

theorem sumTo_zero {f : Nat → Int} (k : Nat) (h : ∀ j, j < k → f j = 0) : sumTo k f = 0 := by
  rw [sumTo_congr k h]
  induction k with
  | zero => rfl
  | succ k ih => simp only [sumTo]; rw [ih (fun j hj => h j (by omega))]; rfl

theorem sumTo_mul_left (c : Int) (f : Nat → Int) : ∀ k, sumTo k (fun j => c * f j) = c * sumTo k f
  | 0 => by simp [sumTo]
  | k + 1 => by simp only [sumTo]; rw [sumTo_mul_left c f k, Int.mul_add]

theorem sumTo_add (f g : Nat → Int) : ∀ k, sumTo k (fun j => f j + g j) = sumTo k f + sumTo k g
  | 0 => by simp [sumTo]
  | k + 1 => by simp only [sumTo]; rw [sumTo_add f g k]; omega

theorem sumTo_le {f g : Nat → Int} : ∀ (k : Nat), (∀ j, j < k → f j ≤ g j) → sumTo k f ≤ sumTo k g
  | 0, _ => Int.le_refl _
  | k + 1, h => by
    simp only [sumTo]
    have := sumTo_le k (fun j hj => h j (by omega))
    have := h k (by omega)
    omega

/-- Pull one term out of a sum. -/
theorem sumTo_split (f : Nat → Int) {i : Nat} : ∀ (k : Nat), i < k →
    sumTo k f = f i + sumTo k (fun j => if j = i then 0 else f j)
  | 0, h => absurd h (by omega)
  | k + 1, h => by
    simp only [sumTo]
    by_cases hk : k = i
    · subst hk
      have e : sumTo k (fun j => if j = k then 0 else f j) = sumTo k f :=
        sumTo_congr k (fun j hj => by simp [show j ≠ k by omega])
      rw [e]; simp; omega
    · have hik : i < k := by omega
      rw [sumTo_split f k hik]
      simp only [hk, if_false]
      omega

/-- Exchange the order of a double sum. -/
theorem sumTo_comm (f : Nat → Nat → Int) (b : Nat) : ∀ a,
    sumTo a (fun i => sumTo b (fun k => f i k)) = sumTo b (fun k => sumTo a (fun i => f i k))
  | 0 => by
    simp only [sumTo]
    exact (sumTo_zero b (fun _ _ => rfl)).symm
  | a + 1 => by
    simp only [sumTo]
    rw [sumTo_comm f b a, ← sumTo_add]

/-- Absolute value. -/
def ab (x : Int) : Int := if 0 ≤ x then x else -x

theorem ab_nonneg (x : Int) : 0 ≤ ab x := by unfold ab; split <;> omega
theorem le_ab (x : Int) : x ≤ ab x := by unfold ab; split <;> omega
theorem neg_le_ab (x : Int) : -x ≤ ab x := by unfold ab; split <;> omega
theorem ab_eq_zero {x : Int} (h : ab x = 0) : x = 0 := by unfold ab at h; split at h <;> omega
theorem ab_neg (x : Int) : ab (-x) = ab x := by unfold ab; split <;> split <;> omega

theorem ab_add_le (x y : Int) : ab (x + y) ≤ ab x + ab y := by
  unfold ab; split <;> split <;> split <;> omega

theorem ab_mul (x y : Int) : ab (x * y) = ab x * ab y := by
  rcases Int.le_total 0 x with hx | hx <;> rcases Int.le_total 0 y with hy | hy
  · have := Int.mul_nonneg hx hy; simp [ab, hx, hy, this]
  · have h1 : x * y ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos hx hy
    unfold ab
    by_cases h0 : 0 ≤ x * y
    · have : x * y = 0 := by omega
      rw [if_pos h0, this]
      rcases Int.mul_eq_zero.mp this with h | h
      · subst h; simp
      · subst h; simp
    · rw [if_neg h0, if_pos hx]
      by_cases hy0 : 0 ≤ y
      · have : y = 0 := by omega
        subst this; simp
      · rw [if_neg hy0, Int.mul_neg]
  · have h1 : x * y ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hx hy
    unfold ab
    by_cases h0 : 0 ≤ x * y
    · have : x * y = 0 := by omega
      rw [if_pos h0, this]
      rcases Int.mul_eq_zero.mp this with h | h
      · subst h; simp
      · subst h; simp
    · rw [if_neg h0, if_pos hy]
      by_cases hx0 : 0 ≤ x
      · have : x = 0 := by omega
        subst this; simp
      · rw [if_neg hx0, Int.neg_mul]
  · have h1 : 0 ≤ x * y := Int.mul_nonneg_of_nonpos_of_nonpos hx hy
    unfold ab
    rw [if_pos h1]
    by_cases hx0 : 0 ≤ x
    · have : x = 0 := by omega
      subst this; simp
    · by_cases hy0 : 0 ≤ y
      · have : y = 0 := by omega
        subst this; simp
      · rw [if_neg hx0, if_neg hy0, Int.neg_mul_neg]

theorem ab_sumTo_le (f : Nat → Int) : ∀ k, ab (sumTo k f) ≤ sumTo k (fun j => ab (f j))
  | 0 => by simp [sumTo, ab]
  | k + 1 => by
    simp only [sumTo]
    have := ab_sumTo_le f k
    have := ab_add_le (sumTo k f) (f k)
    omega

/-- Some index of `0 … k - 1` has the largest `|h|`. -/
theorem exists_max (h : Nat → Int) : ∀ k, 0 < k → ∃ i, i < k ∧ ∀ j, j < k → ab (h j) ≤ ab (h i)
  | 0, hk => absurd hk (by omega)
  | 1, _ => ⟨0, by omega, fun j hj => by
      have : j = 0 := by omega
      subst this; exact Int.le_refl _⟩
  | k + 2, _ => by
    obtain ⟨i, hi, hm⟩ := exists_max h (k + 1) (by omega)
    by_cases hle : ab (h (k + 1)) ≤ ab (h i)
    · refine ⟨i, by omega, fun j hj => ?_⟩
      by_cases hj' : j = k + 1
      · subst hj'; exact hle
      · exact hm j (by omega)
    · refine ⟨k + 1, by omega, fun j hj => ?_⟩
      by_cases hj' : j = k + 1
      · subst hj'; exact Int.le_refl _
      · have := hm j (by omega); omega

/-! ## Magnitude and mignitude of an interval -/

/-- The largest absolute value in an interval. -/
def mag (v : Iv) : Int := max (ab v.lo) (ab v.hi)

/-- The smallest absolute value in an interval: zero if it straddles zero. -/
def mig (v : Iv) : Int := if 0 < v.lo then v.lo else if v.hi < 0 then -v.hi else 0

theorem ab_le_mag {K a : Int} {v : Iv} (hK : 0 ≤ K) (h1 : K * v.lo ≤ a) (h2 : a ≤ K * v.hi) :
    ab a ≤ K * mag v := by
  have m1 : K * (-v.lo) ≤ K * mag v :=
    Int.mul_le_mul_of_nonneg_left (Int.le_trans (neg_le_ab v.lo) (Int.le_max_left _ _)) hK
  have m2 : K * v.hi ≤ K * mag v :=
    Int.mul_le_mul_of_nonneg_left (Int.le_trans (le_ab v.hi) (Int.le_max_right _ _)) hK
  rw [Int.mul_neg] at m1
  unfold ab; split <;> omega

theorem mig_le_ab {K a : Int} {v : Iv} (hK : 0 ≤ K) (h1 : K * v.lo ≤ a) (h2 : a ≤ K * v.hi) :
    K * mig v ≤ ab a := by
  unfold mig
  by_cases hl : 0 < v.lo
  · rw [if_pos hl]
    have : 0 ≤ K * v.lo := Int.mul_nonneg hK (by omega)
    have := le_ab a; omega
  · rw [if_neg hl]
    by_cases hh : v.hi < 0
    · rw [if_pos hh, Int.mul_neg]
      have : K * v.hi ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos hK (by omega)
      have := neg_le_ab a; omega
    · rw [if_neg hh, Int.mul_zero]; exact ab_nonneg a

/-- **Strict diagonal dominance forces the zero solution.** If every row of
`a` lies, entry by entry, in `K i` times the intervals `iv i j`, and in each
row the diagonal interval's smallest magnitude beats the sum of the others'
largest, then `Σⱼ hⱼ aᵢⱼ = 0` for every row forces `h = 0`. -/
theorem dom_zero {n : Nat} {a : Nat → Nat → Int} {h K : Nat → Int} {iv : Nat → Nat → Iv}
    (hK : ∀ i, i < n → 0 < K i)
    (hb : ∀ i, i < n → ∀ j, j < n → K i * (iv i j).lo ≤ a i j ∧ a i j ≤ K i * (iv i j).hi)
    (hrow : ∀ i, i < n → sumTo n (fun j => h j * a i j) = 0)
    (hdom : ∀ i, i < n → sumTo n (fun j => if j = i then 0 else mag (iv i j)) < mig (iv i i)) :
    ∀ j, j < n → h j = 0 := by
  intro j hj
  obtain ⟨i, hi, hmax⟩ := exists_max h n (by omega)
  suffices hz : ab (h i) = 0 by
    have := hmax j hj
    have := ab_nonneg (h j)
    exact ab_eq_zero (by omega)
  rcases Int.lt_or_eq_of_le (ab_nonneg (h i)) with hpos | hz
  · exfalso
    have r := hrow i hi
    rw [sumTo_split _ n hi] at r
    have hKi := hK i hi
    -- |h i| |a i i| ≤ Σ_{j ≠ i} |h j| |a i j|
    have e1 : ab (h i * a i i) =
        ab (sumTo n (fun j => if j = i then 0 else h j * a i j)) := by
      rw [show h i * a i i = -(sumTo n (fun j => if j = i then 0 else h j * a i j)) by omega, ab_neg]
    have e2 := ab_sumTo_le (fun j => if j = i then 0 else h j * a i j) n
    have e3 : sumTo n (fun j => ab (if j = i then 0 else h j * a i j)) ≤
        sumTo n (fun j => ab (h i) * (K i * (if j = i then 0 else mag (iv i j)))) := by
      apply sumTo_le
      intro k hk
      by_cases hki : k = i
      · simp [hki, ab]
      · simp only [hki, if_false]
        rw [ab_mul]
        have b := hb i hi k hk
        have m := ab_le_mag (Int.le_of_lt hKi) b.1 b.2
        have hm := hmax k hk
        have p1 := Int.mul_le_mul_of_nonneg_right hm (ab_nonneg (a i k))
        have p2 := Int.mul_le_mul_of_nonneg_left m (ab_nonneg (h i))
        exact Int.le_trans p1 p2
    rw [sumTo_mul_left, sumTo_mul_left] at e3
    have bd := hb i hi i hi
    have mi := mig_le_ab (Int.le_of_lt hKi) bd.1 bd.2
    have e4 : ab (h i) * (K i * mig (iv i i)) ≤ ab (h i * a i i) := by
      rw [ab_mul]; exact Int.mul_le_mul_of_nonneg_left mi (ab_nonneg _)
    have key : ab (h i) * K i * mig (iv i i) ≤
        ab (h i) * K i * sumTo n (fun j => if j = i then 0 else mag (iv i j)) := by
      simp only [Int.mul_assoc]; omega
    have hc : 0 < ab (h i) * K i := Int.mul_pos hpos hKi
    have := Int.le_of_mul_le_mul_left key hc
    have := hdom i hi
    omega
  · exact hz.symm

/-! ## Variables below a bound, under renaming -/

theorem vlt_mono {L L' : Nat} (hL : L ≤ L') : ∀ e : Expr, e.vlt L = true → e.vlt L' = true
  | const _, _ => rfl
  | var k, h => by simp only [vlt, decide_eq_true_eq] at h ⊢; omega
  | add a b, h => by
    simp only [vlt, Bool.and_eq_true] at h ⊢; exact ⟨vlt_mono hL a h.1, vlt_mono hL b h.2⟩
  | neg a, h => by simp only [vlt] at h ⊢; exact vlt_mono hL a h
  | mul a b, h => by
    simp only [vlt, Bool.and_eq_true] at h ⊢; exact ⟨vlt_mono hL a h.1, vlt_mono hL b h.2⟩

theorem vlt_subst {L i k : Nat} (hk : k < L) : ∀ e : Expr, e.vlt L = true → (e.subst i k).vlt L = true
  | const _, _ => rfl
  | var v, h => by
    by_cases hv : v = i
    · simp [subst, hv, vlt, hk]
    · simp only [subst, hv, if_false]; exact h
  | add a b, h => by
    simp only [vlt, Bool.and_eq_true] at h
    simp only [subst, vlt, vlt_subst hk a h.1, vlt_subst hk b h.2, Bool.and_self]
  | neg a, h => by simp only [vlt] at h; simp only [subst, vlt, vlt_subst hk a h]
  | mul a b, h => by
    simp only [vlt, Bool.and_eq_true] at h
    simp only [subst, vlt, vlt_subst hk a h.1, vlt_subst hk b h.2, Bool.and_self]

/-! ## Combinations of residuals -/

/-- `Σₖ cₖ fₖ`, as an expression. -/
def comb : List Int → List Expr → Expr
  | c :: cs, f :: fs => .add (.mul (.const c) f) (comb cs fs)
  | _, _ => .const 0

theorem comb_zero {q : Int} {m : List Int} : ∀ (cs : List Int) (fs : List Expr),
    (∀ f, f ∈ fs → f.evalS q m = 0) → (comb cs fs).evalS q m = 0
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | c :: cs, f :: fs, h => by
    have h0 := h f (List.mem_cons_self ..)
    have h1 := comb_zero cs fs (fun g hg => h g (List.mem_cons_of_mem _ hg))
    simp [comb, evalS, h0, h1]

theorem comb_vlt {V : Nat} : ∀ (cs : List Int) (fs : List Expr),
    (∀ f, f ∈ fs → f.vlt V = true) → (comb cs fs).vlt V = true
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | c :: cs, f :: fs, h => by
    have h0 := h f (List.mem_cons_self ..)
    have h1 := comb_vlt cs fs (fun g hg => h g (List.mem_cons_of_mem _ hg))
    simp [comb, vlt, h0, h1]

/-- The degree of a full-length combination of `fs`. -/
def cdeg : List Expr → Nat
  | [] => 0
  | f :: fs => max f.deg (cdeg fs)

/-- The positive weight that `evalS` puts on `fs[k]` in a combination. -/
def wt (q : Int) : List Expr → Nat → Int
  | [], _ => 0
  | f :: fs, 0 => qp q (max f.deg (cdeg fs) - f.deg)
  | f :: fs, k + 1 => qp q (max f.deg (cdeg fs) - cdeg fs) * wt q fs k

theorem deg_comb : ∀ (cs : List Int) (fs : List Expr), cs.length = fs.length →
    (comb cs fs).deg = cdeg fs
  | [], [], _ => rfl
  | [], _ :: _, h => absurd h (by simp)
  | _ :: _, [], h => absurd h (by simp)
  | c :: cs, f :: fs, h => by
    simp only [comb, deg, cdeg, Nat.zero_add]
    rw [deg_comb cs fs (by simpa using h)]

theorem wt_pos {q : Int} (hq : 0 < q) : ∀ (fs : List Expr) (k : Nat), k < fs.length → 0 < wt q fs k
  | [], _, h => absurd h (by simp)
  | f :: fs, 0, _ => by
    simp only [wt]
    exact qp_pos hq _
  | f :: fs, k + 1, h => by
    simp only [wt]
    exact Int.mul_pos (qp_pos hq _) (wt_pos hq fs k (by simpa using h))

theorem sumTo_succ_left (f : Nat → Int) : ∀ k, sumTo (k + 1) f = f 0 + sumTo k (fun j => f (j + 1))
  | 0 => by simp [sumTo]
  | k + 1 => by
    rw [sumTo, sumTo_succ_left f k, sumTo]; omega

/-- A full-length combination evaluates to `Σₖ cₖ wₖ fₖ`. -/
theorem comb_eval (q : Int) (m : List Int) : ∀ (cs : List Int) (fs : List Expr), cs.length = fs.length →
    (comb cs fs).evalS q m =
      sumTo fs.length (fun k => cs.getD k 0 * (wt q fs k * (fs.getD k (.const 0)).evalS q m))
  | [], [], _ => rfl
  | [], _ :: _, h => absurd h (by simp)
  | _ :: _, [], h => absurd h (by simp)
  | c :: cs, f :: fs, h => by
    have hl : cs.length = fs.length := by simpa using h
    simp only [comb, evalS, deg, Nat.zero_add, List.length_cons]
    rw [sumTo_succ_left, deg_comb cs fs hl, comb_eval q m cs fs hl]
    simp only [List.getD_cons_zero, List.getD_cons_succ, wt]
    rw [← sumTo_mul_left]
    congr 1
    · simp only [Int.mul_left_comm]
    · apply sumTo_congr; intro j _; simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

/-! ## The loop -/

/-- Residuals `F` in the inputs `0 … p - 1` (intervals `inp`) and the `n`
unknowns `p … p + n - 1` (intervals `br`, the branch). `C` gives the
combinations `G = C F`, one per row. -/
structure LoopN where
  F : List Expr
  inp : Box
  br : Box
  C : List (List Int)
  deriving Repr, Inhabited

namespace LoopN

variable (L : LoopN)

/-- Number of inputs. -/
def p : Nat := L.inp.length
/-- Number of unknowns. -/
def n : Nat := L.br.length
/-- Number of variables; the second value of unknown `j` lives in `V + j`. -/
def V : Nat := L.p + L.n
/-- The box: inputs, then the branch. -/
def bx : Box := L.inp ++ L.br

/-- The combinations, one per row of `C`. -/
def G : List Expr := L.C.map fun r => comb r L.F

/-- Combination `i`. -/
def row (i : Nat) : Expr := L.G.getD i (.const 0)

/-- The expressions that may exclude a leaf. Each vanishes at every closure. -/
def excl : List Expr := L.F ++ L.F.map .neg ++ L.G ++ L.G.map .neg

/-- A closure: a rational point `m / q` of the box where every residual vanishes. -/
def Closes (q : Int) (m : List Int) : Prop :=
  0 < q ∧ InBox q L.bx m ∧ ∀ f, f ∈ L.F → f.evalS q m = 0

/-- The band box: the branch narrowed to `band`. -/
def bandBox (band : List Iv) : Box := L.inp ++ band

/-- Pairs of points of the band: the second point's unknowns in `V …`. -/
def pairBox (band : List Iv) : Box := L.inp ++ band ++ band

/-- The exclusion checker. -/
def checkX (B : Box) : Box → XCert → Bool
  | bx, .inner => boxIn bx B
  | bx, .excl k => leafPos (L.excl.getD k (.const 0)) bx
  | bx, .split i m l r => checkX B (lower bx i m) l && checkX B (upper bx i m) r

theorem checkX_split {B bx : Box} {i : Nat} {m : Int} {l r : XCert}
    (hl : L.checkX B (lower bx i m) l = true) (hr : L.checkX B (upper bx i m) r = true) :
    L.checkX B bx (.split i m l r) = true := by
  simp only [checkX, hl, hr, Bool.and_self]

/-- `g` with the first `j` unknowns renamed to their second values. -/
def pre (g : Expr) : Nat → Expr
  | 0 => g
  | j + 1 => (pre g j).subst (L.p + j) (L.V + j)

/-- The slope of `g` in unknown `j`, after unknowns `0 … j - 1` have moved. -/
def slope (g : Expr) (j : Nat) : Expr := (L.pre g j).dd (L.p + j) (L.V + j)

/-- Leaf test: every row of the slope matrix of `G` is strictly diagonally
dominant over the leaf. -/
def domLeaf (b : Box) : Bool :=
  (List.range L.n).all fun i =>
    decide (sumTo L.n (fun j => if j = i then 0 else mag ((L.slope (L.row i) j).ieval b))
      < mig ((L.slope (L.row i) i).ieval b))

/-- Well formed: every residual uses no variable past the unknowns. -/
def wellFormed : Bool := L.F.all fun f => f.vlt L.V

variable {L}

theorem getD_mem_or {α : Type} {d : α} : ∀ (l : List α) (k : Nat), l.getD k d ∈ l ∨ l.getD k d = d
  | [], _ => Or.inr rfl
  | x :: _, 0 => Or.inl (List.mem_cons_self ..)
  | _ :: l, k + 1 => by
    simp only [List.getD_cons_succ]
    rcases getD_mem_or l k with h | h
    · exact Or.inl (List.mem_cons_of_mem _ h)
    · exact Or.inr h

theorem getD_lt {α : Type} {l : List α} {i : Nat} (d : α) (h : i < l.length) : l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

theorem G_zero {q : Int} {m : List Int} (h : ∀ f, f ∈ L.F → f.evalS q m = 0) :
    ∀ g, g ∈ L.G → g.evalS q m = 0 := by
  intro g hg
  simp only [G, List.mem_map] at hg
  obtain ⟨r, _, rfl⟩ := hg
  exact comb_zero r L.F h

theorem row_zero {q : Int} {m : List Int} (h : ∀ f, f ∈ L.F → f.evalS q m = 0) (i : Nat) :
    (L.row i).evalS q m = 0 := by
  rcases getD_mem_or L.G i (d := .const 0) with hm | hm
  · exact G_zero h _ hm
  · simp only [row, hm]; rfl

theorem excl_zero {q : Int} {m : List Int} (h : ∀ f, f ∈ L.F → f.evalS q m = 0) :
    ∀ k, (L.excl.getD k (.const 0)).evalS q m = 0 := by
  intro k
  rcases getD_mem_or L.excl k (d := .const 0) with hm | hm
  · generalize L.excl.getD k (.const 0) = e at hm ⊢
    simp only [excl, List.mem_append, List.mem_map] at hm
    rcases hm with ((hm | ⟨f, hf, rfl⟩) | hm) | ⟨g, hg, rfl⟩
    · exact h _ hm
    · simp [evalS, h f hf]
    · exact G_zero h _ hm
    · simp [evalS, G_zero h g hg]
  · rw [hm]; rfl

theorem checkX_sound {B : Box} {q : Int} (hq : 0 < q) :
    ∀ (bx : Box) (c : XCert) {m : List Int}, L.checkX B bx c = true → InBox q bx m →
      (∀ f, f ∈ L.F → f.evalS q m = 0) → InBox q B m
  | bx, .inner, _, h, hn, _ => inBox_of_boxIn (Int.le_of_lt hq) h hn
  | bx, .excl k, _, h, hn, hf => by
    have := leafPos_sound hq hn h
    rw [excl_zero hf k] at this
    omega
  | bx, .split i m l r, _, h, hn, hf => by
    simp only [checkX, Bool.and_eq_true] at h
    rcases inBox_halves hn i m with h' | h'
    · exact checkX_sound hq _ l h.1 h' hf
    · exact checkX_sound hq _ r h.2 h' hf

/-! ## The path between two closures -/

theorem deg_pre (g : Expr) : ∀ j, (L.pre g j).deg = g.deg
  | 0 => rfl
  | j + 1 => by simp only [pre]; rw [deg_subst, deg_pre g j]

theorem vlt_pre {g : Expr} (hg : g.vlt L.V = true) : ∀ j, (L.pre g j).vlt (L.V + j) = true
  | 0 => hg
  | j + 1 => by
    simp only [pre]
    exact vlt_subst (by omega) _ (vlt_mono (by omega) _ (vlt_pre hg j))

/-- **The renamed expression reads the moved point.** `pre g j` at `w` is `g`
at any point `z` that takes, below `V`, the second values `w (V + k)` for the
first `j` unknowns and `w` elsewhere. -/
theorem eval_pre {g : Expr} (hg : g.vlt L.V = true) (q : Int) :
    ∀ j, L.p + j ≤ L.V → ∀ (w z : List Int),
      (∀ k, k < L.V → pget z k = if L.p ≤ k ∧ k < L.p + j then pget w (k - L.p + L.V) else pget w k) →
      (L.pre g j).evalS q w = g.evalS q z
  | 0, _, w, z, hz => by
    simp only [pre]
    exact evalS_congr_lt q (fun k hk => by rw [hz k hk]; simp; omega) g hg
  | j + 1, hj, w, z, hz => by
    simp only [pre]
    let w' := pset w (L.p + j) (pget w (L.V + j))
    have hav : (L.pre g j).avoids (L.V + j) = true :=
      avoids_of_vlt (Nat.le_refl _) _ (vlt_pre hg j)
    rw [evalS_subst (L.p + j) (L.V + j) q (n := w') (by simp only [w', pget_pset_eq])
      (fun k hk _ => by simp only [w', pget_pset_ne _ _ hk]) _ hav]
    apply eval_pre hg q j (by omega) w' z
    intro k hk
    rw [hz k hk]
    by_cases h1 : L.p ≤ k ∧ k < L.p + j
    · rw [if_pos ⟨h1.1, by omega⟩, if_pos h1]
      simp only [w']; rw [pget_pset_ne _ _ (by omega)]
    · rw [if_neg h1]
      by_cases h2 : k = L.p + j
      · subst h2
        rw [if_pos ⟨by omega, by omega⟩]
        simp only [w', pget_pset_eq]
        congr 1; omega
      · rw [if_neg (by omega)]
        simp only [w']; rw [pget_pset_ne _ _ h2]

/-- The largest slope degree in a row. -/
def dmax (g : Expr) : Nat → Nat
  | 0 => 0
  | k + 1 => max (dmax g k) (L.slope g k).deg

theorem le_dmax (g : Expr) : ∀ (k j : Nat), j < k → (L.slope g j).deg ≤ dmax (L := L) g k
  | 0, _, h => absurd h (by omega)
  | k + 1, j, h => by
    simp only [dmax]
    by_cases hj : j = k
    · subst hj; exact Nat.le_max_right _ _
    · exact Nat.le_trans (le_dmax g k j (by omega)) (Nat.le_max_left _ _)

/-- The point that holds two closures: `m₁` below `V`, then the unknowns of
`m₂`. -/
def joint (L : LoopN) (m₁ m₂ : List Int) : List Int :=
  (List.range L.V).map (pget m₁) ++ (List.range L.n).map (fun j => pget m₂ (L.p + j))

theorem pget_joint (m₁ m₂ : List Int) (k : Nat) :
    pget (L.joint m₁ m₂) k =
      if k < L.V then pget m₁ k else if k < L.V + L.n then pget m₂ (L.p + (k - L.V)) else 0 := by
  simp only [joint]
  by_cases hk : k < L.V
  · rw [pget_append_lt _ _ k (by simp; exact hk), pget_range_map]; simp [hk]
  · rw [pget_append_ge _ _ k (by simp; omega), pget_range_map]
    simp only [List.length_map, List.length_range, hk, if_false]
    by_cases h2 : k < L.V + L.n
    · rw [if_pos (by omega), if_pos h2]
    · rw [if_neg (by omega), if_neg h2]

/-- **One row of the uniqueness system.** For any `g` that vanishes at two
closures with the same inputs, the moves `h` of the unknowns satisfy
`Σⱼ hⱼ aⱼ = 0`, where `aⱼ` is the slope in unknown `j` at the joint point,
scaled to the row's common degree. -/
theorem row_sum {g : Expr} (hg : g.vlt L.V = true) {q : Int} (hq : 0 < q) {m₁ m₂ : List Int}
    (h₁ : g.evalS q m₁ = 0) (h₂ : g.evalS q m₂ = 0) (hx : ∀ k, k < L.p → pget m₁ k = pget m₂ k) :
    sumTo L.n (fun j => (pget m₂ (L.p + j) - pget m₁ (L.p + j)) *
      ((L.slope g j).evalS q (L.joint m₁ m₂) * qp q (dmax (L := L) g L.n - (L.slope g j).deg))) = 0 := by
  have hV : L.V = L.p + L.n := rfl
  let m := L.joint m₁ m₂
  let d := dmax (L := L) g L.n
  have hm : ∀ k, k < L.V → pget m k = pget m₁ k := by
    intro k hk; simp only [m]; rw [pget_joint]; simp [hk]
  have hm2 : ∀ j, j < L.n → pget m (L.V + j) = pget m₂ (L.p + j) := by
    intro j hj; simp only [m]; rw [pget_joint]
    rw [if_neg (by omega), if_pos (by omega)]; congr 2; omega
  have step : ∀ j, j < L.n →
      ((L.pre g (j + 1)).evalS q m - (L.pre g j).evalS q m) * qp q (d + 1) =
        qp q g.deg * ((pget m₂ (L.p + j) - pget m₁ (L.p + j)) *
          ((L.slope g j).evalS q m * qp q (d - (L.slope g j).deg))) := by
    intro j hj
    have A := dd_identity (L.p + j) (L.V + j) q m (L.pre g j)
    have e1 : (L.pre g j).subst (L.p + j) (L.V + j) = L.pre g (j + 1) := rfl
    rw [e1, deg_pre, hm2 j hj, hm _ (by omega)] at A
    have hle : (L.slope g j).deg ≤ d := le_dmax g L.n j hj
    have sp : qp q (d + 1) = qp q (d - (L.slope g j).deg) * qp q ((L.slope g j).deg + 1) := by
      rw [← qp_add]; congr 1; omega
    rw [sp]
    simp only [slope] at A ⊢
    generalize qp q (d - ((L.pre g j).dd (L.p + j) (L.V + j)).deg) = P at *
    grind
  have tele : ∀ J, J ≤ L.n →
      ((L.pre g J).evalS q m - g.evalS q m) * qp q (d + 1) =
        qp q g.deg * sumTo J (fun j => (pget m₂ (L.p + j) - pget m₁ (L.p + j)) *
          ((L.slope g j).evalS q m * qp q (d - (L.slope g j).deg))) := by
    intro J
    induction J with
    | zero => intro _; simp [pre, sumTo]
    | succ J ih =>
      intro hJ
      simp only [sumTo]
      have s := step J (by omega)
      have i := ih (by omega)
      rw [Int.mul_add, ← i, ← s]
      grind
  have e0 : g.evalS q m = 0 := by rw [evalS_congr_lt q hm g hg, h₁]
  have en : (L.pre g L.n).evalS q m = 0 := by
    rw [eval_pre hg q L.n (by omega) m m₂ ?_, h₂]
    intro k hk
    by_cases h1 : L.p ≤ k ∧ k < L.p + L.n
    · rw [if_pos h1, show k - L.p + L.V = L.V + (k - L.p) by omega, hm2 (k - L.p) (by omega)]
      congr 1; omega
    · rw [if_neg h1, hm k hk, hx k (by omega)]
  have t := tele L.n (Nat.le_refl _)
  rw [en, e0, Int.sub_zero, Int.zero_mul] at t
  rcases Int.mul_eq_zero.mp t.symm with h | h
  · exact absurd h (Int.ne_of_gt (qp_pos hq _))
  · exact h

/-! ## What a certificate proves -/

/-- What a checked certificate gives, for the band `band` (one interval per
unknown). -/
structure Facts (L : LoopN) (band : List Iv) : Prop where
  hw : L.wellFormed = true
  hlen : band.length = L.n
  inBand : ∀ q m, 0 < q → InBox q L.bx m → (∀ f, f ∈ L.F → f.evalS q m = 0) → InBox q (L.bandBox band) m
  pairs : ∀ q m, InBox q (L.pairBox band) m → ∃ b, L.domLeaf b = true ∧ InBox q b m

theorem facts_of_parts {band : List Iv} {cx : XCert} {cu : Cert}
    (hw : L.wellFormed = true) (hlen : decide (band.length = L.n) = true)
    (hx : L.checkX (L.bandBox band) L.bx cx = true)
    (hu : checkTree L.domLeaf (L.pairBox band) cu = true) : L.Facts band :=
  ⟨hw, of_decide_eq_true hlen, fun _ _ hq hn hf => checkX_sound hq _ cx hx hn hf,
    fun _ _ hm => checkTree_sound _ cu hu hm⟩

variable {band : List Iv}

theorem F_vlt (hw : L.wellFormed = true) : ∀ f, f ∈ L.F → f.vlt L.V = true := by
  simp only [wellFormed, List.all_eq_true] at hw
  exact hw

theorem row_vlt (hw : L.wellFormed = true) (i : Nat) : (L.row i).vlt L.V = true := by
  rcases getD_mem_or L.G i (d := .const 0) with hm | hm
  · simp only [G, List.mem_map] at hm
    obtain ⟨r, _, he⟩ := hm
    simp only [row, G]; rw [← he]
    exact comb_vlt r L.F (F_vlt hw)
  · simp only [row, hm]; rfl

/-- **Every closure lies in the band**, every unknown, at every rational point
of the box. -/
theorem closure_mem_band (hf : L.Facts band) {q : Int} {m : List Int} (hc : L.Closes q m) :
    ∀ j, j < L.n → q * (bget band j).lo ≤ pget m (L.p + j) ∧ pget m (L.p + j) ≤ q * (bget band j).hi := by
  intro j _
  have hb := hf.inBand q m hc.1 hc.2.1 hc.2.2 (L.p + j)
  simp only [bandBox] at hb
  rw [bget_append_ge _ _ _ (by simp only [p]; omega)] at hb
  simp only [p, Nat.add_sub_cancel_left] at hb
  exact hb

/-- **One closure per build.** Two closures with the same inputs (over a
common denominator) have the same unknowns. -/
theorem closure_unique (hf : L.Facts band) {q : Int} {m₁ m₂ : List Int}
    (h₁ : L.Closes q m₁) (h₂ : L.Closes q m₂) (hx : ∀ k, k < L.p → pget m₁ k = pget m₂ k) :
    ∀ j, j < L.n → pget m₁ (L.p + j) = pget m₂ (L.p + j) := by
  have hq := h₁.1
  have hV : L.V = L.p + L.n := rfl
  have b₁ := hf.inBand q m₁ hq h₁.2.1 h₁.2.2
  have b₂ := hf.inBand q m₂ hq h₂.2.1 h₂.2.2
  have hlen := hf.hlen
  have hpl : L.inp.length = L.p := rfl
  -- the joint point lies in the pair box
  have hmb : InBox q (L.pairBox band) (L.joint m₁ m₂) := by
    intro k
    rw [pget_joint]
    simp only [pairBox]
    by_cases hk : k < L.V
    · rw [if_pos hk, bget_append_lt _ _ k (by simp; omega)]
      have := b₁ k; simp only [bandBox] at this; exact this
    · rw [if_neg hk, bget_append_ge _ _ k (by simp; omega)]
      simp only [List.length_append, hlen, hpl]
      by_cases h2 : k < L.V + L.n
      · rw [if_pos h2]
        have := b₂ (L.p + (k - L.V))
        simp only [bandBox] at this
        rw [bget_append_ge _ _ _ (by omega)] at this
        rw [show k - (L.p + L.n) = L.p + (k - L.V) - L.inp.length by omega]
        exact this
      · rw [if_neg h2, bget_of_ge _ _ (by omega)]; simp
  obtain ⟨b, hdom, hbm⟩ := hf.pairs q _ hmb
  -- the rows, one per combination
  have rows : ∀ i, i < L.n → sumTo L.n (fun j => (pget m₂ (L.p + j) - pget m₁ (L.p + j)) *
      ((L.slope (L.row i) j).evalS q (L.joint m₁ m₂) *
        qp q (dmax (L := L) (L.row i) L.n - (L.slope (L.row i) j).deg))) = 0 :=
    fun i _ => row_sum (row_vlt hf.hw i) hq (row_zero h₁.2.2 i) (row_zero h₂.2.2 i) hx
  have hd := dom_zero (n := L.n) (h := fun j => pget m₂ (L.p + j) - pget m₁ (L.p + j))
    (a := fun i j => (L.slope (L.row i) j).evalS q (L.joint m₁ m₂) *
      qp q (dmax (L := L) (L.row i) L.n - (L.slope (L.row i) j).deg))
    (K := fun i => qp q (dmax (L := L) (L.row i) L.n))
    (iv := fun i j => (L.slope (L.row i) j).ieval b)
    (fun i _ => qp_pos hq _)
    (fun i _ j hj => by
      have s := ieval_sound hq hbm (L.slope (L.row i) j)
      have hle := le_dmax (L := L) (L.row i) L.n j hj
      have sp := qp_split q hle
      have hp := qp_nonneg hq (dmax (L := L) (L.row i) L.n - (L.slope (L.row i) j).deg)
      have a := Int.mul_le_mul_of_nonneg_right s.1 hp
      have c := Int.mul_le_mul_of_nonneg_right s.2 hp
      simp only []
      rw [sp]
      constructor
      · calc qp q (dmax (L := L) (L.row i) L.n - (L.slope (L.row i) j).deg) * qp q (L.slope (L.row i) j).deg *
              ((L.slope (L.row i) j).ieval b).lo
            = qp q (L.slope (L.row i) j).deg * ((L.slope (L.row i) j).ieval b).lo *
              qp q (dmax (L := L) (L.row i) L.n - (L.slope (L.row i) j).deg) := by
                simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
          _ ≤ _ := a
      · calc _ ≤ qp q (L.slope (L.row i) j).deg * ((L.slope (L.row i) j).ieval b).hi *
              qp q (dmax (L := L) (L.row i) L.n - (L.slope (L.row i) j).deg) := c
          _ = _ := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm])
    (fun i hi => rows i hi)
    (fun i hi => by
      simp only [domLeaf, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hdom
      exact hdom i hi)
  intro j hj
  have := hd j hj
  simp only [] at this
  omega

/-! ## The combinations lose nothing -/

/-- `D C = s I`, checked entry by entry over the `F.length` columns. -/
def leftInv (L : LoopN) (D : List (List Int)) (s : Int) : Bool :=
  decide (s ≠ 0) && L.C.all (fun r => decide (r.length = L.F.length)) &&
    (List.range L.F.length).all fun l => (List.range L.F.length).all fun k =>
      decide (sumTo L.C.length (fun i => (D.getD l []).getD i 0 * ((L.C.getD i []).getD k 0))
        = if l = k then s else 0)

/-- **Combinations with a left inverse lose nothing.** If `D C = s I` with
`s ≠ 0`, every combination vanishing forces every residual to vanish. -/
theorem combo_zero_inv {D : List (List Int)} {s : Int} (hD : L.leftInv D s = true)
    {q : Int} (hq : 0 < q) {m : List Int} (hG : ∀ i, i < L.C.length → (L.row i).evalS q m = 0) :
    ∀ f, f ∈ L.F → f.evalS q m = 0 := by
  simp only [leftInv, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hD
  obtain ⟨⟨hs, hrl⟩, hDC⟩ := hD
  let N := L.F.length
  let v : Nat → Int := fun k => wt q L.F k * (L.F.getD k (.const 0)).evalS q m
  -- each combination is `Σₖ Cᵢₖ vₖ`
  have hrow : ∀ i, i < L.C.length → sumTo N (fun k => (L.C.getD i []).getD k 0 * v k) = 0 := by
    intro i hi
    have hmem : L.C.getD i [] ∈ L.C := by
      rw [getD_lt _ hi]; exact List.getElem_mem hi
    have e := hG i hi
    have hr : L.row i = comb (L.C.getD i []) L.F := by
      simp only [row, G]
      rw [getD_lt _ (by simp; exact hi), getD_lt _ hi]
      simp
    rw [hr, comb_eval q m _ _ (hrl _ hmem)] at e
    exact e
  -- apply `D`
  intro f hf
  obtain ⟨l, hl, rfl⟩ : ∃ l, l < N ∧ L.F.getD l (.const 0) = f := by
    obtain ⟨l, hl, he⟩ := List.getElem_of_mem hf
    exact ⟨l, hl, by rw [getD_lt _ hl, he]⟩
  have hsum : sumTo L.C.length (fun i => (D.getD l []).getD i 0 *
      sumTo N (fun k => (L.C.getD i []).getD k 0 * v k)) = 0 :=
    sumTo_zero _ (fun i hi => by rw [hrow i hi, Int.mul_zero])
  have hsw : sumTo L.C.length (fun i => (D.getD l []).getD i 0 *
      sumTo N (fun k => (L.C.getD i []).getD k 0 * v k)) =
      sumTo N (fun k => sumTo L.C.length (fun i => (D.getD l []).getD i 0 * (L.C.getD i []).getD k 0) * v k) := by
    rw [sumTo_congr _ (fun i _ => (sumTo_mul_left _ _ N).symm)]
    rw [sumTo_comm]
    apply sumTo_congr; intro k _
    rw [Int.mul_comm _ (v k), ← sumTo_mul_left]
    apply sumTo_congr; intro i _
    simp only [Int.mul_assoc, Int.mul_comm]
  rw [hsw] at hsum
  rw [sumTo_congr _ (fun k hk => by rw [hDC l hl k hk])] at hsum
  rw [sumTo_split _ N hl] at hsum
  rw [sumTo_zero N (fun k _ => by
    by_cases h : k = l
    · simp [h]
    · have h' : ¬ l = k := fun e => h e.symm
      simp [h, h'])] at hsum
  simp only [Int.add_zero] at hsum
  have hv : v l = 0 := (Int.mul_eq_zero.mp hsum).resolve_left hs
  have hw := wt_pos hq L.F l hl
  exact (Int.mul_eq_zero.mp hv).resolve_left (Int.ne_of_gt hw)

/-! ## Existence: sign conditions on the faces of a box -/

/-- A box with the inputs fixed at an integer build `w` and the unknowns, which
come right after the inputs, in `ivs`. -/
def faceBox (w : List Int) (ivs : List Iv) : Box := w.map (fun t => (⟨t, t⟩ : Iv)) ++ ivs

/-- Face `yᵢ = loᵢ` of a box of unknowns. -/
def faceLo (ivs : List Iv) (i : Nat) : List Iv := bset ivs i ⟨(bget ivs i).lo, (bget ivs i).lo⟩
/-- Face `yᵢ = hiᵢ` of a box of unknowns. -/
def faceHi (ivs : List Iv) (i : Nat) : List Iv := bset ivs i ⟨(bget ivs i).hi, (bget ivs i).hi⟩

/-- **Poincaré–Miranda conditions** for the combinations on the box `ivs` of
unknowns at build `w`, at every rational point of each face: `Gᵢ` is negative
on the face `yᵢ = loᵢ` and positive on `yᵢ = hiᵢ`, for every unknown `i`. By
the Poincaré–Miranda theorem (a paper step) `G`, and so `F` by
`combo_zero_inv`, has a zero in the box. -/
structure Miranda (L : LoopN) (w : List Int) (ivs : List Iv) : Prop where
  layout : w.length = L.p ∧ ivs.length = L.n
  lo : ∀ i, i < L.n → ∀ q m, 0 < q → InBox q (faceBox w (faceLo ivs i)) m → (L.row i).evalS q m < 0
  hi : ∀ i, i < L.n → ∀ q m, 0 < q → InBox q (faceBox w (faceHi ivs i)) m → 0 < (L.row i).evalS q m

/-- The face checker: one pair of trees per unknown. -/
def checkFaces (L : LoopN) (w : List Int) (ivs : List Iv) (cs : List (Cert × Cert)) : Bool :=
  decide (w.length = L.p ∧ ivs.length = L.n) &&
    (List.range L.n).all fun i =>
      checkPosC (.neg (L.row i)) (faceBox w (faceLo ivs i)) (cs.getD i (.leaf, .leaf)).1 &&
        checkPosC (L.row i) (faceBox w (faceHi ivs i)) (cs.getD i (.leaf, .leaf)).2

theorem miranda_of_check {w : List Int} {ivs : List Iv} {cs : List (Cert × Cert)}
    (h : L.checkFaces w ivs cs = true) : L.Miranda w ivs := by
  simp only [checkFaces, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨hl, hc⟩ := h
  refine ⟨hl, ?_, ?_⟩
  · intro i hi q m hq hm
    have := checkPosC_sound hq _ _ (hc i hi).1 hm
    simp only [evalS] at this; omega
  · intro i hi q m hq hm
    exact checkPosC_sound hq _ _ (hc i hi).2 hm

end LoopN
end CoupledN
end TolStack
