/-
# TolStack.Loop

Stage 1F, part 2: vector-loop outputs and what it means to certify one.

A loop output is a ratio `num / den` of polynomial expressions in the
toleranced inputs (lengths in micrometres, and angles through their half-angle
tangent, scaled to integers). A bound `num / den ≥ b` with `b = bn / bd` is the
polynomial inequality `bd * num - bn * den ≥ 0` once `den > 0`, so certifying a
band is three `Interval.check` runs: the denominator is positive, the lower
bound holds, the upper bound holds.

`Within` is the headline statement: at every rational point of the tolerance
box the output lies in the band. `Within.int` restates it at integer points in
ordinary arithmetic, with nothing homogenized, so it can be read without the
`evalS` machinery.

Exactness is not automatic here, unlike the 1D stack: interval splitting is
sound but not complete. So each worked example also carries witnesses, integer
in-tolerance builds whose output lands within the stated resolution of each
end of the certified band. Together they say the band is exact to that
resolution.
-/
import TolStack.Interval

namespace TolStack
namespace Loop

open Interval

/-- A closure-solved loop output, `num / den`. -/
structure Ratio where
  num : Expr
  den : Expr
  deriving Repr, Inhabited

namespace Ratio

/-- `num / den ≥ bn / bd`, with denominators cleared. -/
def geExpr (r : Ratio) (bn bd : Int) : Expr :=
  .sub (.mul (.const bd) r.num) (.mul (.const bn) r.den)

/-- `num / den ≤ bn / bd`, with denominators cleared. -/
def leExpr (r : Ratio) (bn bd : Int) : Expr :=
  .sub (.mul (.const bn) r.den) (.mul (.const bd) r.num)

/-- **The certified claim.** At every rational point `n / q` of the box, the
denominator is positive and `lo_n / lo_d ≤ num / den ≤ hi_n / hi_d`. -/
def Within (r : Ratio) (bx : Box) (lo_n lo_d hi_n hi_d : Int) : Prop :=
  ∀ (q : Int) (n : List Int), 0 < q → InBox q bx n →
    0 < r.den.evalS q n ∧ 0 ≤ (r.geExpr lo_n lo_d).evalS q n ∧ 0 ≤ (r.leExpr hi_n hi_d).evalS q n

/-- A band certificate: one tree for each of the three checks. -/
structure Cert3 where
  den : Cert
  lo : Cert
  hi : Cert
  deriving Repr, Inhabited

/-- The checker, as one boolean. -/
def checkWithin (r : Ratio) (bx : Box) (lo_n lo_d hi_n hi_d : Int) (c : Cert3) : Bool :=
  checkPos r.den bx c.den && check (r.geExpr lo_n lo_d) bx c.lo && check (r.leExpr hi_n hi_d) bx c.hi

/-- **Soundness.** A certificate that checks proves the band. -/
theorem within_of_check {r : Ratio} {bx : Box} {lo_n lo_d hi_n hi_d : Int} {c : Cert3}
    (h : checkWithin r bx lo_n lo_d hi_n hi_d c = true) : r.Within bx lo_n lo_d hi_n hi_d := by
  simp only [checkWithin, Bool.and_eq_true] at h
  intro q n hq hn
  exact ⟨checkPos_sound hq bx c.den h.1.1 hn, check_sound hq bx c.lo h.1.2 hn,
    check_sound hq bx c.hi h.2 hn⟩

/-- The band at integer points, in ordinary arithmetic:
`lo_n * den ≤ lo_d * num` and `hi_d * num ≤ hi_n * den`, with `den > 0`. -/
theorem Within.int {r : Ratio} {bx : Box} {lo_n lo_d hi_n hi_d : Int}
    (h : r.Within bx lo_n lo_d hi_n hi_d) {n : List Int}
    (hn : ∀ i, (bget bx i).lo ≤ pget n i ∧ pget n i ≤ (bget bx i).hi) :
    0 < r.den.eval n ∧ lo_n * r.den.eval n ≤ lo_d * r.num.eval n ∧
      hi_d * r.num.eval n ≤ hi_n * r.den.eval n := by
  have := h 1 n (by decide) (inBox_one hn)
  simp only [Expr.evalS_one, geExpr, leExpr, Expr.sub, Expr.eval] at this
  omega

/-- A witness: an integer build inside the box. -/
def InBoxInt (bx : Box) (n : List Int) : Bool :=
  (List.range (max bx.length n.length)).all fun i =>
    decide ((bget bx i).lo ≤ pget n i ∧ pget n i ≤ (bget bx i).hi)

theorem bget_of_ge : ∀ (b : Box) (i : Nat), b.length ≤ i → bget b i = ⟨0, 0⟩
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd h (by simp)
  | _ :: b, i + 1, h => bget_of_ge b i (by simp at h; omega)

theorem pget_of_ge : ∀ (n : List Int) (i : Nat), n.length ≤ i → pget n i = 0
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd h (by simp)
  | _ :: n, i + 1, h => pget_of_ge n i (by simp at h; omega)

theorem inBoxInt_sound {bx : Box} {n : List Int} (h : InBoxInt bx n = true) :
    ∀ i, (bget bx i).lo ≤ pget n i ∧ pget n i ≤ (bget bx i).hi := by
  intro i
  by_cases hi : i < max bx.length n.length
  · simp only [InBoxInt, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
    exact h i hi
  · rw [bget_of_ge bx i (by omega), pget_of_ge n i (by omega)]
    exact ⟨Int.le_refl _, Int.le_refl _⟩

end Ratio
end Loop
end TolStack
