/-
# TolStack.Frame

Stage 1K, part 2: a part located by a datum reference frame, on fixed pins.

ASME Y14.5 locates a feature from a datum reference frame built on the part's
own datum features. Here the frame is `A|B|C` in the plane of `A`: primary
`A` the face the part sits on (it removes the out-of-plane freedoms, so the
problem is 2D in the plane of `A`), secondary `B` a round hole, tertiary `C`
a slot. With `B` and `C` referenced regardless of material boundary, the
frame's origin is the axis of hole `B` and its `x` axis is the centre line of
slot `C`, and every pattern hole is toleranced in that frame.

A fixture, or a mating part, cannot expand to fit each part: it carries a
fixed round pin for `B` and a fixed diamond pin for `C`. A hole larger than
its pin lets the part slide, a slot wider than its pin lets it turn, and so
the frame itself moves in the fixture with the datum features' sizes. This
module states that geometry exactly, in integers, and proves what it does to
where a pattern hole lands.

## Coordinates

Fixture frame: the round pin's centre is the origin, the diamond pin's centre
is `(L, 0)`. A pose of the part is its frame's origin `(x, y) / q` and its
rotation `θ`, written through `t / q = S tan(θ/2)` as in Stages 1F to 1J.
With

* `Dq = S²q² + t²`, `Cq = S²q² − t²`, `Snq = 2Sqt`,

`cos θ = Cq / Dq` and `sin θ = Snq / Dq`, and `Cq² + Snq² = Dq²`
(`rot_norm`), so the motion is rigid. A point `h / q` of the part's frame
lands at `R h / q + (x, y) / q` (`placeX`, `placeY`, numerators over
`q · Dq`), and a fixture point `p / q` reads `Rᵀ (p − (x, y)) / q` in the
part's frame (`bodyX`, `bodyY`).

## What fits means

* `BFits`: the round pin's circle lies inside hole `B`'s.
* `CFits`: the diamond pin's centre, read in the part's frame, lies within
  half the slot's clearance of the slot's centre line. Its offset is
  `Pq / (q Dq)` (`bodyY_pin`), and `Pq` is the evaluation of `eP`.

The three constraints of the region (`gB`, `gC₁`, `gC₂`) are these fits at the
largest hole and slot the drawing allows (`feasible_of_fits`): a smaller hole
or slot only removes poses.

## What is proved here, for any numbers

* `lands`: if the region certificate shows the pose part of a hole's landing
  offset is under `Z / 2` (`target`), then a hole whose centre is inside its
  own position zone of diameter `z` in the part's frame lands within
  `(Z + z) / 2` of its basic position in the fixture frame, for every pose.
* `stud_enters`: so a stud of diameter `d_s` fixed at basic in the fixture
  goes into every conforming hole at every pose when `Z + d_s` is at most the
  hole's virtual condition. The material condition bonus cancels, as in Stage
  1C.

The worked bracket is in `FrameExamples`.
-/
import TolStack.Region
import TolStack.Position

namespace TolStack
namespace Frame

open Interval Expr Position

/-! ## The expressions -/

/-- The pose's `x`, `y` and half-angle tangent, variables `0`, `1`, `2`. -/
def vx : Expr := .var 0
def vy : Expr := .var 1
def vt : Expr := .var 2

/-- `S² + t²`, the half-angle denominator. -/
def eD (S : Int) : Expr := .add (.const (S * S)) (.mul vt vt)
/-- `S² − t²`, the cosine numerator. -/
def eCs (S : Int) : Expr := .add (.const (S * S)) (.neg (.mul vt vt))
/-- `2 S t`, the sine numerator. -/
def eSn (S : Int) : Expr := .mul (.const (2 * S)) vt

/-- The diamond pin's offset from the slot centre line, in the part's frame,
times `D`: `−sin θ (L − x) − cos θ · y`, cleared. -/
def eP (S L : Int) : Expr :=
  .add (.mul (.neg (eSn S)) (.add (.const L) (.neg vx))) (.neg (.mul vy (eCs S)))

/-- Hole `B` on its pin: `k_B² − 4 (x² + y²) ≥ 0`. -/
def gB (kB : Int) : Expr :=
  .add (.const (kB * kB)) (.neg (.add (.mul (.const 4) (.mul vx vx)) (.mul (.const 4) (.mul vy vy))))

/-- Slot `C` on its pin, one side: `k_C D − 2 P ≥ 0`. -/
def gC₁ (S L kC : Int) : Expr := .add (.mul (.const kC) (eD S)) (.neg (.mul (.const 2) (eP S L)))

/-- Slot `C` on its pin, other side: `k_C D + 2 P ≥ 0`. -/
def gC₂ (S L kC : Int) : Expr := .add (.mul (.const kC) (eD S)) (.mul (.const 2) (eP S L))

/-- The `x` part of how far the pose moves basic point `(a, b)`, times `D`:
`(cos θ − 1) a − sin θ · b + x`, cleared. -/
def eWx (S a b : Int) : Expr :=
  .add (.add (.mul (.const (-2 * a)) (.mul vt vt)) (.mul (.const (-2 * S * b)) vt)) (.mul vx (eD S))

/-- The `y` part: `sin θ · a + (cos θ − 1) b + y`, cleared. -/
def eWy (S a b : Int) : Expr :=
  .add (.add (.mul (.const (2 * S * a)) vt) (.mul (.const (-2 * b)) (.mul vt vt))) (.mul vy (eD S))

/-- The claim for basic point `(a, b)`: `Z² D² − 4 (W_x² + W_y²) > 0`, which is
the pose moving that point by less than `Z / 2`. -/
def target (S a b Z : Int) : Expr :=
  .add (.mul (.const (Z * Z)) (.mul (eD S) (eD S)))
    (.neg (.add (.mul (.const 4) (.mul (eWx S a b) (eWx S a b)))
      (.mul (.const 4) (.mul (eWy S a b) (eWy S a b)))))

/-- A locating scheme: tangent scale `S`, pin spacing `L`, the largest
diametral clearance `k_B` of hole `B` on its pin and `k_C` of slot `C` on
its pin, and the branch `|t| ≤ T₁` (the part the right way round). -/
structure Scheme where
  S : Int
  L : Int
  kB : Int
  kC : Int
  T1 : Int
  deriving Repr, Inhabited

/-- The region of poses: the box `|x|, |y| ≤ k_B`, `|t| ≤ T₁`, cut by the
three fits. -/
def Scheme.region (s : Scheme) : Region.Region :=
  ⟨[⟨-s.kB, s.kB⟩, ⟨-s.kB, s.kB⟩, ⟨-s.T1, s.T1⟩], [gB s.kB, gC₁ s.S s.L s.kC, gC₂ s.S s.L s.kC]⟩

/-! ## Plain arithmetic -/

/-- `q² S² + t²`. -/
def Dq (S q t : Int) : Int := S * S * (q * q) + t * t
/-- `q² S² − t²`. -/
def Cq (S q t : Int) : Int := S * S * (q * q) - t * t
/-- `2 S q t`. -/
def Snq (S q t : Int) : Int := 2 * S * q * t

/-- The diamond pin's offset numerator. -/
def Pq (S L q x y t : Int) : Int := -(2 * S * t) * (L * q - x) * q - y * Cq S q t

/-- **The rotation is rigid**: `cos² θ + sin² θ = 1`, cleared. -/
theorem rot_norm (S q t : Int) : Cq S q t * Cq S q t + Snq S q t * Snq S q t = Dq S q t * Dq S q t := by
  unfold Cq Snq Dq; grind

theorem Dq_pos {S q t : Int} (hS : 0 < S) (hq : 0 < q) : 0 < Dq S q t := by
  unfold Dq
  have h1 : 0 < S * S := Int.mul_pos hS hS
  have h2 : 0 < q * q := Int.mul_pos hq hq
  have := Int.mul_pos h1 h2
  have := sq_nonneg t
  omega

/-- Fixture `x` of the part-frame point `h / q`, over `q · Dq`. -/
def placeX (S q x t hx hy : Int) : Int := Cq S q t * hx - Snq S q t * hy + x * Dq S q t
/-- Fixture `y` of the part-frame point `h / q`, over `q · Dq`. -/
def placeY (S q y t hx hy : Int) : Int := Snq S q t * hx + Cq S q t * hy + y * Dq S q t
/-- Part-frame `x` of the fixture point `p / q`, over `q · Dq`. -/
def bodyX (S q x y t px py : Int) : Int := Cq S q t * (px - x) + Snq S q t * (py - y)
/-- Part-frame `y` of the fixture point `p / q`, over `q · Dq`. -/
def bodyY (S q x y t px py : Int) : Int := -(Snq S q t * (px - x)) + Cq S q t * (py - y)

/-- Reading a placed point back in the part's frame recovers it, scaled by
`Dq²`: placement and reading are inverse rigid motions. -/
theorem body_place (S q x y t hx hy : Int) :
    bodyX S q (x * Dq S q t) (y * Dq S q t) t (placeX S q x t hx hy) (placeY S q y t hx hy)
      = Dq S q t * Dq S q t * hx ∧
    bodyY S q (x * Dq S q t) (y * Dq S q t) t (placeX S q x t hx hy) (placeY S q y t hx hy)
      = Dq S q t * Dq S q t * hy := by
  have r := rot_norm S q t
  unfold bodyX bodyY placeX placeY
  constructor
  · rw [← r]; grind
  · rw [← r]; grind

/-- The diamond pin at `(L, 0)`, read in the part's frame: its `y` is `Pq`. -/
theorem bodyY_pin (S L q x y t : Int) : bodyY S q x y t (L * q) 0 = Pq S L q x y t := by
  unfold bodyY Pq Snq; grind

/-! ## Evaluations -/

section Evals
variable (S L kB kC a b Z q x y t : Int)

theorem eval_eD : (eD S).evalS q [x, y, t] = Dq S q t := by
  simp [eD, vt, evalS, deg, qp, pget, Dq]; grind

theorem eval_eP : (eP S L).evalS q [x, y, t] = Pq S L q x y t := by
  simp [eP, eSn, eCs, vx, vy, vt, evalS, deg, qp, pget, Pq, Cq]
  grind

theorem eval_gB : (gB kB).evalS q [x, y, t] = kB * kB * (q * q) - 4 * (x * x + y * y) := by
  simp [gB, vx, vy, evalS, deg, qp, pget]
  grind

theorem eval_gC₁ : (gC₁ S L kC).evalS q [x, y, t] = kC * Dq S q t * q - 2 * Pq S L q x y t := by
  have h1 := eval_eD S q x y t
  have h2 := eval_eP S L q x y t
  have d1 : (eD S).deg = 2 := rfl
  have d2 : (eP S L).deg = 3 := rfl
  simp [gC₁, evalS, deg, d1, d2, qp, h1, h2]
  grind

theorem eval_gC₂ : (gC₂ S L kC).evalS q [x, y, t] = kC * Dq S q t * q + 2 * Pq S L q x y t := by
  have h1 := eval_eD S q x y t
  have h2 := eval_eP S L q x y t
  have d1 : (eD S).deg = 2 := rfl
  have d2 : (eP S L).deg = 3 := rfl
  simp [gC₂, evalS, deg, d1, d2, qp, h1, h2]
  grind

/-- `W_x`, homogenized. -/
def Wxq : Int := -2 * a * (t * t) * q - 2 * S * b * t * (q * q) + x * Dq S q t
/-- `W_y`, homogenized. -/
def Wyq : Int := 2 * S * a * t * (q * q) - 2 * b * (t * t) * q + y * Dq S q t

theorem eval_eWx : (eWx S a b).evalS q [x, y, t] = Wxq S a b q x t := by
  have h1 := eval_eD S q x y t
  have d1 : (eD S).deg = 2 := rfl
  simp [eWx, vx, vt, evalS, deg, d1, qp, pget, h1, Wxq]
  grind

theorem eval_eWy : (eWy S a b).evalS q [x, y, t] = Wyq S a b q y t := by
  have h1 := eval_eD S q x y t
  have d1 : (eD S).deg = 2 := rfl
  simp [eWy, vy, vt, evalS, deg, d1, qp, pget, h1, Wyq]
  grind

theorem eval_target : (target S a b Z).evalS q [x, y, t] =
    Z * Z * (Dq S q t * Dq S q t) * (q * q) - 4 * (Wxq S a b q x t * Wxq S a b q x t + Wyq S a b q y t * Wyq S a b q y t) := by
  have h1 := eval_eD S q x y t
  have h2 := eval_eWx S a b q x y t
  have h3 := eval_eWy S a b q x y t
  have d1 : (eD S).deg = 2 := rfl
  have d2 : (eWx S a b).deg = 3 := rfl
  have d3 : (eWy S a b).deg = 3 := rfl
  simp [target, evalS, deg, d1, d2, d3, qp, h1, h2, h3]
  grind

end Evals

/-! ## Fits -/

/-- Hole `B` (diameter `dB`, its centre the part's origin, at `(x, y) / q`)
on the round pin (diameter `pB`, at the fixture origin): the pin's circle
inside the hole's. -/
def BFits (dB pB q x y : Int) : Prop :=
  pB ≤ dB ∧ 4 * (x * x + y * y) ≤ (dB - pB) * (dB - pB) * (q * q)

/-- Slot `C` (width `wC`, its centre line the part's `x` axis) on the
diamond pin (land width `pC`, centre `(L, 0)`): the pin's centre, read in the
part's frame, within `(wC − pC) / 2` of the centre line. -/
def CFits (S L wC pC q x y t : Int) : Prop :=
  pC ≤ wC ∧ -((wC - pC) * (q * Dq S q t)) ≤ 2 * Pq S L q x y t ∧
    2 * Pq S L q x y t ≤ (wC - pC) * (q * Dq S q t)

theorem abs_le_of_sq_le' {a K : Int} (hK : 0 ≤ K) (h : 4 * (a * a) ≤ K * K) : -K ≤ a ∧ a ≤ K := by
  have := abs_le_of_sq_le hK (show (2 * a) * (2 * a) ≤ K * K by grind)
  omega

/-- **Every pose a conforming part can take is in the region.** A hole `B`
no larger than `pB + k_B` and a slot no wider than `pC + k_C`, on their pins,
with the part the right way round, give a point of the region. -/
theorem feasible_of_fits {s : Scheme} {dB pB wC pC q x y t : Int} (hS : 0 < s.S) (hq : 0 < q)
    (hB : BFits dB pB q x y) (hC : CFits s.S s.L wC pC q x y t)
    (hkB : dB - pB ≤ s.kB) (hkC : wC - pC ≤ s.kC) (ht : -(s.T1 * q) ≤ t ∧ t ≤ s.T1 * q) :
    s.region.Feasible q [x, y, t] := by
  obtain ⟨hB1, hB2⟩ := hB
  obtain ⟨hC1, hC2, hC3⟩ := hC
  have hD := Dq_pos (t := t) hS hq
  have hkB0 : 0 ≤ s.kB := by omega
  have hsq : (dB - pB) * (dB - pB) ≤ s.kB * s.kB := sq_le_sq (by omega) hkB
  have hq2 : 0 ≤ q * q := Int.le_of_lt (Int.mul_pos hq hq)
  have hB3 : 4 * (x * x + y * y) ≤ s.kB * s.kB * (q * q) :=
    Int.le_trans hB2 (Int.mul_le_mul_of_nonneg_right hsq hq2)
  have hK : 0 ≤ s.kB * q := Int.mul_nonneg hkB0 (Int.le_of_lt hq)
  have ex : 4 * (x * x) ≤ (s.kB * q) * (s.kB * q) := by
    have := sq_nonneg y; grind
  have ey : 4 * (y * y) ≤ (s.kB * q) * (s.kB * q) := by
    have := sq_nonneg x; grind
  have bx := abs_le_of_sq_le' hK ex
  have byy := abs_le_of_sq_le' hK ey
  have hqD : 0 ≤ q * Dq s.S q t := Int.le_of_lt (Int.mul_pos hq hD)
  have hcl : (wC - pC) * (q * Dq s.S q t) ≤ s.kC * (q * Dq s.S q t) :=
    Int.mul_le_mul_of_nonneg_right hkC hqD
  refine ⟨hq, ?_, ?_⟩
  · intro i
    match i with
    | 0 => simp only [Scheme.region, bget, pget]; constructor <;> grind
    | 1 => simp only [Scheme.region, bget, pget]; constructor <;> grind
    | 2 => simp only [Scheme.region, bget, pget]; constructor <;> grind
    | i + 3 => simp [Scheme.region, bget, pget]
  · intro g hg
    simp only [Scheme.region, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · rw [eval_gB]; omega
    · rw [eval_gC₁]
      have : s.kC * Dq s.S q t * q = s.kC * (q * Dq s.S q t) := by grind
      omega
    · rw [eval_gC₂]
      have : s.kC * Dq s.S q t * q = s.kC * (q * Dq s.S q t) := by grind
      omega

/-! ## Where a hole lands -/

/-- A pattern hole conforms: size `d` in `[lo, hi]`, centre at basic plus
`u / q` in the part's frame, inside its position zone of diameter
`tp + (d − lo)` (the tolerance at MMC plus the bonus). -/
def HoleOk (lo hi tp d q ux uy : Int) : Prop :=
  lo ≤ d ∧ d ≤ hi ∧ 4 * (ux * ux + uy * uy) ≤ (tp + (d - lo)) * (tp + (d - lo)) * (q * q)

/-- How far the hole at basic `(a, b)` plus `u / q` lands from `(a, b)` in the
fixture, `x` part, over `q · Dq`. -/
def offX (S a b q x t ux uy : Int) : Int :=
  placeX S q x t (a * q + ux) (b * q + uy) - a * q * Dq S q t
/-- The `y` part. -/
def offY (S a b q y t ux uy : Int) : Int :=
  placeY S q y t (a * q + ux) (b * q + uy) - b * q * Dq S q t

theorem offX_eq (S a b q x t ux uy : Int) :
    offX S a b q x t ux uy = Wxq S a b q x t + (Cq S q t * ux - Snq S q t * uy) := by
  unfold offX placeX Wxq Cq Snq Dq; grind

theorem offY_eq (S a b q y t ux uy : Int) :
    offY S a b q y t ux uy = Wyq S a b q y t + (Snq S q t * ux + Cq S q t * uy) := by
  unfold offY placeY Wyq Cq Snq Dq; grind

/-- **Where a hole lands.** If the pose part of the move is under `Z / 2`
(the target is positive), a hole inside its own zone lands within
`(Z + z) / 2` of basic in the fixture, `z` the zone that applies at its
size. -/
theorem lands {S a b Z lo hi tp d q x y t ux uy : Int} (hS : 0 < S) (hq : 0 < q)
    (hZ : 0 ≤ Z) (htp : 0 ≤ tp) (hT : 0 < (target S a b Z).evalS q [x, y, t])
    (hh : HoleOk lo hi tp d q ux uy) :
    4 * nsq (offX S a b q x t ux uy) (offY S a b q y t ux uy) ≤
      (Z + (tp + (d - lo))) * (Z + (tp + (d - lo))) * ((q * Dq S q t) * (q * Dq S q t)) := by
  obtain ⟨h1, _, h3⟩ := hh
  rw [eval_target] at hT
  have hD := Dq_pos (t := t) hS hq
  have hqD : 0 < q * Dq S q t := Int.mul_pos hq hD
  have hz : 0 ≤ tp + (d - lo) := by omega
  -- the pose's move, doubled
  have hu : nsq (2 * Wxq S a b q x t) (2 * Wyq S a b q y t) ≤ (Z * (q * Dq S q t)) * (Z * (q * Dq S q t)) := by
    unfold nsq
    have : Z * Z * (Dq S q t * Dq S q t) * (q * q) = (Z * (q * Dq S q t)) * (Z * (q * Dq S q t)) := by grind
    grind
  -- the hole's own offset, rotated, doubled
  have hv : nsq (-(2 * (Cq S q t * ux - Snq S q t * uy))) (-(2 * (Snq S q t * ux + Cq S q t * uy)))
      ≤ ((tp + (d - lo)) * (q * Dq S q t)) * ((tp + (d - lo)) * (q * Dq S q t)) := by
    have r := rot_norm S q t
    have e : nsq (-(2 * (Cq S q t * ux - Snq S q t * uy))) (-(2 * (Snq S q t * ux + Cq S q t * uy)))
        = Dq S q t * Dq S q t * (4 * (ux * ux + uy * uy)) := by
      unfold nsq; rw [← r]; grind
    rw [e]
    have hDD : 0 ≤ Dq S q t * Dq S q t := Int.le_of_lt (Int.mul_pos hD hD)
    have := Int.mul_le_mul_of_nonneg_left h3 hDD
    have e2 : Dq S q t * Dq S q t * ((tp + (d - lo)) * (tp + (d - lo)) * (q * q))
        = ((tp + (d - lo)) * (q * Dq S q t)) * ((tp + (d - lo)) * (q * Dq S q t)) := by grind
    omega
  have tri := nsq_sub_le (Int.mul_nonneg hZ (Int.le_of_lt hqD))
    (Int.mul_nonneg hz (Int.le_of_lt hqD)) hu hv
  rw [offX_eq, offY_eq]
  have e3 : nsq (2 * Wxq S a b q x t - -(2 * (Cq S q t * ux - Snq S q t * uy)))
      (2 * Wyq S a b q y t - -(2 * (Snq S q t * ux + Cq S q t * uy)))
      = 4 * nsq (Wxq S a b q x t + (Cq S q t * ux - Snq S q t * uy))
          (Wyq S a b q y t + (Snq S q t * ux + Cq S q t * uy)) := by
    unfold nsq; grind
  have e4 : (Z * (q * Dq S q t) + (tp + (d - lo)) * (q * Dq S q t)) *
      (Z * (q * Dq S q t) + (tp + (d - lo)) * (q * Dq S q t))
      = (Z + (tp + (d - lo))) * (Z + (tp + (d - lo))) * ((q * Dq S q t) * (q * Dq S q t)) := by grind
  omega

/-- A stud of diameter `ds`, fixed in the fixture at the hole's basic
position, goes into the hole: the stud's circle inside the hole's. -/
def StudEnters (S a b ds d q x y t ux uy : Int) : Prop :=
  ds ≤ d ∧ 4 * nsq (offX S a b q x t ux uy) (offY S a b q y t ux uy) ≤
    (d - ds) * (d - ds) * ((q * Dq S q t) * (q * Dq S q t))

/-- **The stud goes in at every pose.** If the frame's move `Z` plus the
stud fits inside the hole's virtual condition `lo − tp`, every conforming
hole takes the stud, whatever its size: the bonus cancels. -/
theorem stud_enters {S a b Z lo hi tp ds d q x y t ux uy : Int} (hS : 0 < S) (hq : 0 < q)
    (hZ : 0 ≤ Z) (htp : 0 ≤ tp) (hT : 0 < (target S a b Z).evalS q [x, y, t])
    (hh : HoleOk lo hi tp d q ux uy) (hvc : Z + ds ≤ lo - tp) :
    StudEnters S a b ds d q x y t ux uy := by
  have hl := lands hS hq hZ htp hT hh
  obtain ⟨h1, _, _⟩ := hh
  refine ⟨by omega, ?_⟩
  have hsum : Z + (tp + (d - lo)) ≤ d - ds := by omega
  have hz : 0 ≤ Z + (tp + (d - lo)) := by omega
  have hsq := sq_le_sq hz hsum
  have hD := Dq_pos (t := t) hS hq
  have hqD : 0 ≤ (q * Dq S q t) * (q * Dq S q t) :=
    Int.le_of_lt (Int.mul_pos (Int.mul_pos hq hD) (Int.mul_pos hq hD))
  exact Int.le_trans hl (Int.mul_le_mul_of_nonneg_right hsq hqD)

end Frame
end TolStack
