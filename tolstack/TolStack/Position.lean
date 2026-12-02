/-
# TolStack.Position

Stage 1C: position tolerances with material-condition bonus, for the pin-in-hole
fits that make up most bolted and doweled joints.

This is the first step past 1D. A position tolerance bounds where a feature's
axis may sit, which is a 2D question: the axis may wander in any direction
inside a circular zone. The theorems here are about that 2D geometry, carried
out in exact integer arithmetic with no square roots.

## Model

All lengths are `Int` micrometres, as in `TolStack.Basic`.

A manufactured feature of size is recorded as its actual size and its
**diametral axis offset** `(dx, dy)`: twice the radial displacement of its axis
from true position. That is the number a CMM reports as "position", and using it
keeps every zone diameter an integer without halving anything.

The axis is inside a zone of diameter `z` exactly when `dx² + dy² ≤ z²`, which
is the squared form of `‖(dx, dy)‖ ≤ z`.

A pin of size `p` at diametral offset `v` passes into a hole of size `h` at
diametral offset `u` exactly when the pin's circle lies inside the hole's
circle: `p ≤ h` and `‖u − v‖ ≤ h − p`.

The model is a single cross-section perpendicular to the axes. It covers every
cross-section of a real joint as long as each section of each part conforms on
its own; see "What is not modeled" at the end of the file.

## Results

* `assembles_of_ok`: if the pin's virtual condition fits inside the hole's, every
  conforming pin goes into every conforming hole. Holds for any mix of MMC and
  RFS modifiers.
* `exists_interference_of_not_ok`: if it does not, there are conforming parts
  that interfere. So the design check is exact, not conservative.
* `mmc_accepts_of_rfs_accepts` and `rfs_rejects_assembling_part`: the MMC
  bonus only ever accepts more parts, and RFS rejects parts that provably
  assemble. Together with `assembles_of_ok` this is the formal content of the
  shop-floor rule that the MMC bonus costs nothing at assembly.
* `floating_assembles_of_ok`: the floating-fastener case, with the fastener at
  true position as an explicit, integer witness.

The key algebraic step is a triangle inequality for squared integer norms,
`nsq_sub_le`, proved from the Lagrange identity without square roots.
-/
import TolStack.Basic

namespace TolStack
namespace Position

/-! ## Integer square-norm algebra -/

/-- Squared Euclidean length of an integer 2D vector. -/
def nsq (x y : Int) : Int := x * x + y * y

theorem sq_nonneg (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · have : 0 ≤ -a := by omega
    have h2 := Int.mul_nonneg this this
    rw [Int.neg_mul_neg] at h2
    exact h2

theorem nsq_nonneg (x y : Int) : 0 ≤ nsq x y := by
  have := sq_nonneg x
  have := sq_nonneg y
  unfold nsq; omega

/-- `0 ≤ a ≤ b` implies `a² ≤ b²`. -/
theorem sq_le_sq {a b : Int} (ha : 0 ≤ a) (h : a ≤ b) : a * a ≤ b * b :=
  Int.mul_le_mul h h ha (by omega)

/-- `0 ≤ a < b` implies `a² < b²`. -/
theorem sq_lt_sq {a b : Int} (ha : 0 ≤ a) (h : a < b) : a * a < b * b := by
  have h1 : a * a ≤ a * b := Int.mul_le_mul_of_nonneg_left (by omega) ha
  have h2 : a * b < b * b := Int.mul_lt_mul_of_pos_right h (by omega)
  omega

/-- If `a² ≤ b²` and `0 ≤ b` then `-b ≤ a ≤ b`. -/
theorem abs_le_of_sq_le {a b : Int} (hb : 0 ≤ b) (h : a * a ≤ b * b) :
    -b ≤ a ∧ a ≤ b := by
  constructor
  · apply Classical.byContradiction
    intro hc
    have hlt : b < -a := by omega
    have := sq_lt_sq hb hlt
    rw [Int.neg_mul_neg] at this
    omega
  · apply Classical.byContradiction
    intro hc
    have := sq_lt_sq hb (by omega : b < a)
    omega

/-- The Lagrange identity in two dimensions. -/
theorem lagrange (a b c d : Int) :
    nsq a b * nsq c d = (a * c + b * d) * (a * c + b * d) + (a * d - b * c) * (a * d - b * c) := by
  unfold nsq; grind

/-- Cauchy–Schwarz, squared: `(u · v)² ≤ ‖u‖² ‖v‖²`. -/
theorem dot_sq_le (a b c d : Int) :
    (a * c + b * d) * (a * c + b * d) ≤ nsq a b * nsq c d := by
  rw [lagrange]
  have := sq_nonneg (a * d - b * c)
  omega

/-- **Triangle inequality for squared norms.** If `‖u‖ ≤ R` and `‖v‖ ≤ S` then
`‖u − v‖ ≤ R + S`, stated and proved without square roots. -/
theorem nsq_sub_le {ux uy vx vy R S : Int} (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hu : nsq ux uy ≤ R * R) (hv : nsq vx vy ≤ S * S) :
    nsq (ux - vx) (uy - vy) ≤ (R + S) * (R + S) := by
  -- (u·v)² ≤ ‖u‖²‖v‖² ≤ (RS)², so u·v ≥ −RS.
  have hcs := dot_sq_le ux uy vx vy
  have hprod : nsq ux uy * nsq vx vy ≤ (R * R) * (S * S) :=
    Int.mul_le_mul hu hv (nsq_nonneg _ _) (sq_nonneg R)
  have hrs : (R * R) * (S * S) = (R * S) * (R * S) := by grind
  have hdot := abs_le_of_sq_le (Int.mul_nonneg hR hS)
    (show (ux * vx + uy * vy) * (ux * vx + uy * vy) ≤ (R * S) * (R * S) by omega)
  have hexp : nsq (ux - vx) (uy - vy)
      = nsq ux uy + nsq vx vy - 2 * (ux * vx + uy * vy) := by
    unfold nsq; grind
  have hsum : (R + S) * (R + S) = R * R + S * S + 2 * (R * S) := by grind
  omega

/-! ## Features of size with a position tolerance -/

/-- Internal (hole, slot) or external (pin, shaft, fastener) feature of size. -/
inductive Kind where
  | hole
  | pin
  deriving Repr, DecidableEq, Inhabited

/-- Material-condition modifier on the position tolerance. -/
inductive Modifier where
  /-- Maximum material condition: the zone grows as the feature departs from
  its MMC size. -/
  | mmc
  /-- Regardless of feature size: the zone is fixed. -/
  | rfs
  deriving Repr, DecidableEq, Inhabited

/-- A feature of size with a size band and a position tolerance. -/
structure Feature where
  label : String := ""
  kind  : Kind
  /-- Least permitted size (µm). -/
  lo    : Int
  /-- Greatest permitted size (µm). -/
  hi    : Int
  /-- Position tolerance zone diameter (µm), at MMC if `mod = .mmc`. -/
  tol   : Int
  mod   : Modifier := .mmc
  deriving Repr, DecidableEq, Inhabited

/-- One manufactured instance of a feature, as a CMM would report it. -/
structure Part where
  /-- Actual mating size (µm). -/
  size : Int
  /-- Diametral axis offset from true position, x component (µm). -/
  dx   : Int := 0
  /-- Diametral axis offset from true position, y component (µm). -/
  dy   : Int := 0
  deriving Repr, DecidableEq, Inhabited

namespace Feature

/-- Size band not inverted, tolerance not negative. -/
def Wf (f : Feature) : Prop := f.lo ≤ f.hi ∧ 0 ≤ f.tol

instance (f : Feature) : Decidable f.Wf :=
  inferInstanceAs (Decidable (f.lo ≤ f.hi ∧ 0 ≤ f.tol))

/-- Size at maximum material: smallest hole, largest pin. -/
def mmcSize (f : Feature) : Int :=
  match f.kind with
  | .hole => f.lo
  | .pin  => f.hi

/-- Bonus tolerance at actual size `s`: the departure from MMC under an MMC
modifier, nothing under RFS. -/
def bonus (f : Feature) (s : Int) : Int :=
  match f.mod with
  | .rfs => 0
  | .mmc =>
    match f.kind with
    | .hole => s - f.lo
    | .pin  => f.hi - s

/-- Diameter of the position zone that applies at actual size `s`. -/
def zone (f : Feature) (s : Int) : Int := f.tol + f.bonus s

/-- Virtual condition: the worst-case mating envelope, MMC size combined with
the full stated position tolerance. Independent of the modifier. -/
def vc (f : Feature) : Int :=
  match f.kind with
  | .hole => f.lo - f.tol
  | .pin  => f.hi + f.tol

/-- The part conforms: size inside the band and axis inside the zone that
applies at that size. -/
def Accepts (f : Feature) (p : Part) : Prop :=
  f.lo ≤ p.size ∧ p.size ≤ f.hi ∧ nsq p.dx p.dy ≤ f.zone p.size * f.zone p.size

instance (f : Feature) (p : Part) : Decidable (f.Accepts p) :=
  inferInstanceAs (Decidable (f.lo ≤ p.size ∧ p.size ≤ f.hi ∧ _))

/-- Inspection decision for one part. Sound and complete by construction:
`accepts_iff`. -/
def accepts (f : Feature) (p : Part) : Bool := decide (f.Accepts p)

theorem accepts_iff (f : Feature) (p : Part) : f.accepts p = true ↔ f.Accepts p := by
  simp [accepts]

theorem bonus_nonneg {f : Feature} {s : Int} (h1 : f.lo ≤ s) (h2 : s ≤ f.hi) :
    0 ≤ f.bonus s := by
  unfold bonus
  cases f.mod <;> cases f.kind <;> simp <;> omega

theorem zone_nonneg {f : Feature} (hwf : f.Wf) {s : Int} (h1 : f.lo ≤ s) (h2 : s ≤ f.hi) :
    0 ≤ f.zone s := by
  have := bonus_nonneg h1 h2
  unfold zone; unfold Wf at hwf; omega

/-- A hole's zone never exceeds stated tolerance plus departure from MMC. -/
theorem hole_zone_le {f : Feature} (hk : f.kind = .hole) {s : Int} (h1 : f.lo ≤ s) :
    f.zone s ≤ f.tol + (s - f.lo) := by
  unfold zone bonus
  cases f.mod <;> simp [hk] <;> omega

/-- A pin's zone never exceeds stated tolerance plus departure from MMC. -/
theorem pin_zone_le {f : Feature} (hk : f.kind = .pin) {s : Int} (h2 : s ≤ f.hi) :
    f.zone s ≤ f.tol + (f.hi - s) := by
  unfold zone bonus
  cases f.mod <;> simp [hk] <;> omega

/-- At MMC size the bonus is zero, whatever the modifier. -/
theorem zone_mmcSize (f : Feature) : f.zone f.mmcSize = f.tol := by
  unfold zone bonus mmcSize
  cases f.mod <;> cases f.kind <;> simp

/-- The same feature with its modifier changed. -/
def withMod (f : Feature) (m : Modifier) : Feature := { f with mod := m }

/-- The MMC zone is never smaller than the RFS zone, for parts in the size
band. -/
theorem rfs_zone_le_mmc_zone (f : Feature) {s : Int} (h1 : f.lo ≤ s) (h2 : s ≤ f.hi) :
    (f.withMod .rfs).zone s ≤ (f.withMod .mmc).zone s := by
  unfold zone bonus withMod
  cases f.kind <;> simp <;> omega

/-- **The MMC bonus only ever accepts more.** Any part an RFS callout accepts,
the same callout at MMC also accepts. -/
theorem mmc_accepts_of_rfs_accepts {f : Feature} (hwf : f.Wf) {p : Part}
    (h : (f.withMod .rfs).Accepts p) : (f.withMod .mmc).Accepts p := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, ?_⟩
  have hle := rfs_zone_le_mmc_zone f h1 h2
  have hnn : 0 ≤ (f.withMod .rfs).zone p.size := by
    unfold zone bonus withMod; unfold Wf at hwf; simp; omega
  have := sq_le_sq hnn hle
  omega

end Feature

/-! ## Fixed-fastener fits

A pin (dowel, press-fit stud, or a bolt in a tapped hole) located on one part
mates with a clearance hole located on another. Both features are positioned to
the same datum reference frame at the same true position. -/

/-- The pin passes into the hole at this cross-section: the pin's circle lies
inside the hole's circle. With diametral offsets, the axis separation is
`‖u − v‖ / 2` and the radial clearance is `(h − p) / 2`, so the factor of two
cancels. -/
def Assembles (hole pin : Part) : Prop :=
  pin.size ≤ hole.size ∧
    nsq (hole.dx - pin.dx) (hole.dy - pin.dy) ≤ (hole.size - pin.size) * (hole.size - pin.size)

instance (hole pin : Part) : Decidable (Assembles hole pin) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- A hole feature and a pin feature that must mate. -/
structure Fit where
  name : String := ""
  hole : Feature
  pin  : Feature
  deriving Repr, Inhabited

namespace Fit

/-- Both features well formed, and each is the kind it claims to be. -/
def Wf (fit : Fit) : Prop :=
  fit.hole.Wf ∧ fit.pin.Wf ∧ fit.hole.kind = .hole ∧ fit.pin.kind = .pin

instance (fit : Fit) : Decidable fit.Wf :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- Design check: the pin's virtual condition fits inside the hole's. This is
the fixed-fastener formula `H = F + T₁ + T₂` in inequality form. -/
def ok (fit : Fit) : Bool := decide (fit.pin.vc ≤ fit.hole.vc)

/-- Margin in µm between the two virtual conditions. Negative means the design
fails, and by how much. -/
def margin (fit : Fit) : Int := fit.hole.vc - fit.pin.vc

theorem ok_iff_margin (fit : Fit) : fit.ok = true ↔ 0 ≤ fit.margin := by
  unfold ok margin; simp only [decide_eq_true_eq]; omega

/-- **No false pass.** If the design check accepts, every conforming pin goes
into every conforming hole. Holds under any combination of MMC and RFS. -/
theorem assembles_of_ok {fit : Fit} (hwf : fit.Wf) (hok : fit.ok = true)
    {h p : Part} (hh : fit.hole.Accepts h) (hp : fit.pin.Accepts p) :
    Assembles h p := by
  obtain ⟨hwH, hwP, hkH, hkP⟩ := hwf
  unfold ok at hok
  simp only [decide_eq_true_eq] at hok
  unfold Feature.vc at hok
  rw [hkH, hkP] at hok
  simp only at hok
  obtain ⟨hh1, hh2, hh3⟩ := hh
  obtain ⟨hp1, hp2, hp3⟩ := hp
  have zH := Feature.zone_nonneg hwH hh1 hh2
  have zP := Feature.zone_nonneg hwP hp1 hp2
  have bH := Feature.hole_zone_le hkH hh1
  have bP := Feature.pin_zone_le hkP hp2
  have tH := hwH.2
  have tP := hwP.2
  refine ⟨by omega, ?_⟩
  have tri := nsq_sub_le zH zP hh3 hp3
  have hsum : fit.hole.zone h.size + fit.pin.zone p.size ≤ h.size - p.size := by omega
  have := sq_le_sq (by omega) hsum
  omega

/-- **No false fail.** If the design check rejects, there are conforming parts
that interfere: both at MMC, axes displaced the full stated tolerance in
opposite directions. -/
theorem exists_interference_of_not_ok {fit : Fit} (hwf : fit.Wf) (hok : fit.ok = false) :
    ∃ h p, fit.hole.Accepts h ∧ fit.pin.Accepts p ∧ ¬ Assembles h p := by
  obtain ⟨hwH, hwP, hkH, hkP⟩ := hwf
  unfold ok at hok
  simp only [decide_eq_false_iff_not, Int.not_le] at hok
  unfold Feature.vc at hok
  rw [hkH, hkP] at hok
  simp only at hok
  have zH := Feature.zone_mmcSize fit.hole
  have zP := Feature.zone_mmcSize fit.pin
  unfold Feature.mmcSize at zH zP
  rw [hkH] at zH
  rw [hkP] at zP
  simp only at zH zP
  refine ⟨⟨fit.hole.lo, -fit.hole.tol, 0⟩, ⟨fit.pin.hi, fit.pin.tol, 0⟩, ?_, ?_, ?_⟩
  · refine ⟨Int.le_refl _, hwH.1, ?_⟩
    simp only [zH, nsq, Int.neg_mul_neg]; omega
  · refine ⟨hwP.1, Int.le_refl _, ?_⟩
    simp only [zP, nsq]; omega
  · intro ⟨hs, hd⟩
    simp only [nsq] at hd
    have hT : 0 ≤ fit.hole.tol + fit.pin.tol := by have := hwH.2; have := hwP.2; omega
    have hlt := sq_lt_sq (show 0 ≤ fit.hole.lo - fit.pin.hi by simpa using hs)
      (show fit.hole.lo - fit.pin.hi < fit.hole.tol + fit.pin.tol by omega)
    have e : (-fit.hole.tol - fit.pin.tol) * (-fit.hole.tol - fit.pin.tol)
        = (fit.hole.tol + fit.pin.tol) * (fit.hole.tol + fit.pin.tol) := by grind
    omega

/-- The design check decides the universal assembly property exactly. -/
theorem ok_iff {fit : Fit} (hwf : fit.Wf) :
    fit.ok = true ↔ ∀ h p, fit.hole.Accepts h → fit.pin.Accepts p → Assembles h p := by
  constructor
  · intro hok h p hh hp; exact assembles_of_ok hwf hok hh hp
  · intro hall
    cases hok : fit.ok
    · obtain ⟨h, p, hh, hp, hn⟩ := exists_interference_of_not_ok hwf hok
      exact absurd (hall h p hh hp) hn
    · rfl

/-- The modifier never changes the design verdict: virtual condition is the
MMC size combined with the stated tolerance either way. -/
theorem ok_withMod (fit : Fit) (mh mp : Modifier) :
    ({ fit with hole := fit.hole.withMod mh, pin := fit.pin.withMod mp } : Fit).ok = fit.ok := by
  rfl

/-- Tightening either position tolerance can never break a passing design. -/
theorem ok_of_tighter {fit : Fit} (hok : fit.ok = true) (hk : fit.hole.kind = .hole)
    (pk : fit.pin.kind = .pin) {th tp : Int} (hth : th ≤ fit.hole.tol) (htp : tp ≤ fit.pin.tol) :
    ({ fit with hole := { fit.hole with tol := th }, pin := { fit.pin with tol := tp } } : Fit).ok
      = true := by
  unfold ok Feature.vc at *
  simp only [decide_eq_true_eq] at *
  rw [hk, pk] at hok
  simp only [hk, pk] at *
  omega

end Fit

/-! ## Hole patterns

A bolt or dowel pattern is a list of fits sharing one datum reference frame.
Because each offset is measured from that feature's own true position, the
pattern assembles exactly when every pair does. -/

abbrev Pattern := List Fit

namespace Pattern

def Wf (pat : Pattern) : Prop := ∀ fit ∈ pat, fit.Wf

def ok (pat : Pattern) : Bool := pat.all Fit.ok

theorem assembles_of_ok {pat : Pattern} (hwf : pat.Wf) (hok : pat.ok = true)
    {fit : Fit} (hmem : fit ∈ pat) {h p : Part} (hh : fit.hole.Accepts h)
    (hp : fit.pin.Accepts p) : Assembles h p := by
  unfold ok at hok
  rw [List.all_eq_true] at hok
  exact Fit.assembles_of_ok (hwf fit hmem) (hok fit hmem) hh hp

theorem exists_interference_of_not_ok {pat : Pattern} (hwf : pat.Wf) (hok : pat.ok = false) :
    ∃ fit ∈ pat, ∃ h p, fit.hole.Accepts h ∧ fit.pin.Accepts p ∧ ¬ Assembles h p := by
  unfold ok at hok
  rw [List.all_eq_false] at hok
  obtain ⟨fit, hmem, hf⟩ := hok
  have hf' : fit.ok = false := by simpa using hf
  exact ⟨fit, hmem, Fit.exists_interference_of_not_ok (hwf fit hmem) hf'⟩

end Pattern

/-! ## Floating fasteners

A loose fastener passes through clearance holes in two (or more) parts. The
fastener is not located, so the question is whether some placement of it
passes through every hole. The classic per-part rule is that each hole's
virtual condition must clear the fastener's MMC size. The witness is concrete:
put the fastener at true position. -/

/-- A fastener of size `f`, unlocated: the placement is chosen at assembly. -/
def fastenerAt (f : Int) : Part := { size := f, dx := 0, dy := 0 }

/-- **Floating-fastener soundness, per hole.** If the hole's virtual condition
clears the fastener's largest size, then any conforming hole admits any
fastener in the size band, placed at true position. -/
theorem floating_assembles_of_ok {hole : Feature} (hwf : hole.Wf) (hk : hole.kind = .hole)
    {fMax : Int} (hok : fMax ≤ hole.vc) {h : Part} (hh : hole.Accepts h)
    {f : Int} (hf : f ≤ fMax) : Assembles h (fastenerAt f) := by
  -- Treat the fastener as a pin with zero position tolerance whose size band
  -- runs from its actual size up to its largest size, sitting at true position.
  let pin : Feature := { kind := .pin, lo := f, hi := fMax, tol := 0 }
  have hfit : Fit.Wf { hole := hole, pin := pin } := ⟨hwf, ⟨hf, Int.le_refl 0⟩, hk, rfl⟩
  have hok' : Fit.ok { hole := hole, pin := pin } = true := by
    unfold Fit.ok Feature.vc at *
    simp only [decide_eq_true_eq] at *
    simp only [hk] at hok ⊢
    simp only [pin]
    omega
  have hp : pin.Accepts (fastenerAt f) := by
    refine ⟨Int.le_refl _, hf, ?_⟩
    have := sq_nonneg (pin.zone f)
    simp only [fastenerAt, nsq]
    omega
  exact Fit.assembles_of_ok hfit hok' hh hp

/-- A floating fastener through several parts: one placement, true position,
works for every hole at once. -/
theorem floating_all_assemble {holes : List Feature}
    (hwf : ∀ hole ∈ holes, hole.Wf ∧ hole.kind = .hole) {fMax : Int}
    (hok : ∀ hole ∈ holes, fMax ≤ hole.vc) {f : Int} (hf : f ≤ fMax) :
    ∀ hole ∈ holes, ∀ h, hole.Accepts h → Assembles h (fastenerAt f) := by
  intro hole hmem h hh
  exact floating_assembles_of_ok (hwf hole hmem).1 (hwf hole hmem).2 (hok hole hmem) hh hf

/-! ## Coordinate tolerancing versus a position zone

A ±tolerance on each coordinate gives a square zone. With diametral offsets, a
coordinate tolerance of ±a on each axis allows `|dx|, |dy| ≤ 2a`. The square's
corners lie outside the circle of the same width, and inside the circle of
`√2` times that width, which is the familiar result that a round zone through
the square's corners gives 57% more usable area. Stated in squares, so `√2`
never appears. -/

theorem sq_le_of_abs_le {a w : Int} (h1 : -w ≤ a) (h2 : a ≤ w) : a * a ≤ w * w := by
  rcases Int.le_total 0 a with ha | ha
  · exact sq_le_sq ha h2
  · have := sq_le_sq (show 0 ≤ -a by omega) (show -a ≤ w by omega)
    rw [Int.neg_mul_neg] at this
    exact this

/-- Every point of the square coordinate zone of width `w` lies within the round
zone of diameter `√2·w`. -/
theorem coordinate_box_in_zone {dx dy w : Int} (hx1 : -w ≤ dx) (hx2 : dx ≤ w)
    (hy1 : -w ≤ dy) (hy2 : dy ≤ w) : nsq dx dy ≤ 2 * (w * w) := by
  have := sq_le_of_abs_le hx1 hx2
  have := sq_le_of_abs_le hy1 hy2
  unfold nsq; omega

/-- The square's corner is outside the round zone of the same width, so a
coordinate callout cannot be read as a position callout of equal size. -/
theorem coordinate_corner_outside_zone {w : Int} (hw : 0 < w) : w * w < nsq w w := by
  have : 0 < w * w := Int.mul_pos hw hw
  unfold nsq; omega

end Position
end TolStack
