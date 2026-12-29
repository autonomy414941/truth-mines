module
public import TruthMines.Results.MyersPerryRigidity.ReferencePullback
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TruthMines.Core.Geometry.Lorentzian.CoordinateCurvaturePullback

/-! Two-variable coefficient calculus for an ingoing curvature computation.
Rates are the two ordinary partial derivatives multiplied by Σ. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity

open Matrix
namespace Ref

open TruthMines.Core.Geometry.Lorentzian Filter Topology

def S (a b : ℝ) (y : Vec5) := sigma a b (y 1) (y 2)

theorem S_pos (a b : ℝ) {y : Vec5} (hy : y ∈ belt) : 0 < S a b y :=
  sigma_pos a b hy.1 hy.2.1 hy.2.2

/-- A stationary biaxial scalar with the two scaled rates needed in Ricci.
This concerns the reference only. -/
structure Entry (a b : ℝ) where
  f : Vec5 → ℝ
  dr : Vec5 → ℝ
  dz : Vec5 → ℝ
  smooth : ContDiffOn ℝ ∞ f belt
  rate : ∀ y ∈ belt, ∀ i : I, S a b y * pderiv5 i f y =
    e 1 i * dr y + e 2 i * dz y

namespace Entry

variable {a b : ℝ}

theorem diff (p : Entry a b) {y : Vec5} (hy : y ∈ belt) : DifferentiableAt ℝ p.f y :=
  (p.smooth.contDiffAt (open_belt.mem_nhds hy)).differentiableAt (by simp)

def K (t : ℝ) : Entry a b where
  f _ := t
  dr _ := 0
  dz _ := 0
  smooth := contDiffOn_const
  rate _ _ i := by simp [pderiv5, Coordinate.partialAlong_const]

instance : Zero (Entry a b) := ⟨K 0⟩
instance : One (Entry a b) := ⟨K 1⟩

instance : Add (Entry a b) where
  add p q := {
    f := fun y => p.f y + q.f y
    dr := fun y => p.dr y + q.dr y
    dz := fun y => p.dz y + q.dz y
    smooth := p.smooth.add q.smooth
    rate := by
      intro y hy i
      rw [pderiv5, Coordinate.partialAlong_add _ (p.diff hy) (q.diff hy), mul_add]
      change S a b y * pderiv5 i p.f y + S a b y * pderiv5 i q.f y = _
      rw [p.rate y hy, q.rate y hy]
      ring }

instance : Sub (Entry a b) where
  sub p q := {
    f := fun y => p.f y - q.f y
    dr := fun y => p.dr y - q.dr y
    dz := fun y => p.dz y - q.dz y
    smooth := p.smooth.sub q.smooth
    rate := by
      intro y hy i
      rw [pderiv5, Coordinate.partialAlong_sub _ (p.diff hy) (q.diff hy), mul_sub]
      change S a b y * pderiv5 i p.f y - S a b y * pderiv5 i q.f y = _
      rw [p.rate y hy, q.rate y hy]
      ring }

instance : Neg (Entry a b) := ⟨fun p => 0 - p⟩

instance : Mul (Entry a b) where
  mul p q := {
    f := fun y => p.f y * q.f y
    dr := fun y => p.dr y * q.f y + p.f y * q.dr y
    dz := fun y => p.dz y * q.f y + p.f y * q.dz y
    smooth := p.smooth.mul q.smooth
    rate := by
      intro y hy i
      rw [pderiv5, Coordinate.partialAlong_mul _ (p.diff hy) (q.diff hy)]
      have hp := p.rate y hy i
      have hq := q.rate y hy i
      unfold pderiv5 at hp hq
      linear_combination q.f y * hp + p.f y * hq }

def quotient (p q : Entry a b) (hq : ∀ y ∈ belt, q.f y ≠ 0) : Entry a b where
  f y := p.f y / q.f y
  dr y := (p.dr y * q.f y - p.f y * q.dr y) / q.f y ^ 2
  dz y := (p.dz y * q.f y - p.f y * q.dz y) / q.f y ^ 2
  smooth := p.smooth.div q.smooth hq
  rate := by
    intro y hy i
    have hp := p.rate y hy i
    have hr := q.rate y hy i
    let g := fun x => p.f x / q.f x
    have hg : DifferentiableAt ℝ g y := ((p.smooth.div q.smooth hq).contDiffAt
      (open_belt.mem_nhds hy)).differentiableAt (by simp)
    have he : (fun x => g x * q.f x) =ᶠ[𝓝 y] p.f := by
      filter_upwards [open_belt.mem_nhds hy] with x hx
      exact div_mul_cancel₀ _ (hq x hx)
    have eq := (Coordinate.partialAlong_congr_nhds basisVec5 he i).symm
    rw [Coordinate.partialAlong_mul _ hg (q.diff hy)] at eq
    unfold pderiv5 at hp hr ⊢
    rw [eq] at hp
    have hn := hq y hy
    dsimp only [g] at hp
    field_simp at hp ⊢
    linear_combination hp - p.f y * hr

def R : Entry a b where
  f y := y 1
  dr := S a b
  dz _ := 0
  smooth := (proj5CLM 1).contDiff.contDiffOn
  rate y _ i := by
    change S a b y * fderiv ℝ (proj5CLM 1) y (basisVec5 i) = _
    rw [(proj5CLM 1).hasFDerivAt.fderiv]
    simp [proj5CLM, basisVec5, e, Pi.single_apply, eq_comm, mul_comm]

def Z : Entry a b where
  f y := y 2
  dr _ := 0
  dz := S a b
  smooth := (proj5CLM 2).contDiff.contDiffOn
  rate y _ i := by
    change S a b y * fderiv ℝ (proj5CLM 2) y (basisVec5 i) = _
    rw [(proj5CLM 2).hasFDerivAt.fderiv]
    simp [proj5CLM, basisVec5, e, Pi.single_apply, eq_comm, mul_comm]

/-- Display the rates explicitly to keep powers of Σ out of the contractions. -/
def area (a b : ℝ) : Entry a b where
  f := S a b
  dr y := 2 * y 1 * S a b y
  dz y := (b^2-a^2)*S a b y
  smooth := by
    have hr := (R (a := a) (b := b)).smooth
    have hz := (Z (a := a) (b := b)).smooth
    exact ((hr.pow 2).add (contDiffOn_const.mul (contDiffOn_const.sub hz))).add
      (contDiffOn_const.mul hz)
  rate y hy i := by
    let U : Entry a b := R*R + K (a^2)*(1-Z) + K (b^2)*Z
    have he : S a b = U.f := by
      funext w
      change w 1 ^ 2 + a^2*(1-w 2) + b^2*w 2 =
        w 1 * w 1 + a^2*(1-w 2) + b^2*w 2
      rw [pow_two]
    rw [show pderiv5 i (S a b) y = pderiv5 i U.f y by rw [he], U.rate y hy]
    have hdr : U.dr y = 2*y 1*S a b y := by
      change S a b y * y 1 + y 1 * S a b y + (0*(1-y 2) + a^2*(0-0)) +
        (0*y 2 + b^2*0) = _
      ring
    have hdz : U.dz y = (b^2-a^2)*S a b y := by
      change 0 * y 1 + y 1 * 0 + (0*(1-y 2) + a^2*(0-S a b y)) +
        (0*y 2 + b^2*S a b y) = _
      ring
    rw [hdr, hdz]

@[simp] theorem add_f (p q : Entry a b) (y : Vec5) :
    (p+q).f y = p.f y + q.f y := rfl
@[simp] theorem add_dr (p q : Entry a b) (y : Vec5) :
    (p+q).dr y = p.dr y + q.dr y := rfl
@[simp] theorem add_dz (p q : Entry a b) (y : Vec5) :
    (p+q).dz y = p.dz y + q.dz y := rfl
@[simp] theorem sub_f (p q : Entry a b) (y : Vec5) :
    (p-q).f y = p.f y - q.f y := rfl
@[simp] theorem sub_dr (p q : Entry a b) (y : Vec5) :
    (p-q).dr y = p.dr y - q.dr y := rfl
@[simp] theorem sub_dz (p q : Entry a b) (y : Vec5) :
    (p-q).dz y = p.dz y - q.dz y := rfl
@[simp] theorem mul_f (p q : Entry a b) (y : Vec5) :
    (p*q).f y = p.f y * q.f y := rfl
@[simp] theorem mul_dr (p q : Entry a b) (y : Vec5) :
    (p*q).dr y = p.dr y * q.f y + p.f y * q.dr y := rfl
@[simp] theorem mul_dz (p q : Entry a b) (y : Vec5) :
    (p*q).dz y = p.dz y * q.f y + p.f y * q.dz y := rfl
@[simp] theorem neg_f (p : Entry a b) (y : Vec5) :
    (-p).f y = -p.f y := zero_sub _
@[simp] theorem K_f (t : ℝ) (y : Vec5) :
    (K t : Entry a b).f y = t := rfl
@[simp] theorem zero_f (y : Vec5) : (0 : Entry a b).f y = 0 := rfl
@[simp] theorem one_f (y : Vec5) : (1 : Entry a b).f y = 1 := rfl
@[simp] theorem neg_dr (p : Entry a b) (y : Vec5) :
    (-p).dr y = -p.dr y := zero_sub _
@[simp] theorem K_dr (t : ℝ) (y : Vec5) :
    (K t : Entry a b).dr y = 0 := rfl
@[simp] theorem zero_dr (y : Vec5) : (0 : Entry a b).dr y = 0 := rfl
@[simp] theorem one_dr (y : Vec5) : (1 : Entry a b).dr y = 0 := rfl
@[simp] theorem neg_dz (p : Entry a b) (y : Vec5) :
    (-p).dz y = -p.dz y := zero_sub _
@[simp] theorem K_dz (t : ℝ) (y : Vec5) :
    (K t : Entry a b).dz y = 0 := rfl
@[simp] theorem zero_dz (y : Vec5) : (0 : Entry a b).dz y = 0 := rfl
@[simp] theorem one_dz (y : Vec5) : (1 : Entry a b).dz y = 0 := rfl

/-- Lower the degree of polynomials in the angular coordinates by
working with h=m/Σ² as the mass variable on each tangent space. -/
def height (a b m : ℝ) (y : Vec5) := m / S a b y ^ 2

def H (a b m : ℝ) : Entry a b where
  f := height a b m
  dr y := -4*y 1*height a b m y
  dz y := -2*(b^2-a^2)*height a b m y
  smooth := contDiffOn_const.div ((area a b).smooth.pow 2)
    (fun _ hy => pow_ne_zero 2 (S_pos a b hy).ne')
  rate y hy i := by
    let p := area a b
    let g := quotient (K m) (p*p) (fun _ hy => mul_ne_zero (S_pos a b hy).ne' (S_pos a b hy).ne')
    have he : height a b m = g.f := by
      funext w
      unfold height
      rw [pow_two]
      rfl
    rw [show pderiv5 i (height a b m) y = pderiv5 i g.f y by rw [he], g.rate y hy]
    dsimp only [g, quotient, height]
    simp only [K_dr, K_dz, K_f, mul_f, mul_dr, mul_dz, p, area]
    have hs := S_pos a b hy
    field_simp
    ring

end Entry

open Entry

/-- Four times Rz(1−z)Σ is the common connection denominator.
It is positive on the whole ingoing chart. -/
def den (a b : ℝ) : Entry a b := K 4 * R * Z * (1-Z) * area a b

theorem den_f (a b : ℝ) (y : Vec5) :
    (den a b).f y = 4*y 1*y 2*(1-y 2)*S a b y := rfl

theorem den_pos (a b : ℝ) {y : Vec5} (hy : y ∈ belt) : 0 < (den a b).f y := by
  rw [den_f]
  exact mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) hy.1) hy.2.1)
    (sub_pos.mpr hy.2.2)) (S_pos a b hy)

def meridian (a b : ℝ) : Entry a b :=
  quotient (area a b) (K 4*Z*(1-Z)) (fun y hy => by
    change 4*y 2*(1-y 2) ≠ 0
    exact (mul_pos (mul_pos (by norm_num) hy.2.1) (sub_pos.mpr hy.2.2)).ne')

def gTable (a b m : ℝ) : Matrix I I (Entry a b) :=
  let A : Entry a b := (R*R+K (a^2))*Z
  let B : Entry a b := (R*R+K (b^2))*(1-Z)
  let α : Entry a b := K a*Z
  let β : Entry a b := K b*(1-Z)
  let w := H a b m * area a b
  !![w-1, 1, 0, -w*α, -w*β;
     1, 0, 0, -α, -β;
     0, 0, meridian a b, 0, 0;
     -w*α, -α, 0, A+w*(α*α), w*α*β;
     -w*β, -β, 0, w*α*β, B+w*(β*β)]

theorem gTable_f (a b m : ℝ) {y : Vec5} (hy : y ∈ belt) (i j : I) :
    (gTable a b m i j).f y = model a b m y i j := by
  have hs := S_pos a b hy
  have he : height a b m y * S a b y = m / S a b y := by
    unfold height
    field_simp
  have hf : sigma a b (y 1) (y 2) = S a b y := rfl
  fin_cases i <;> fin_cases j <;>
    simp [gTable, model, metric, block, R, Z, H, meridian, quotient, area, he, hf, pow_two]

theorem smooth_model (a b m : ℝ) (i j : I) :
    ContDiffOn ℝ ∞ (fun y => model a b m y i j) belt :=
  (gTable a b m i j).smooth.congr fun _ hy => (gTable_f a b m hy i j).symm

end Ref

end TruthMines.Results.MyersPerryRigidity
