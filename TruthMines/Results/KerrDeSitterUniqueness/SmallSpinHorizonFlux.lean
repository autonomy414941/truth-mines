/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.HorizonSurfaceGravity
public import TruthMines.Results.KerrDeSitterUniqueness.UltracoldActualEquation
import Mathlib.Tactic

/-! Actual weighted Ernst rates and the normal Komar-mass density
at the two genuine horizons. No abstract flux masses are supplied
as assumptions. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Real MeasureTheory Filter
open scoped ContDiff Interval Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.SmallSpinComparison

variable (S : Space)

/-- The actual area function in the frozen circular chart. -/
def rho (p : OrbitPlane) : ℝ := S.U p * S.V p
theorem rho_smooth : ContDiff ℝ ∞ (rho S) := (U_smooth S).mul (V_smooth S)
theorem rho_pos {p : OrbitPlane} (hp : p ∈ Exterior) : 0 < rho S p :=
  mul_pos (U_pos S hp) (V_pos S hp)

def areaDensity (x y : ℝ) : ℝ := S.V (x,y) * exp (S.a (x,y))
theorem areaDensity_smooth (x : ℝ) : ContDiff ℝ ∞ (areaDensity S x) :=
  ((V_smooth S).mul S.a_smooth.exp).comp (contDiff_const.prodMk contDiff_id)

def areaSlice (x : ℝ) : ℝ := 2 * π * ∫ y in (0:ℝ)..π, areaDensity S x y
theorem areaSlice_pos (x : ℝ) : 0 < areaSlice S x := horizonArea_pos S x

def horizonFlux (x y : ℝ) : ℝ := surfaceGravityProfile S (x,0) * areaDensity S x y
def horizonMass (x : ℝ) : ℝ := ∫ y in (0:ℝ)..π, horizonFlux S x y
theorem horizonFlux_smooth (x : ℝ) : ContDiff ℝ ∞ (horizonFlux S x) :=
  contDiff_const.mul (areaDensity_smooth S x)
theorem horizonMass_eq (x : ℝ) :
    horizonMass S x = surfaceGravityProfile S (x,0) * areaSlice S x / (2*π) := by
  unfold horizonMass horizonFlux areaSlice
  rw [intervalIntegral.integral_const_mul]
  field_simp [Real.pi_ne_zero]
theorem horizonMass_pos (x : ℝ) : 0 < horizonMass S x := by
  rw [horizonMass_eq]
  exact div_pos (mul_pos (surfaceGravityProfile_pos S _) (areaSlice_pos S x)) (by positivity)

theorem horizon_normal_flux (x y : ℝ) (hx : x = 0 ∨ x = π) (hy : y ∈ Icc 0 π) :
    rho S (x,y) = 0 ∧ S.μ⁻¹ * orbD 0 (rho S) (x,y) = cos x * horizonFlux S x y := by
  have sx : sin x = 0 := by rcases hx with h|h <;> simp [h]
  have u0 : S.U (x,y) = 0 := by simp [TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.U,sx]
  constructor
  · simp [rho,u0]
  change S.μ⁻¹ * orbD 0 (fun p=>S.U p*S.V p) (x,y) = _
  rw [orbD_mul (U_smooth S) (V_smooth S),U_dx,u0,sx,zero_mul,add_zero,zero_mul,add_zero]
  unfold horizonFlux areaDensity
  rw [←horizon_surfaceGravity_constant S hx hy]
  unfold surfaceGravityProfile
  rw [Real.exp_neg]
  field_simp

/-- The weighted logarithmic-height rate, regular even at the collapsed axes. -/
def weightedU (i : OrbitSlot) (p : OrbitPlane) : ℝ := 2 * S.U p * orbD i S.V p
theorem weightedU_smooth (i : OrbitSlot) : ContDiff ℝ ∞ (weightedU S i) :=
  (contDiff_const.mul (U_smooth S)).mul (orbD_smooth (V_smooth S) i)

/-- The weighted, orthonormal hyperbolic twist rate. The explicit
stationary dragging formulas cancel every negative power of V. -/
def weightedJ (i : OrbitSlot) (p : OrbitPlane) : ℝ :=
  if i = 0 then S.μ * (S.V p)^2 * orbD 1 S.drag p
  else -S.μ⁻¹ * (S.V p)^2 * orbD 0 S.drag p

theorem weightedJ_zero : weightedJ S 0 = fun p=>S.μ*(S.V p)^2*orbD 1 S.drag p := by
  funext p; simp [weightedJ]
theorem weightedJ_one : weightedJ S 1 = fun p=> -S.μ⁻¹*(S.V p)^2*orbD 0 S.drag p := by
  funext p; simp [weightedJ]

theorem weightedJ_smooth (i : OrbitSlot) : ContDiff ℝ ∞ (weightedJ S i) := by
  fin_cases i
  · change ContDiff ℝ ∞ (weightedJ S 0)
    rw [weightedJ_zero]
    exact (contDiff_const.mul ((V_smooth S).pow 2)).mul (orbD_smooth S.drag_smooth 1)
  · change ContDiff ℝ ∞ (weightedJ S 1)
    rw [weightedJ_one]
    exact (contDiff_const.mul ((V_smooth S).pow 2)).mul (orbD_smooth S.drag_smooth 0)

def uRate (i : OrbitSlot) (p : OrbitPlane) : ℝ := 2*orbD i S.V p/S.V p
def jRate (T : GlobalTwist S) (i : OrbitSlot) (p : OrbitPlane) : ℝ :=
  orbD i T.Y p/(S.V p)^2

theorem weightedU_eq {p : OrbitPlane} (hp : p ∈ Exterior) (i : OrbitSlot) :
    weightedU S i p = rho S p * uRate S i p := by
  unfold weightedU rho uRate
  field_simp [(V_pos S hp).ne']

theorem weightedJ_eq (T : GlobalTwist S) {p : OrbitPlane} (hp : p ∈ Exterior) (i : OrbitSlot) :
    weightedJ S i p = rho S p * jRate S T i p := by
  fin_cases i
  · simp [weightedJ,jRate,rho,twist_dx_eq S T hp,weight]
    field_simp [(V_pos S hp).ne',(U_pos S hp).ne']
  · simp [weightedJ,jRate,rho,twist_dy_eq S T hp,weight]
    field_simp [(V_pos S hp).ne',(U_pos S hp).ne']

theorem weightedU_div (T : GlobalTwist S) {p : OrbitPlane} (hp : p ∈ Exterior) :
    S.μ⁻¹^2 * orbD 0 (weightedU S 0) p + orbD 1 (weightedU S 1) p =
      -rho S p * (S.μ⁻¹^2 * (jRate S T 0 p)^2 + (jRate S T 1 p)^2 +
        2*S.Λ*exp (2*S.a p)) := by
  have V := V_pos S hp
  have U := U_pos S hp
  have d (i : OrbitSlot) : orbD i (weightedU S i) p =
      2*orbD i S.U p * orbD i S.V p+2*S.U p*orbD i (orbD i S.V) p := by
    unfold weightedU
    rw [orbD_mul (contDiff_const.mul (U_smooth S)) (orbD_smooth (V_smooth S) i),
      orbD_mul contDiff_const (U_smooth S)]
    have c : orbD i (fun _ : OrbitPlane => (2:ℝ)) p = 0 := by simp [orbD]
    rw [c,zero_mul,zero_add]
  rw [d 0,d 1]
  have H := scalar_V S T hp
  change S.μ⁻¹^2*orbD 0 (orbD 0 S.V) p+orbD 1 (orbD 1 S.V) p+
    (S.μ⁻¹^2*(orbD 0 S.U p*orbD 0 S.V p)+orbD 1 S.U p*orbD 1 S.V p)/S.U p+
    (S.μ⁻¹^2*(orbD 0 T.Y p*orbD 0 T.Y p)+orbD 1 T.Y p*orbD 1 T.Y p)/(2*S.V p^3)+
    S.Λ*exp (2*S.a p)*S.V p=0 at H
  unfold rho jRate
  linear_combination (norm := (field_simp [V.ne',U.ne']; ring)) 2*S.U p*H

theorem weightedJ_div {p : OrbitPlane} (hp : p ∈ Exterior) :
    S.μ⁻¹^2 * orbD 0 (weightedJ S 0) p + orbD 1 (weightedJ S 1) p =
      S.μ⁻¹^2 * uRate S 0 p * weightedJ S 0 p + uRate S 1 p * weightedJ S 1 p := by
  have v := (V_pos S hp).ne'
  have c0 : orbD 0 (fun _ : OrbitPlane => S.μ) p = 0 := by simp [orbD]
  have c1 : orbD 1 (fun _ : OrbitPlane => -S.μ⁻¹) p = 0 := by simp [orbD]
  rw [weightedJ_zero,weightedJ_one]
  rw [orbD_mul (contDiff_const.mul ((V_smooth S).pow 2)) (orbD_smooth S.drag_smooth 1),
    orbD_mul (contDiff_const.mul ((V_smooth S).pow 2)) (orbD_smooth S.drag_smooth 0),
    orbD_mul contDiff_const ((V_smooth S).pow 2),
    orbD_mul contDiff_const ((V_smooth S).pow 2),c0,c1]
  simp only [zero_mul,zero_add]
  have sqd (i : OrbitSlot) : orbD i (fun z=> (S.V z)^2) p = 2*S.V p*orbD i S.V p := by
    have E : (fun z => (S.V z)^2) = fun z=>S.V z*S.V z := funext (fun z=>pow_two _)
    rw [E,orbD_mul (V_smooth S) (V_smooth S)]
    ring
  rw [sqd 0,sqd 1]
  have comm := orbDD_comm S.drag_smooth p 0 1
  change orbD 0 (orbD 1 S.drag) p = orbD 1 (orbD 0 S.drag) p at comm
  rw [comm]
  unfold uRate
  field_simp [S.μ_pos.ne',v]
  ring

end TruthMines.Results.KerrDeSitterUniqueness.SmallSpinComparison
