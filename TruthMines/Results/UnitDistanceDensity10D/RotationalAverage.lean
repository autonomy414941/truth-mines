module

public import TruthMines.Core.Geometry.SphericalRotationalAverage
public import TruthMines.Results.UnitDistanceDensity10D.Statement
public import TruthMines.Results.UnitDistanceDensity10D.SphericalProfiles

/-!
# Rotational averaging in dimension 10

Specialize the punctured ball and planar frame from the shared spherical kernel.
The Wallis recurrence identifies the explicit cap polynomial with the normalized integral.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.UnitDistanceDensity10D

noncomputable section

open MeasureTheory Set Topology TruthMines.Core
open TruthMines.Core.Geometry.SphericalRotationalAverage
  (sphericalCapTheta sphericalCapFrac integral_sin_pow_add_two wallisIntegral)

abbrev Space9 : Type := EuclideanSpace ℝ (Fin 9)

def basisFirst : Space10 := EuclideanSpace.single 0 (1 : ℝ)

def basisSecond : Space10 := EuclideanSpace.single 1 (1 : ℝ)

@[simp] theorem e0_zero : basisFirst 0 = 1 := by simp [basisFirst]

@[simp] theorem e0_one : basisFirst 1 = 0 := by simp [basisFirst]

@[simp] theorem e1_one : basisSecond 1 = 1 := by simp [basisSecond]

theorem norm_basisFirst : ‖basisFirst‖ = 1 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.norm_basisFirst 9

theorem norm_basisSecond : ‖basisSecond‖ = 1 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.norm_basisSecond 8

theorem inner_basisFirst (y : Space10) : inner ℝ basisFirst y = y 0 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.inner_basisFirst 9 y

theorem inner_basisSecond (y : Space10) : inner ℝ basisSecond y = y 1 := by
  simp [basisSecond, EuclideanSpace.inner_single_left]

def negIsometry10 : Space10 ≃ₗᵢ[ℝ] Space10 :=
  LinearIsometryEquiv.neg ℝ

@[simp] theorem negIsometry10_apply (y : Space10) : negIsometry10 y = -y := rfl

def splitCoord10 (y : Space10) : ℝ × Space9 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.splitCoord 9 y

theorem norm_sq_splitCoord10 (y : Space10) :
    ‖y‖ ^ 2 = (y 0) ^ 2 + ‖(splitCoord10 y).2‖ ^ 2 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.norm_sq_splitCoord 9 y

theorem continuous_splitCoord10 : Continuous splitCoord10 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.continuous_splitCoord 9

theorem volume_preserving_splitCoord10 :
    MeasurePreserving splitCoord10 (volume : Measure Space10)
      ((volume : Measure ℝ).prod (volume : Measure Space9)) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.volume_preserving_splitCoord 9

def householderLinearMap (w : Space10) : Space10 →ₗ[ℝ] Space10 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.householderLinearMap w

theorem householderLinearMap_apply (w v : Space10) :
    householderLinearMap w v = v - ((2 * inner ℝ w v) / ‖w‖ ^ 2) • w :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.householderLinearMap_apply w v

theorem householder_norm (w : Space10) (hw : w ≠ 0) (v : Space10) :
    ‖householderLinearMap w v‖ = ‖v‖ :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.householder_norm w hw v

theorem householder_involutive (w : Space10) (hw : w ≠ 0) :
    Function.Involutive (householderLinearMap w) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.householder_involutive w hw

def householderEquiv (w : Space10) (hw : w ≠ 0) : Space10 ≃ₗᵢ[ℝ] Space10 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.householderEquiv w hw

theorem exists_linearIsometryEquiv_unit_to_basisFirst {a : Space10} (ha : ‖a‖ = 1) :
    ∃ U : Space10 ≃ₗᵢ[ℝ] Space10, U a = basisFirst :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.exists_linearIsometryEquiv_unit_to_unit ha norm_basisFirst

theorem exists_linearIsometryEquiv_unit_to_unit {a b : Space10} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ∃ U : Space10 ≃ₗᵢ[ℝ] Space10, U a = b :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.exists_linearIsometryEquiv_unit_to_unit ha hb

def b10Ball : Set Space10 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.puncturedUnitBall 10

theorem measurableSet_b10Ball : MeasurableSet b10Ball :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.measurableSet_puncturedUnitBall 10

theorem volume_b10Ball_eq :
    volume b10Ball = volume (Metric.closedBall (0 : Space10) 1) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.volume_puncturedUnitBall_eq (by decide : 1 ≤ 10)

theorem volume_b10Ball_lt_top : volume b10Ball < ⊤ :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.volume_puncturedUnitBall_lt_top 10

theorem volume_b10Ball_toReal_pos : 0 < (volume b10Ball).toReal :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.volume_puncturedUnitBall_toReal_pos (by decide : 1 ≤ 10)

/-! ## Explicit cap and ball volumes -/

/-- Fraction of the sphere above the cut at height `c`. -/
def capFrac10 (c : ℝ) : ℝ :=
  (1 / Real.pi) * (Real.arccos c -
    c * Real.sqrt (1 - c ^ 2) *
      (1 + (2 / 3 : ℝ) * (1 - c ^ 2) + (8 / 15 : ℝ) * (1 - c ^ 2) ^ 2 +
        (16 / 35 : ℝ) * (1 - c ^ 2) ^ 3))

/-- The angular form of `capFrac10` on `[0, π]`. -/
def capTheta10 (θ : ℝ) : ℝ :=
  (1 / Real.pi) * (θ -
    Real.sin θ * Real.cos θ *
      (1 + (2 / 3 : ℝ) * (Real.sin θ) ^ 2 + (8 / 15 : ℝ) * (Real.sin θ) ^ 4 +
        (16 / 35 : ℝ) * (Real.sin θ) ^ 6))

theorem capTheta10_eq_sphericalCapTheta : capTheta10 = sphericalCapTheta 8 := by
  funext θ
  unfold capTheta10 sphericalCapTheta
  rw [wallisIntegral_8, integral_sin_pow_add_two 6 θ, integral_sin_pow_add_two 4 θ,
    integral_sin_pow_add_two 2 θ, integral_sin_pow_add_two 0 θ]
  norm_num
  ring

theorem hasDerivAt_capTheta10 (θ : ℝ) :
    HasDerivAt capTheta10 ((128 / (35 * Real.pi)) * (Real.sin θ) ^ 8) θ := by
  rw [capTheta10_eq_sphericalCapTheta]
  refine (TruthMines.Core.Geometry.SphericalRotationalAverage.hasDerivAt_sphericalCapTheta 8 θ).congr_deriv ?_
  rw [wallisIntegral_8]
  ring

/-- Antiderivative of `sin^10` vanishing at zero. -/
def sinPow10Prim (θ : ℝ) : ℝ :=
  (63 * Real.pi / 256) * capTheta10 θ - (1 / 10 : ℝ) * (Real.sin θ) ^ 9 * Real.cos θ

theorem hasDerivAt_sinPow10Prim (θ : ℝ) :
    HasDerivAt sinPow10Prim ((Real.sin θ) ^ 10) θ := by
  have h : sinPow10Prim = fun t => ∫ u in (0 : ℝ)..t, (Real.sin u) ^ 10 := by
    funext t
    unfold sinPow10Prim
    rw [capTheta10_eq_sphericalCapTheta, sphericalCapTheta, wallisIntegral_8,
      integral_sin_pow_add_two 8 t]
    norm_num
    field_simp [Real.pi_ne_zero]
    ring
  rw [h]
  have hc := Real.continuous_sin.pow 10
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 θ)
    (hc.stronglyMeasurableAtFilter volume (𝓝 θ)) hc.continuousAt

theorem capTheta10_eq_capFrac10_cos {θ : ℝ} (h0 : 0 ≤ θ) (hpi : θ ≤ Real.pi) :
    capTheta10 θ = capFrac10 (Real.cos θ) := by
  unfold capTheta10 capFrac10
  have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi h0 hpi
  have h1c2 : 1 - (Real.cos θ) ^ 2 = (Real.sin θ) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq θ]
  rw [Real.arccos_cos h0 hpi, h1c2, Real.sqrt_sq hsin_nn]
  ring

theorem capFrac10_eq_sphericalCapFrac {c : ℝ} (hc1 : -1 ≤ c) (hc2 : c ≤ 1) :
    capFrac10 c = sphericalCapFrac 10 c := by
  have h := capTheta10_eq_capFrac10_cos (Real.arccos_nonneg c) (Real.arccos_le_pi c)
  rw [Real.cos_arccos hc1 hc2, capTheta10_eq_sphericalCapTheta] at h
  exact h.symm

theorem capFrac10_nonneg {c : ℝ} (hc1 : -1 ≤ c) (hc2 : c ≤ 1) : 0 ≤ capFrac10 c := by
  rw [capFrac10_eq_sphericalCapFrac hc1 hc2]
  exact TruthMines.Core.Geometry.SphericalRotationalAverage.sphericalCapFrac_nonneg 10

theorem volume_closedBall_10_1 :
    volume (Metric.closedBall (0 : Space10) 1) =
      ENNReal.ofReal (63 * Real.pi / 256) * volume (Metric.ball (0 : Space9) 1) := by
  have h := TruthMines.Core.Geometry.SphericalRotationalAverage.volume_closedBall_succ_succ 8
  have hw : wallisIntegral (8 + 2) = 63 * Real.pi / 256 := by
    rw [TruthMines.Core.Geometry.SphericalRotationalAverage.wallisIntegral_succ_succ, wallisIntegral_8]
    norm_num
    ring
  rw [hw] at h
  exact h

theorem volume_b10_north_cap_eq {c : ℝ} (hc1 : -1 < c) (hc2 : c ≤ 1) :
    volume {y : Space10 | y ∈ b10Ball ∧ c ≤ y 0 / ‖y‖} =
      ENNReal.ofReal (capFrac10 c) * volume b10Ball := by
  rw [capFrac10_eq_sphericalCapFrac hc1.le hc2]
  exact TruthMines.Core.Geometry.SphericalRotationalAverage.volume_puncturedUnitBall_north_cap_eq 8 hc1 hc2

theorem volume_b10_cap_eq (a : Space10) (ha : ‖a‖ = 1) {c : ℝ} (hc1 : -1 < c) (hc2 : c ≤ 1) :
    volume {y : Space10 | y ∈ b10Ball ∧ c ≤ inner ℝ a y / ‖y‖} =
      ENNReal.ofReal (capFrac10 c) * volume b10Ball := by
  rw [capFrac10_eq_sphericalCapFrac hc1.le hc2]
  exact TruthMines.Core.Geometry.SphericalRotationalAverage.volume_puncturedUnitBall_cap_eq (by decide : 2 ≤ 10) a ha hc1 hc2

theorem setIntegral_b10_cos_unit (ξ : Space10) :
    (∫ y in b10Ball, Real.cos (inner ℝ ξ (‖y‖⁻¹ • y))) =
      omega10 ‖ξ‖ * (volume b10Ball).toReal := by
  rw [omega10_eq_sphericalOmega]
  exact TruthMines.Core.Geometry.SphericalRotationalAverage.setIntegral_puncturedUnitBall_cos_unit (by decide : 2 ≤ 10) ξ

/-! ## Isometric planar frame -/

def orthoProjPerp (y z : Space10) : Space10 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.orthoProjPerp y z

def rotDomain : Set (Space10 × Space10) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.rotDomain 10

def rotUnitFirst (p : Space10 × Space10) : Space10 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.rotUnitFirst p

def rotUnitSecond (p : Space10 × Space10) : Space10 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.rotUnitSecond p

def rot2D (p : Space10 × Space10) (x0 x1 : ℝ) : Space10 :=
  x0 • rotUnitFirst p + x1 • rotUnitSecond p

theorem measurable_orthoProjPerp : Measurable (fun p : Space10 × Space10 => orthoProjPerp p.1 p.2) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.measurable_orthoProjPerp 10

theorem measurableSet_rotDomain : MeasurableSet rotDomain :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.measurableSet_rotDomain 10

theorem measurable_rot2D (x0 x1 : ℝ) : Measurable (fun p : Space10 × Space10 => rot2D p x0 x1) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.measurable_rot2D 10 x0 x1

theorem volume_rotDomain_lt_top : volume rotDomain < ⊤ :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.volume_rotDomain_lt_top 10

theorem volume_rotDomain_toReal_pos : 0 < (volume rotDomain).toReal :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.volume_rotDomain_toReal_pos (by decide : 2 ≤ 10)

theorem rotUnit_orthonormal {p : Space10 × Space10} (hp : p ∈ rotDomain) :
    ‖rotUnitFirst p‖ = 1 ∧ ‖rotUnitSecond p‖ = 1 ∧ inner ℝ (rotUnitFirst p) (rotUnitSecond p) = 0 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.rotUnit_orthonormal hp

theorem norm_rot2D {p : Space10 × Space10} (hp : p ∈ rotDomain) (x0 x1 : ℝ) :
    ‖rot2D p x0 x1‖ = Real.sqrt (x0 ^ 2 + x1 ^ 2) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.norm_rot2D hp x0 x1

theorem dist_rot2D {p : Space10 × Space10} (hp : p ∈ rotDomain) (a0 a1 b0 b1 : ℝ) :
    dist (rot2D p a0 a1) (rot2D p b0 b1) = Real.sqrt ((a0 - b0) ^ 2 + (a1 - b1) ^ 2) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.dist_rot2D hp a0 a1 b0 b1

theorem orthoProjPerp_map (U : Space10 ≃ₗᵢ[ℝ] Space10) (y z : Space10) :
    orthoProjPerp (U y) (U z) = U (orthoProjPerp y z) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.orthoProjPerp_map U y z

theorem rot2D_map (U : Space10 ≃ₗᵢ[ℝ] Space10) (p : Space10 × Space10) (x0 x1 : ℝ) :
    rot2D (U p.1, U p.2) x0 x1 = U (rot2D p x0 x1) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.rot2D_map U p x0 x1

theorem preimage_prod_rotDomain (U : Space10 ≃ₗᵢ[ℝ] Space10) :
    (Prod.map U U) ⁻¹' rotDomain = rotDomain :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.preimage_prod_rotDomain U

theorem setIntegral_rotDomain_cos_inner (ξ : Space10) (x0 x1 : ℝ) :
    (∫ p in rotDomain, Real.cos (inner ℝ ξ (rot2D p x0 x1))) =
      omega10 (‖ξ‖ * Real.sqrt (x0 ^ 2 + x1 ^ 2)) * (volume rotDomain).toReal := by
  rw [omega10_eq_sphericalOmega]
  exact TruthMines.Core.Geometry.SphericalRotationalAverage.setIntegral_rotDomain_cos_inner (by decide : 2 ≤ 10) ξ x0 x1

end

end TruthMines.UnitDistanceDensity10D
