module

public import TruthMines.Core.Geometry.SphericalRotationalAverage
public import TruthMines.Results.UnitDistanceDensity16D.Statement
public import TruthMines.Results.UnitDistanceDensity16D.Spherical16DProfile

/-!
# Rotational averaging in dimension 16

Specialize the punctured ball and planar frame from the shared spherical kernel.
The Wallis recurrence identifies the explicit cap polynomial with the normalized integral.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.UnitDistanceDensity16D

noncomputable section

open MeasureTheory Set Topology TruthMines.Core
open TruthMines.Core.Geometry.SphericalRotationalAverage
  (sphericalCapTheta sphericalCapFrac integral_sin_pow_add_two wallisIntegral)

abbrev Space15 : Type := EuclideanSpace ℝ (Fin 15)

def basisFirst : Space16 := EuclideanSpace.single 0 (1 : ℝ)

def basisSecond : Space16 := EuclideanSpace.single 1 (1 : ℝ)

@[simp] theorem e0_zero : basisFirst 0 = 1 := by simp [basisFirst]

@[simp] theorem e0_one : basisFirst 1 = 0 := by simp [basisFirst]

@[simp] theorem e1_one : basisSecond 1 = 1 := by simp [basisSecond]

theorem norm_basisFirst : ‖basisFirst‖ = 1 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.norm_basisFirst 15

theorem norm_basisSecond : ‖basisSecond‖ = 1 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.norm_basisSecond 14

theorem inner_basisFirst (y : Space16) : inner ℝ basisFirst y = y 0 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.inner_basisFirst 15 y

theorem inner_basisSecond (y : Space16) : inner ℝ basisSecond y = y 1 := by
  simp [basisSecond, EuclideanSpace.inner_single_left]

def negIsometry16 : Space16 ≃ₗᵢ[ℝ] Space16 :=
  LinearIsometryEquiv.neg ℝ

@[simp] theorem negIsometry16_apply (y : Space16) : negIsometry16 y = -y := rfl

def splitCoord16 (y : Space16) : ℝ × Space15 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.splitCoord 15 y

theorem norm_sq_splitCoord16 (y : Space16) :
    ‖y‖ ^ 2 = (y 0) ^ 2 + ‖(splitCoord16 y).2‖ ^ 2 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.norm_sq_splitCoord 15 y

theorem continuous_splitCoord16 : Continuous splitCoord16 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.continuous_splitCoord 15

theorem volume_preserving_splitCoord16 :
    MeasurePreserving splitCoord16 (volume : Measure Space16)
      ((volume : Measure ℝ).prod (volume : Measure Space15)) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.volume_preserving_splitCoord 15

def householderLinearMap (w : Space16) : Space16 →ₗ[ℝ] Space16 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.householderLinearMap w

theorem householderLinearMap_apply (w v : Space16) :
    householderLinearMap w v = v - ((2 * inner ℝ w v) / ‖w‖ ^ 2) • w :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.householderLinearMap_apply w v

theorem householder_norm (w : Space16) (hw : w ≠ 0) (v : Space16) :
    ‖householderLinearMap w v‖ = ‖v‖ :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.householder_norm w hw v

theorem householder_involutive (w : Space16) (hw : w ≠ 0) :
    Function.Involutive (householderLinearMap w) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.householder_involutive w hw

def householderEquiv (w : Space16) (hw : w ≠ 0) : Space16 ≃ₗᵢ[ℝ] Space16 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.householderEquiv w hw

theorem exists_linearIsometryEquiv_unit_to_basisFirst {a : Space16} (ha : ‖a‖ = 1) :
    ∃ U : Space16 ≃ₗᵢ[ℝ] Space16, U a = basisFirst :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.exists_linearIsometryEquiv_unit_to_unit ha norm_basisFirst

theorem exists_linearIsometryEquiv_unit_to_unit {a b : Space16} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ∃ U : Space16 ≃ₗᵢ[ℝ] Space16, U a = b :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.exists_linearIsometryEquiv_unit_to_unit ha hb

def b16Ball : Set Space16 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.puncturedUnitBall 16

theorem measurableSet_b16Ball : MeasurableSet b16Ball :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.measurableSet_puncturedUnitBall 16

theorem volume_b16Ball_eq :
    volume b16Ball = volume (Metric.closedBall (0 : Space16) 1) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.volume_puncturedUnitBall_eq (by decide : 1 ≤ 16)

theorem volume_b16Ball_lt_top : volume b16Ball < ⊤ :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.volume_puncturedUnitBall_lt_top 16

theorem volume_b16Ball_toReal_pos : 0 < (volume b16Ball).toReal :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.volume_puncturedUnitBall_toReal_pos (by decide : 1 ≤ 16)

/-! ## Explicit cap and ball volumes -/

/-- Fraction of the sphere above the cut at height `c`. -/
def capFrac16 (c : ℝ) : ℝ :=
  (1 / Real.pi) * (Real.arccos c -
    c * Real.sqrt (1 - c ^ 2) *
      (1 + (2 / 3 : ℝ) * (1 - c ^ 2) + (8 / 15 : ℝ) * (1 - c ^ 2) ^ 2 +
        (16 / 35 : ℝ) * (1 - c ^ 2) ^ 3 + (128 / 315 : ℝ) * (1 - c ^ 2) ^ 4 +
        (256 / 693 : ℝ) * (1 - c ^ 2) ^ 5 + (1024 / 3003 : ℝ) * (1 - c ^ 2) ^ 6))

/-- The angular form of `capFrac16` on `[0, π]`. -/
def capTheta16 (θ : ℝ) : ℝ :=
  (1 / Real.pi) * (θ -
    Real.sin θ * Real.cos θ *
      (1 + (2 / 3 : ℝ) * (Real.sin θ) ^ 2 + (8 / 15 : ℝ) * (Real.sin θ) ^ 4 +
        (16 / 35 : ℝ) * (Real.sin θ) ^ 6 + (128 / 315 : ℝ) * (Real.sin θ) ^ 8 +
        (256 / 693 : ℝ) * (Real.sin θ) ^ 10 + (1024 / 3003 : ℝ) * (Real.sin θ) ^ 12))

theorem capTheta16_eq_sphericalCapTheta : capTheta16 = sphericalCapTheta 14 := by
  funext θ
  unfold capTheta16 sphericalCapTheta
  rw [wallisIntegral_14, integral_sin_pow_add_two 12 θ, integral_sin_pow_add_two 10 θ,
    integral_sin_pow_add_two 8 θ, integral_sin_pow_add_two 6 θ,
    integral_sin_pow_add_two 4 θ, integral_sin_pow_add_two 2 θ,
    integral_sin_pow_add_two 0 θ]
  norm_num
  ring

theorem hasDerivAt_capTheta16 (θ : ℝ) :
    HasDerivAt capTheta16 ((2048 / (429 * Real.pi)) * (Real.sin θ) ^ 14) θ := by
  rw [capTheta16_eq_sphericalCapTheta]
  refine (TruthMines.Core.Geometry.SphericalRotationalAverage.hasDerivAt_sphericalCapTheta 14 θ).congr_deriv ?_
  rw [wallisIntegral_14]
  ring

/-- Antiderivative of `sin^16` vanishing at zero. -/
def sinPow16Prim (θ : ℝ) : ℝ :=
  (6435 * Real.pi / 32768) * capTheta16 θ - (1 / 16 : ℝ) * (Real.sin θ) ^ 15 * Real.cos θ

theorem hasDerivAt_sinPow16Prim (θ : ℝ) :
    HasDerivAt sinPow16Prim ((Real.sin θ) ^ 16) θ := by
  have h : sinPow16Prim = fun t => ∫ u in (0 : ℝ)..t, (Real.sin u) ^ 16 := by
    funext t
    unfold sinPow16Prim
    rw [capTheta16_eq_sphericalCapTheta, sphericalCapTheta, wallisIntegral_14,
      integral_sin_pow_add_two 14 t]
    norm_num
    field_simp [Real.pi_ne_zero]
    ring
  rw [h]
  have hc := Real.continuous_sin.pow 16
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 θ)
    (hc.stronglyMeasurableAtFilter volume (𝓝 θ)) hc.continuousAt

theorem capTheta16_eq_capFrac16_cos {θ : ℝ} (h0 : 0 ≤ θ) (hpi : θ ≤ Real.pi) :
    capTheta16 θ = capFrac16 (Real.cos θ) := by
  unfold capTheta16 capFrac16
  have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi h0 hpi
  have h1c2 : 1 - (Real.cos θ) ^ 2 = (Real.sin θ) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq θ]
  rw [Real.arccos_cos h0 hpi, h1c2, Real.sqrt_sq hsin_nn]
  ring

theorem capFrac16_eq_sphericalCapFrac {c : ℝ} (hc1 : -1 ≤ c) (hc2 : c ≤ 1) :
    capFrac16 c = sphericalCapFrac 16 c := by
  have h := capTheta16_eq_capFrac16_cos (Real.arccos_nonneg c) (Real.arccos_le_pi c)
  rw [Real.cos_arccos hc1 hc2, capTheta16_eq_sphericalCapTheta] at h
  exact h.symm

theorem capFrac16_nonneg {c : ℝ} (hc1 : -1 ≤ c) (hc2 : c ≤ 1) : 0 ≤ capFrac16 c := by
  rw [capFrac16_eq_sphericalCapFrac hc1 hc2]
  exact TruthMines.Core.Geometry.SphericalRotationalAverage.sphericalCapFrac_nonneg 16

theorem volume_closedBall_16_1 :
    volume (Metric.closedBall (0 : Space16) 1) =
      ENNReal.ofReal (6435 * Real.pi / 32768) * volume (Metric.ball (0 : Space15) 1) := by
  have h := TruthMines.Core.Geometry.SphericalRotationalAverage.volume_closedBall_succ_succ 14
  have hw : wallisIntegral (14 + 2) = 6435 * Real.pi / 32768 := by
    rw [TruthMines.Core.Geometry.SphericalRotationalAverage.wallisIntegral_succ_succ, wallisIntegral_14]
    norm_num
    ring
  rw [hw] at h
  exact h

theorem volume_b16_north_cap_eq {c : ℝ} (hc1 : -1 < c) (hc2 : c ≤ 1) :
    volume {y : Space16 | y ∈ b16Ball ∧ c ≤ y 0 / ‖y‖} =
      ENNReal.ofReal (capFrac16 c) * volume b16Ball := by
  rw [capFrac16_eq_sphericalCapFrac hc1.le hc2]
  exact TruthMines.Core.Geometry.SphericalRotationalAverage.volume_puncturedUnitBall_north_cap_eq 14 hc1 hc2

theorem volume_b16_cap_eq (a : Space16) (ha : ‖a‖ = 1) {c : ℝ} (hc1 : -1 < c) (hc2 : c ≤ 1) :
    volume {y : Space16 | y ∈ b16Ball ∧ c ≤ inner ℝ a y / ‖y‖} =
      ENNReal.ofReal (capFrac16 c) * volume b16Ball := by
  rw [capFrac16_eq_sphericalCapFrac hc1.le hc2]
  exact TruthMines.Core.Geometry.SphericalRotationalAverage.volume_puncturedUnitBall_cap_eq (by decide : 2 ≤ 16) a ha hc1 hc2

theorem setIntegral_b16_cos_unit (ξ : Space16) :
    (∫ y in b16Ball, Real.cos (inner ℝ ξ (‖y‖⁻¹ • y))) =
      omega16 ‖ξ‖ * (volume b16Ball).toReal := by
  rw [omega16_eq_sphericalOmega]
  exact TruthMines.Core.Geometry.SphericalRotationalAverage.setIntegral_puncturedUnitBall_cos_unit (by decide : 2 ≤ 16) ξ

/-! ## Isometric planar frame -/

def orthoProjPerp (y z : Space16) : Space16 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.orthoProjPerp y z

def rotDomain : Set (Space16 × Space16) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.rotDomain 16

def rotUnitFirst (p : Space16 × Space16) : Space16 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.rotUnitFirst p

def rotUnitSecond (p : Space16 × Space16) : Space16 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.rotUnitSecond p

def rot2D (p : Space16 × Space16) (x0 x1 : ℝ) : Space16 :=
  x0 • rotUnitFirst p + x1 • rotUnitSecond p

theorem measurable_orthoProjPerp : Measurable (fun p : Space16 × Space16 => orthoProjPerp p.1 p.2) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.measurable_orthoProjPerp 16

theorem measurableSet_rotDomain : MeasurableSet rotDomain :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.measurableSet_rotDomain 16

theorem measurable_rot2D (x0 x1 : ℝ) : Measurable (fun p : Space16 × Space16 => rot2D p x0 x1) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.measurable_rot2D 16 x0 x1

theorem volume_rotDomain_lt_top : volume rotDomain < ⊤ :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.volume_rotDomain_lt_top 16

theorem volume_rotDomain_toReal_pos : 0 < (volume rotDomain).toReal :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.volume_rotDomain_toReal_pos (by decide : 2 ≤ 16)

theorem rotUnit_orthonormal {p : Space16 × Space16} (hp : p ∈ rotDomain) :
    ‖rotUnitFirst p‖ = 1 ∧ ‖rotUnitSecond p‖ = 1 ∧ inner ℝ (rotUnitFirst p) (rotUnitSecond p) = 0 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.rotUnit_orthonormal hp

theorem norm_rot2D {p : Space16 × Space16} (hp : p ∈ rotDomain) (x0 x1 : ℝ) :
    ‖rot2D p x0 x1‖ = Real.sqrt (x0 ^ 2 + x1 ^ 2) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.norm_rot2D hp x0 x1

theorem dist_rot2D {p : Space16 × Space16} (hp : p ∈ rotDomain) (a0 a1 b0 b1 : ℝ) :
    dist (rot2D p a0 a1) (rot2D p b0 b1) = Real.sqrt ((a0 - b0) ^ 2 + (a1 - b1) ^ 2) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.dist_rot2D hp a0 a1 b0 b1

theorem orthoProjPerp_map (U : Space16 ≃ₗᵢ[ℝ] Space16) (y z : Space16) :
    orthoProjPerp (U y) (U z) = U (orthoProjPerp y z) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.orthoProjPerp_map U y z

theorem rot2D_map (U : Space16 ≃ₗᵢ[ℝ] Space16) (p : Space16 × Space16) (x0 x1 : ℝ) :
    rot2D (U p.1, U p.2) x0 x1 = U (rot2D p x0 x1) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.rot2D_map U p x0 x1

theorem preimage_prod_rotDomain (U : Space16 ≃ₗᵢ[ℝ] Space16) :
    (Prod.map U U) ⁻¹' rotDomain = rotDomain :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.preimage_prod_rotDomain U

theorem setIntegral_rotDomain_cos_inner (ξ : Space16) (x0 x1 : ℝ) :
    (∫ p in rotDomain, Real.cos (inner ℝ ξ (rot2D p x0 x1))) =
      omega16 (‖ξ‖ * Real.sqrt (x0 ^ 2 + x1 ^ 2)) * (volume rotDomain).toReal := by
  rw [omega16_eq_sphericalOmega]
  exact TruthMines.Core.Geometry.SphericalRotationalAverage.setIntegral_rotDomain_cos_inner (by decide : 2 ≤ 16) ξ x0 x1

end

end TruthMines.UnitDistanceDensity16D
