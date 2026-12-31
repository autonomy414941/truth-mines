module

public import TruthMines.Core.Geometry.SphericalRotationalAverage
public import TruthMines.Results.UnitDistanceDensity24D.Statement
public import TruthMines.Results.UnitDistanceDensity24D.Spherical24DProfile

/-!
# Rotational averaging in dimension 24

Specialize the punctured ball and planar frame from the shared spherical kernel.
The Wallis recurrence identifies the explicit cap polynomial with the normalized integral.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.UnitDistanceDensity24D

noncomputable section

open MeasureTheory Set Topology TruthMines.Core
open TruthMines.Core.Geometry.SphericalRotationalAverage
  (sphericalCapTheta sphericalCapFrac integral_sin_pow_add_two wallisIntegral)

abbrev Space23 : Type := EuclideanSpace ℝ (Fin 23)

def basisFirst : Space24 := EuclideanSpace.single 0 (1 : ℝ)

def basisSecond : Space24 := EuclideanSpace.single 1 (1 : ℝ)

@[simp] theorem e0_zero : basisFirst 0 = 1 := by simp [basisFirst]

@[simp] theorem e0_one : basisFirst 1 = 0 := by simp [basisFirst]

@[simp] theorem e1_one : basisSecond 1 = 1 := by simp [basisSecond]

theorem norm_basisFirst : ‖basisFirst‖ = 1 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.norm_basisFirst 23

theorem norm_basisSecond : ‖basisSecond‖ = 1 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.norm_basisSecond 22

theorem inner_basisFirst (y : Space24) : inner ℝ basisFirst y = y 0 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.inner_basisFirst 23 y

theorem inner_basisSecond (y : Space24) : inner ℝ basisSecond y = y 1 := by
  simp [basisSecond, EuclideanSpace.inner_single_left]

def negIsometry24 : Space24 ≃ₗᵢ[ℝ] Space24 :=
  LinearIsometryEquiv.neg ℝ

@[simp] theorem negIsometry24_apply (y : Space24) : negIsometry24 y = -y := rfl

def splitCoord24 (y : Space24) : ℝ × Space23 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.splitCoord 23 y

theorem norm_sq_splitCoord24 (y : Space24) :
    ‖y‖ ^ 2 = (y 0) ^ 2 + ‖(splitCoord24 y).2‖ ^ 2 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.norm_sq_splitCoord 23 y

theorem continuous_splitCoord24 : Continuous splitCoord24 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.continuous_splitCoord 23

theorem volume_preserving_splitCoord24 :
    MeasurePreserving splitCoord24 (volume : Measure Space24)
      ((volume : Measure ℝ).prod (volume : Measure Space23)) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.volume_preserving_splitCoord 23

def householderLinearMap (w : Space24) : Space24 →ₗ[ℝ] Space24 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.householderLinearMap w

theorem householderLinearMap_apply (w v : Space24) :
    householderLinearMap w v = v - ((2 * inner ℝ w v) / ‖w‖ ^ 2) • w :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.householderLinearMap_apply w v

theorem householder_norm (w : Space24) (hw : w ≠ 0) (v : Space24) :
    ‖householderLinearMap w v‖ = ‖v‖ :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.householder_norm w hw v

theorem householder_involutive (w : Space24) (hw : w ≠ 0) :
    Function.Involutive (householderLinearMap w) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.householder_involutive w hw

def householderEquiv (w : Space24) (hw : w ≠ 0) : Space24 ≃ₗᵢ[ℝ] Space24 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.householderEquiv w hw

theorem exists_linearIsometryEquiv_unit_to_basisFirst {a : Space24} (ha : ‖a‖ = 1) :
    ∃ U : Space24 ≃ₗᵢ[ℝ] Space24, U a = basisFirst :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.exists_linearIsometryEquiv_unit_to_unit ha norm_basisFirst

theorem exists_linearIsometryEquiv_unit_to_unit {a b : Space24} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ∃ U : Space24 ≃ₗᵢ[ℝ] Space24, U a = b :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.exists_linearIsometryEquiv_unit_to_unit ha hb

def b24Ball : Set Space24 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.puncturedUnitBall 24

theorem measurableSet_b24Ball : MeasurableSet b24Ball :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.measurableSet_puncturedUnitBall 24

theorem volume_b24Ball_eq :
    volume b24Ball = volume (Metric.closedBall (0 : Space24) 1) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.volume_puncturedUnitBall_eq (by decide : 1 ≤ 24)

theorem volume_b24Ball_lt_top : volume b24Ball < ⊤ :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.volume_puncturedUnitBall_lt_top 24

theorem volume_b24Ball_toReal_pos : 0 < (volume b24Ball).toReal :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.volume_puncturedUnitBall_toReal_pos (by decide : 1 ≤ 24)

/-! ## Explicit cap and ball volumes -/

private theorem wallisIntegral_22 : wallisIntegral 22 = 88179 * Real.pi / 524288 := by
  have h := TruthMines.UnitDistanceDensity4D.integral_sin_pow_two_mul 11
  norm_num [Nat.factorial] at h
  unfold wallisIntegral
  rw [h]
  ring

private theorem omega24_eq_sphericalOmega :
    omega24 = TruthMines.Core.Geometry.SphericalRotationalAverage.sphericalOmega 24 := by
  funext x
  rw [omega24_eq_integral]
  unfold TruthMines.Core.Geometry.SphericalRotationalAverage.sphericalOmega
  norm_num [wallisIntegral_22]

/-- Fraction of the sphere above the cut at height `c`. -/
def capFrac24 (c : ℝ) : ℝ :=
  (1 / Real.pi) * (Real.arccos c -
    c * Real.sqrt (1 - c ^ 2) *
      (1 + (2 / 3 : ℝ) * (1 - c ^ 2) + (8 / 15 : ℝ) * (1 - c ^ 2) ^ 2 + (16 / 35 : ℝ) * (1 - c ^ 2) ^ 3 + (128 / 315 : ℝ) * (1 - c ^ 2) ^ 4 + (256 / 693 : ℝ) * (1 - c ^ 2) ^ 5 + (1024 / 3003 : ℝ) * (1 - c ^ 2) ^ 6 + (2048 / 6435 : ℝ) * (1 - c ^ 2) ^ 7 + (32768 / 109395 : ℝ) * (1 - c ^ 2) ^ 8 + (65536 / 230945 : ℝ) * (1 - c ^ 2) ^ 9 + (262144 / 969969 : ℝ) * (1 - c ^ 2) ^ 10))

/-- Angular parameterization `capTheta24(θ) = capFrac24(cos θ)` on `θ ∈ [0, π]`. -/
def capTheta24 (θ : ℝ) : ℝ :=
  (1 / Real.pi) * (θ -
    Real.sin θ * Real.cos θ *
      (1 + (2 / 3 : ℝ) * (Real.sin θ) ^ 2 + (8 / 15 : ℝ) * (Real.sin θ) ^ 4 + (16 / 35 : ℝ) * (Real.sin θ) ^ 6 + (128 / 315 : ℝ) * (Real.sin θ) ^ 8 + (256 / 693 : ℝ) * (Real.sin θ) ^ 10 + (1024 / 3003 : ℝ) * (Real.sin θ) ^ 12 + (2048 / 6435 : ℝ) * (Real.sin θ) ^ 14 + (32768 / 109395 : ℝ) * (Real.sin θ) ^ 16 + (65536 / 230945 : ℝ) * (Real.sin θ) ^ 18 + (262144 / 969969 : ℝ) * (Real.sin θ) ^ 20))

theorem capTheta24_eq_sphericalCapTheta : capTheta24 = sphericalCapTheta 22 := by
  funext θ
  unfold capTheta24 sphericalCapTheta
  rw [wallisIntegral_22, integral_sin_pow_add_two 20 θ, integral_sin_pow_add_two 18 θ,
    integral_sin_pow_add_two 16 θ, integral_sin_pow_add_two 14 θ,
    integral_sin_pow_add_two 12 θ, integral_sin_pow_add_two 10 θ,
    integral_sin_pow_add_two 8 θ, integral_sin_pow_add_two 6 θ,
    integral_sin_pow_add_two 4 θ, integral_sin_pow_add_two 2 θ,
    integral_sin_pow_add_two 0 θ]
  norm_num
  ring

theorem hasDerivAt_capTheta24 (θ : ℝ) :
    HasDerivAt capTheta24 ((524288 / (88179 * Real.pi)) * (Real.sin θ) ^ 22) θ := by
  rw [capTheta24_eq_sphericalCapTheta]
  refine (TruthMines.Core.Geometry.SphericalRotationalAverage.hasDerivAt_sphericalCapTheta 22 θ).congr_deriv ?_
  rw [wallisIntegral_22]
  ring

/-- Antiderivative of `sin^24` vanishing at zero. -/
def sinPow24Prim (θ : ℝ) : ℝ :=
  (676039 * Real.pi / 4194304) * capTheta24 θ - (1 / 24 : ℝ) * (Real.sin θ) ^ 23 * Real.cos θ

theorem hasDerivAt_sinPow24Prim (θ : ℝ) :
    HasDerivAt sinPow24Prim ((Real.sin θ) ^ 24) θ := by
  have h : sinPow24Prim = fun t => ∫ u in (0 : ℝ)..t, (Real.sin u) ^ 24 := by
    funext t
    unfold sinPow24Prim
    rw [capTheta24_eq_sphericalCapTheta, sphericalCapTheta, wallisIntegral_22,
      integral_sin_pow_add_two 22 t]
    norm_num
    field_simp [Real.pi_ne_zero]
    ring
  rw [h]
  have hc := Real.continuous_sin.pow 24
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 θ)
    (hc.stronglyMeasurableAtFilter volume (𝓝 θ)) hc.continuousAt

theorem capTheta24_eq_capFrac24_cos {θ : ℝ} (h0 : 0 ≤ θ) (hpi : θ ≤ Real.pi) :
    capTheta24 θ = capFrac24 (Real.cos θ) := by
  unfold capTheta24 capFrac24
  have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi h0 hpi
  have h1c2 : 1 - (Real.cos θ) ^ 2 = (Real.sin θ) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq θ]
  rw [Real.arccos_cos h0 hpi, h1c2, Real.sqrt_sq hsin_nn]
  ring

theorem capFrac24_eq_sphericalCapFrac {c : ℝ} (hc1 : -1 ≤ c) (hc2 : c ≤ 1) :
    capFrac24 c = sphericalCapFrac 24 c := by
  have h := capTheta24_eq_capFrac24_cos (Real.arccos_nonneg c) (Real.arccos_le_pi c)
  rw [Real.cos_arccos hc1 hc2, capTheta24_eq_sphericalCapTheta] at h
  exact h.symm

theorem capFrac24_nonneg {c : ℝ} (hc1 : -1 ≤ c) (hc2 : c ≤ 1) : 0 ≤ capFrac24 c := by
  rw [capFrac24_eq_sphericalCapFrac hc1 hc2]
  exact TruthMines.Core.Geometry.SphericalRotationalAverage.sphericalCapFrac_nonneg 24

theorem volume_closedBall_23 :
    volume (Metric.closedBall (0 : Space24) 1) =
      ENNReal.ofReal (676039 * Real.pi / 4194304) * volume (Metric.ball (0 : Space23) 1) := by
  have h := TruthMines.Core.Geometry.SphericalRotationalAverage.volume_closedBall_succ_succ 22
  have hw : wallisIntegral (22 + 2) = 676039 * Real.pi / 4194304 := by
    rw [TruthMines.Core.Geometry.SphericalRotationalAverage.wallisIntegral_succ_succ, wallisIntegral_22]
    norm_num
    ring
  rw [hw] at h
  exact h

theorem volume_b24_north_cap_eq {c : ℝ} (hc1 : -1 < c) (hc2 : c ≤ 1) :
    volume {y : Space24 | y ∈ b24Ball ∧ c ≤ y 0 / ‖y‖} =
      ENNReal.ofReal (capFrac24 c) * volume b24Ball := by
  rw [capFrac24_eq_sphericalCapFrac hc1.le hc2]
  exact TruthMines.Core.Geometry.SphericalRotationalAverage.volume_puncturedUnitBall_north_cap_eq 22 hc1 hc2

theorem volume_b24_cap_eq (a : Space24) (ha : ‖a‖ = 1) {c : ℝ} (hc1 : -1 < c) (hc2 : c ≤ 1) :
    volume {y : Space24 | y ∈ b24Ball ∧ c ≤ inner ℝ a y / ‖y‖} =
      ENNReal.ofReal (capFrac24 c) * volume b24Ball := by
  rw [capFrac24_eq_sphericalCapFrac hc1.le hc2]
  exact TruthMines.Core.Geometry.SphericalRotationalAverage.volume_puncturedUnitBall_cap_eq (by decide : 2 ≤ 24) a ha hc1 hc2

theorem setIntegral_b24_cos_unit (ξ : Space24) :
    (∫ y in b24Ball, Real.cos (inner ℝ ξ (‖y‖⁻¹ • y))) =
      omega24 ‖ξ‖ * (volume b24Ball).toReal := by
  rw [omega24_eq_sphericalOmega]
  exact TruthMines.Core.Geometry.SphericalRotationalAverage.setIntegral_puncturedUnitBall_cos_unit (by decide : 2 ≤ 24) ξ

/-! ## Isometric planar frame -/

def orthoProjPerp (y z : Space24) : Space24 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.orthoProjPerp y z

def rotDomain : Set (Space24 × Space24) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.rotDomain 24

def rotUnitFirst (p : Space24 × Space24) : Space24 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.rotUnitFirst p

def rotUnitSecond (p : Space24 × Space24) : Space24 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.rotUnitSecond p

def rot2D (p : Space24 × Space24) (x0 x1 : ℝ) : Space24 :=
  x0 • rotUnitFirst p + x1 • rotUnitSecond p

theorem measurable_orthoProjPerp : Measurable (fun p : Space24 × Space24 => orthoProjPerp p.1 p.2) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.measurable_orthoProjPerp 24

theorem measurableSet_rotDomain : MeasurableSet rotDomain :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.measurableSet_rotDomain 24

theorem measurable_rot2D (x0 x1 : ℝ) : Measurable (fun p : Space24 × Space24 => rot2D p x0 x1) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.measurable_rot2D 24 x0 x1

theorem volume_rotDomain_lt_top : volume rotDomain < ⊤ :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.volume_rotDomain_lt_top 24

theorem volume_rotDomain_toReal_pos : 0 < (volume rotDomain).toReal :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.volume_rotDomain_toReal_pos (by decide : 2 ≤ 24)

theorem rotUnit_orthonormal {p : Space24 × Space24} (hp : p ∈ rotDomain) :
    ‖rotUnitFirst p‖ = 1 ∧ ‖rotUnitSecond p‖ = 1 ∧ inner ℝ (rotUnitFirst p) (rotUnitSecond p) = 0 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.rotUnit_orthonormal hp

theorem norm_rot2D {p : Space24 × Space24} (hp : p ∈ rotDomain) (x0 x1 : ℝ) :
    ‖rot2D p x0 x1‖ = Real.sqrt (x0 ^ 2 + x1 ^ 2) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.norm_rot2D hp x0 x1

theorem dist_rot2D {p : Space24 × Space24} (hp : p ∈ rotDomain) (a0 a1 b0 b1 : ℝ) :
    dist (rot2D p a0 a1) (rot2D p b0 b1) = Real.sqrt ((a0 - b0) ^ 2 + (a1 - b1) ^ 2) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.dist_rot2D hp a0 a1 b0 b1

theorem orthoProjPerp_map (U : Space24 ≃ₗᵢ[ℝ] Space24) (y z : Space24) :
    orthoProjPerp (U y) (U z) = U (orthoProjPerp y z) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.orthoProjPerp_map U y z

theorem rot2D_map (U : Space24 ≃ₗᵢ[ℝ] Space24) (p : Space24 × Space24) (x0 x1 : ℝ) :
    rot2D (U p.1, U p.2) x0 x1 = U (rot2D p x0 x1) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.rot2D_map U p x0 x1

theorem preimage_prod_rotDomain (U : Space24 ≃ₗᵢ[ℝ] Space24) :
    (Prod.map U U) ⁻¹' rotDomain = rotDomain :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.preimage_prod_rotDomain U

theorem setIntegral_rotDomain_cos_inner (ξ : Space24) (x0 x1 : ℝ) :
    (∫ p in rotDomain, Real.cos (inner ℝ ξ (rot2D p x0 x1))) =
      omega24 (‖ξ‖ * Real.sqrt (x0 ^ 2 + x1 ^ 2)) * (volume rotDomain).toReal := by
  rw [omega24_eq_sphericalOmega]
  exact TruthMines.Core.Geometry.SphericalRotationalAverage.setIntegral_rotDomain_cos_inner (by decide : 2 ≤ 24) ξ x0 x1

end

end TruthMines.UnitDistanceDensity24D
