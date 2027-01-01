module

public import TruthMines.Core.Geometry.SphericalRotationalAverage
public import TruthMines.Results.UnitDistanceDensity20D.Statement
public import TruthMines.Results.UnitDistanceDensity20D.Spherical20DProfile

/-!
# Rotational averaging in dimension 20

Specialize the punctured ball and planar frame from the shared spherical kernel.
The Wallis recurrence identifies the explicit cap polynomial with the normalized integral.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.UnitDistanceDensity20D

noncomputable section

open MeasureTheory Set Topology TruthMines.Core
open TruthMines.Core.Geometry.SphericalRotationalAverage
  (sphericalCapTheta sphericalCapFrac integral_sin_pow_add_two wallisIntegral)

abbrev Space19 : Type := EuclideanSpace ℝ (Fin 19)

def basisFirst : Space20 := EuclideanSpace.single 0 (1 : ℝ)

def basisSecond : Space20 := EuclideanSpace.single 1 (1 : ℝ)

@[simp] theorem e0_zero : basisFirst 0 = 1 := by simp [basisFirst]

@[simp] theorem e0_one : basisFirst 1 = 0 := by simp [basisFirst]

@[simp] theorem e1_one : basisSecond 1 = 1 := by simp [basisSecond]

theorem norm_basisFirst : ‖basisFirst‖ = 1 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.norm_basisFirst 19

theorem norm_basisSecond : ‖basisSecond‖ = 1 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.norm_basisSecond 18

theorem inner_basisFirst (y : Space20) : inner ℝ basisFirst y = y 0 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.inner_basisFirst 19 y

theorem inner_basisSecond (y : Space20) : inner ℝ basisSecond y = y 1 := by
  simp [basisSecond, EuclideanSpace.inner_single_left]

def negIsometry20 : Space20 ≃ₗᵢ[ℝ] Space20 :=
  LinearIsometryEquiv.neg ℝ

@[simp] theorem negIsometry20_apply (y : Space20) : negIsometry20 y = -y := rfl

def splitCoord20 (y : Space20) : ℝ × Space19 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.splitCoord 19 y

theorem norm_sq_splitCoord20 (y : Space20) :
    ‖y‖ ^ 2 = (y 0) ^ 2 + ‖(splitCoord20 y).2‖ ^ 2 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.norm_sq_splitCoord 19 y

theorem continuous_splitCoord20 : Continuous splitCoord20 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.continuous_splitCoord 19

theorem volume_preserving_splitCoord20 :
    MeasurePreserving splitCoord20 (volume : Measure Space20)
      ((volume : Measure ℝ).prod (volume : Measure Space19)) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.volume_preserving_splitCoord 19

def householderLinearMap (w : Space20) : Space20 →ₗ[ℝ] Space20 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.householderLinearMap w

theorem householderLinearMap_apply (w v : Space20) :
    householderLinearMap w v = v - ((2 * inner ℝ w v) / ‖w‖ ^ 2) • w :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.householderLinearMap_apply w v

theorem householder_norm (w : Space20) (hw : w ≠ 0) (v : Space20) :
    ‖householderLinearMap w v‖ = ‖v‖ :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.householder_norm w hw v

theorem householder_involutive (w : Space20) (hw : w ≠ 0) :
    Function.Involutive (householderLinearMap w) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.householder_involutive w hw

def householderEquiv (w : Space20) (hw : w ≠ 0) : Space20 ≃ₗᵢ[ℝ] Space20 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.householderEquiv w hw

theorem exists_linearIsometryEquiv_unit_to_basisFirst {a : Space20} (ha : ‖a‖ = 1) :
    ∃ U : Space20 ≃ₗᵢ[ℝ] Space20, U a = basisFirst :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.exists_linearIsometryEquiv_unit_to_unit ha norm_basisFirst

theorem exists_linearIsometryEquiv_unit_to_unit {a b : Space20} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ∃ U : Space20 ≃ₗᵢ[ℝ] Space20, U a = b :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.exists_linearIsometryEquiv_unit_to_unit ha hb

def b20Ball : Set Space20 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.puncturedUnitBall 20

theorem measurableSet_b20Ball : MeasurableSet b20Ball :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.measurableSet_puncturedUnitBall 20

theorem volume_b20Ball_eq :
    volume b20Ball = volume (Metric.closedBall (0 : Space20) 1) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.volume_puncturedUnitBall_eq (by decide : 1 ≤ 20)

theorem volume_b20Ball_lt_top : volume b20Ball < ⊤ :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.volume_puncturedUnitBall_lt_top 20

theorem volume_b20Ball_toReal_pos : 0 < (volume b20Ball).toReal :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.volume_puncturedUnitBall_toReal_pos (by decide : 1 ≤ 20)

/-! ## Explicit cap and ball volumes -/

/-- Fraction of the sphere above the cut at height `c`. -/
def capFrac20 (c : ℝ) : ℝ :=
  (1 / Real.pi) * (Real.arccos c -
    c * Real.sqrt (1 - c ^ 2) *
      (1 + (2 / 3 : ℝ) * (1 - c ^ 2) + (8 / 15 : ℝ) * (1 - c ^ 2) ^ 2 +
        (16 / 35 : ℝ) * (1 - c ^ 2) ^ 3 + (128 / 315 : ℝ) * (1 - c ^ 2) ^ 4 +
        (256 / 693 : ℝ) * (1 - c ^ 2) ^ 5 + (1024 / 3003 : ℝ) * (1 - c ^ 2) ^ 6 +
        (2048 / 6435 : ℝ) * (1 - c ^ 2) ^ 7 + (32768 / 109395 : ℝ) * (1 - c ^ 2) ^ 8))

/-- The angular form of `capFrac20` on `[0, π]`. -/
def capTheta20 (θ : ℝ) : ℝ :=
  (1 / Real.pi) * (θ -
    Real.sin θ * Real.cos θ *
      (1 + (2 / 3 : ℝ) * (Real.sin θ) ^ 2 + (8 / 15 : ℝ) * (Real.sin θ) ^ 4 +
        (16 / 35 : ℝ) * (Real.sin θ) ^ 6 + (128 / 315 : ℝ) * (Real.sin θ) ^ 8 +
        (256 / 693 : ℝ) * (Real.sin θ) ^ 10 + (1024 / 3003 : ℝ) * (Real.sin θ) ^ 12 +
        (2048 / 6435 : ℝ) * (Real.sin θ) ^ 14 + (32768 / 109395 : ℝ) * (Real.sin θ) ^ 16))

theorem capTheta20_eq_sphericalCapTheta : capTheta20 = sphericalCapTheta 18 := by
  funext θ
  unfold capTheta20 sphericalCapTheta
  rw [wallisIntegral_18, integral_sin_pow_add_two 16 θ, integral_sin_pow_add_two 14 θ,
    integral_sin_pow_add_two 12 θ, integral_sin_pow_add_two 10 θ,
    integral_sin_pow_add_two 8 θ, integral_sin_pow_add_two 6 θ,
    integral_sin_pow_add_two 4 θ, integral_sin_pow_add_two 2 θ,
    integral_sin_pow_add_two 0 θ]
  norm_num
  ring

theorem hasDerivAt_capTheta20 (θ : ℝ) :
    HasDerivAt capTheta20 ((65536 / (12155 * Real.pi)) * (Real.sin θ) ^ 18) θ := by
  rw [capTheta20_eq_sphericalCapTheta]
  refine (TruthMines.Core.Geometry.SphericalRotationalAverage.hasDerivAt_sphericalCapTheta 18 θ).congr_deriv ?_
  rw [wallisIntegral_18]
  ring

/-- Antiderivative of `sin^20` vanishing at zero. -/
def sinPow20Prim (θ : ℝ) : ℝ :=
  (46189 * Real.pi / 262144) * capTheta20 θ - (1 / 20 : ℝ) * (Real.sin θ) ^ 19 * Real.cos θ

theorem hasDerivAt_sinPow20Prim (θ : ℝ) :
    HasDerivAt sinPow20Prim ((Real.sin θ) ^ 20) θ := by
  have h : sinPow20Prim = fun t => ∫ u in (0 : ℝ)..t, (Real.sin u) ^ 20 := by
    funext t
    unfold sinPow20Prim
    rw [capTheta20_eq_sphericalCapTheta, sphericalCapTheta, wallisIntegral_18,
      integral_sin_pow_add_two 18 t]
    norm_num
    field_simp [Real.pi_ne_zero]
    ring
  rw [h]
  have hc := Real.continuous_sin.pow 20
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 θ)
    (hc.stronglyMeasurableAtFilter volume (𝓝 θ)) hc.continuousAt

theorem capTheta20_eq_capFrac20_cos {θ : ℝ} (h0 : 0 ≤ θ) (hpi : θ ≤ Real.pi) :
    capTheta20 θ = capFrac20 (Real.cos θ) := by
  unfold capTheta20 capFrac20
  have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi h0 hpi
  have h1c2 : 1 - (Real.cos θ) ^ 2 = (Real.sin θ) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq θ]
  rw [Real.arccos_cos h0 hpi, h1c2, Real.sqrt_sq hsin_nn]
  ring

theorem capFrac20_eq_sphericalCapFrac {c : ℝ} (hc1 : -1 ≤ c) (hc2 : c ≤ 1) :
    capFrac20 c = sphericalCapFrac 20 c := by
  have h := capTheta20_eq_capFrac20_cos (Real.arccos_nonneg c) (Real.arccos_le_pi c)
  rw [Real.cos_arccos hc1 hc2, capTheta20_eq_sphericalCapTheta] at h
  exact h.symm

theorem capFrac20_nonneg {c : ℝ} (hc1 : -1 ≤ c) (hc2 : c ≤ 1) : 0 ≤ capFrac20 c := by
  rw [capFrac20_eq_sphericalCapFrac hc1 hc2]
  exact TruthMines.Core.Geometry.SphericalRotationalAverage.sphericalCapFrac_nonneg 20

theorem volume_closedBall_20_1 :
    volume (Metric.closedBall (0 : Space20) 1) =
      ENNReal.ofReal (46189 * Real.pi / 262144) * volume (Metric.ball (0 : Space19) 1) := by
  have h := TruthMines.Core.Geometry.SphericalRotationalAverage.volume_closedBall_succ_succ 18
  have hw : wallisIntegral (18 + 2) = 46189 * Real.pi / 262144 := by
    rw [TruthMines.Core.Geometry.SphericalRotationalAverage.wallisIntegral_succ_succ, wallisIntegral_18]
    norm_num
    ring
  rw [hw] at h
  exact h

theorem volume_b20_north_cap_eq {c : ℝ} (hc1 : -1 < c) (hc2 : c ≤ 1) :
    volume {y : Space20 | y ∈ b20Ball ∧ c ≤ y 0 / ‖y‖} =
      ENNReal.ofReal (capFrac20 c) * volume b20Ball := by
  rw [capFrac20_eq_sphericalCapFrac hc1.le hc2]
  exact TruthMines.Core.Geometry.SphericalRotationalAverage.volume_puncturedUnitBall_north_cap_eq 18 hc1 hc2

theorem volume_b20_cap_eq (a : Space20) (ha : ‖a‖ = 1) {c : ℝ} (hc1 : -1 < c) (hc2 : c ≤ 1) :
    volume {y : Space20 | y ∈ b20Ball ∧ c ≤ inner ℝ a y / ‖y‖} =
      ENNReal.ofReal (capFrac20 c) * volume b20Ball := by
  rw [capFrac20_eq_sphericalCapFrac hc1.le hc2]
  exact TruthMines.Core.Geometry.SphericalRotationalAverage.volume_puncturedUnitBall_cap_eq (by decide : 2 ≤ 20) a ha hc1 hc2

theorem setIntegral_b20_cos_unit (ξ : Space20) :
    (∫ y in b20Ball, Real.cos (inner ℝ ξ (‖y‖⁻¹ • y))) =
      omega20 ‖ξ‖ * (volume b20Ball).toReal := by
  rw [omega20_eq_sphericalOmega]
  exact TruthMines.Core.Geometry.SphericalRotationalAverage.setIntegral_puncturedUnitBall_cos_unit (by decide : 2 ≤ 20) ξ

/-! ## Isometric planar frame -/

def orthoProjPerp (y z : Space20) : Space20 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.orthoProjPerp y z

def rotDomain : Set (Space20 × Space20) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.rotDomain 20

def rotUnitFirst (p : Space20 × Space20) : Space20 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.rotUnitFirst p

def rotUnitSecond (p : Space20 × Space20) : Space20 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.rotUnitSecond p

def rot2D (p : Space20 × Space20) (x0 x1 : ℝ) : Space20 :=
  x0 • rotUnitFirst p + x1 • rotUnitSecond p

theorem measurable_orthoProjPerp : Measurable (fun p : Space20 × Space20 => orthoProjPerp p.1 p.2) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.measurable_orthoProjPerp 20

theorem measurableSet_rotDomain : MeasurableSet rotDomain :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.measurableSet_rotDomain 20

theorem measurable_rot2D (x0 x1 : ℝ) : Measurable (fun p : Space20 × Space20 => rot2D p x0 x1) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.measurable_rot2D 20 x0 x1

theorem volume_rotDomain_lt_top : volume rotDomain < ⊤ :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.volume_rotDomain_lt_top 20

theorem volume_rotDomain_toReal_pos : 0 < (volume rotDomain).toReal :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.volume_rotDomain_toReal_pos (by decide : 2 ≤ 20)

theorem rotUnit_orthonormal {p : Space20 × Space20} (hp : p ∈ rotDomain) :
    ‖rotUnitFirst p‖ = 1 ∧ ‖rotUnitSecond p‖ = 1 ∧ inner ℝ (rotUnitFirst p) (rotUnitSecond p) = 0 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.rotUnit_orthonormal hp

theorem norm_rot2D {p : Space20 × Space20} (hp : p ∈ rotDomain) (x0 x1 : ℝ) :
    ‖rot2D p x0 x1‖ = Real.sqrt (x0 ^ 2 + x1 ^ 2) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.norm_rot2D hp x0 x1

theorem dist_rot2D {p : Space20 × Space20} (hp : p ∈ rotDomain) (a0 a1 b0 b1 : ℝ) :
    dist (rot2D p a0 a1) (rot2D p b0 b1) = Real.sqrt ((a0 - b0) ^ 2 + (a1 - b1) ^ 2) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.dist_rot2D hp a0 a1 b0 b1

theorem orthoProjPerp_map (U : Space20 ≃ₗᵢ[ℝ] Space20) (y z : Space20) :
    orthoProjPerp (U y) (U z) = U (orthoProjPerp y z) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.orthoProjPerp_map U y z

theorem rot2D_map (U : Space20 ≃ₗᵢ[ℝ] Space20) (p : Space20 × Space20) (x0 x1 : ℝ) :
    rot2D (U p.1, U p.2) x0 x1 = U (rot2D p x0 x1) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.rot2D_map U p x0 x1

theorem preimage_prod_rotDomain (U : Space20 ≃ₗᵢ[ℝ] Space20) :
    (Prod.map U U) ⁻¹' rotDomain = rotDomain :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.preimage_prod_rotDomain U

theorem setIntegral_rotDomain_cos_inner (ξ : Space20) (x0 x1 : ℝ) :
    (∫ p in rotDomain, Real.cos (inner ℝ ξ (rot2D p x0 x1))) =
      omega20 (‖ξ‖ * Real.sqrt (x0 ^ 2 + x1 ^ 2)) * (volume rotDomain).toReal := by
  rw [omega20_eq_sphericalOmega]
  exact TruthMines.Core.Geometry.SphericalRotationalAverage.setIntegral_rotDomain_cos_inner (by decide : 2 ≤ 20) ξ x0 x1

end

end TruthMines.UnitDistanceDensity20D
