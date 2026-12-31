module

public import TruthMines.Core.Geometry.SphericalRotationalAverage
public import TruthMines.Results.UnitDistanceDensity18D.Statement
public import TruthMines.Results.UnitDistanceDensity18D.Spherical18DProfile

/-!
# Rotational averaging in dimension 18

Specialize the punctured ball and planar frame from the shared spherical kernel.
The Wallis recurrence identifies the explicit cap polynomial with the normalized integral.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.UnitDistanceDensity18D

noncomputable section

open MeasureTheory Set Topology TruthMines.Core
open TruthMines.Core.Geometry.SphericalRotationalAverage
  (sphericalCapTheta sphericalCapFrac integral_sin_pow_add_two wallisIntegral)

abbrev Space17 : Type := EuclideanSpace ℝ (Fin 17)

def basisFirst : Space18 := EuclideanSpace.single 0 (1 : ℝ)

def basisSecond : Space18 := EuclideanSpace.single 1 (1 : ℝ)

@[simp] theorem e0_zero : basisFirst 0 = 1 := by simp [basisFirst]

@[simp] theorem e0_one : basisFirst 1 = 0 := by simp [basisFirst]

@[simp] theorem e1_one : basisSecond 1 = 1 := by simp [basisSecond]

theorem norm_basisFirst : ‖basisFirst‖ = 1 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.norm_basisFirst 17

theorem norm_basisSecond : ‖basisSecond‖ = 1 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.norm_basisSecond 16

theorem inner_basisFirst (y : Space18) : inner ℝ basisFirst y = y 0 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.inner_basisFirst 17 y

theorem inner_basisSecond (y : Space18) : inner ℝ basisSecond y = y 1 := by
  simp [basisSecond, EuclideanSpace.inner_single_left]

def negIsometry18 : Space18 ≃ₗᵢ[ℝ] Space18 :=
  LinearIsometryEquiv.neg ℝ

@[simp] theorem negIsometry18_apply (y : Space18) : negIsometry18 y = -y := rfl

def splitCoord18 (y : Space18) : ℝ × Space17 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.splitCoord 17 y

theorem norm_sq_splitCoord18 (y : Space18) :
    ‖y‖ ^ 2 = (y 0) ^ 2 + ‖(splitCoord18 y).2‖ ^ 2 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.norm_sq_splitCoord 17 y

theorem continuous_splitCoord18 : Continuous splitCoord18 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.continuous_splitCoord 17

theorem volume_preserving_splitCoord18 :
    MeasurePreserving splitCoord18 (volume : Measure Space18)
      ((volume : Measure ℝ).prod (volume : Measure Space17)) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.volume_preserving_splitCoord 17

def householderLinearMap (w : Space18) : Space18 →ₗ[ℝ] Space18 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.householderLinearMap w

theorem householderLinearMap_apply (w v : Space18) :
    householderLinearMap w v = v - ((2 * inner ℝ w v) / ‖w‖ ^ 2) • w :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.householderLinearMap_apply w v

theorem householder_norm (w : Space18) (hw : w ≠ 0) (v : Space18) :
    ‖householderLinearMap w v‖ = ‖v‖ :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.householder_norm w hw v

theorem householder_involutive (w : Space18) (hw : w ≠ 0) :
    Function.Involutive (householderLinearMap w) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.householder_involutive w hw

def householderEquiv (w : Space18) (hw : w ≠ 0) : Space18 ≃ₗᵢ[ℝ] Space18 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.householderEquiv w hw

theorem exists_linearIsometryEquiv_unit_to_basisFirst {a : Space18} (ha : ‖a‖ = 1) :
    ∃ U : Space18 ≃ₗᵢ[ℝ] Space18, U a = basisFirst :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.exists_linearIsometryEquiv_unit_to_unit ha norm_basisFirst

theorem exists_linearIsometryEquiv_unit_to_unit {a b : Space18} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ∃ U : Space18 ≃ₗᵢ[ℝ] Space18, U a = b :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.exists_linearIsometryEquiv_unit_to_unit ha hb

def b18Ball : Set Space18 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.puncturedUnitBall 18

theorem measurableSet_b18Ball : MeasurableSet b18Ball :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.measurableSet_puncturedUnitBall 18

theorem volume_b18Ball_eq :
    volume b18Ball = volume (Metric.closedBall (0 : Space18) 1) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.volume_puncturedUnitBall_eq (by decide : 1 ≤ 18)

theorem volume_b18Ball_lt_top : volume b18Ball < ⊤ :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.volume_puncturedUnitBall_lt_top 18

theorem volume_b18Ball_toReal_pos : 0 < (volume b18Ball).toReal :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.volume_puncturedUnitBall_toReal_pos (by decide : 1 ≤ 18)

/-! ## Explicit cap and ball volumes -/

/-- Fraction of the sphere above the cut at height `c`. -/
def capFrac18 (c : ℝ) : ℝ :=
  (1 / Real.pi) * (Real.arccos c -
    c * Real.sqrt (1 - c ^ 2) *
      (1 + (2 / 3 : ℝ) * (1 - c ^ 2) + (8 / 15 : ℝ) * (1 - c ^ 2) ^ 2 +
        (16 / 35 : ℝ) * (1 - c ^ 2) ^ 3 + (128 / 315 : ℝ) * (1 - c ^ 2) ^ 4 +
        (256 / 693 : ℝ) * (1 - c ^ 2) ^ 5 + (1024 / 3003 : ℝ) * (1 - c ^ 2) ^ 6 +
        (2048 / 6435 : ℝ) * (1 - c ^ 2) ^ 7))

/-- The angular form of `capFrac18` on `[0, π]`. -/
def capTheta18 (θ : ℝ) : ℝ :=
  (1 / Real.pi) * (θ -
    Real.sin θ * Real.cos θ *
      (1 + (2 / 3 : ℝ) * (Real.sin θ) ^ 2 + (8 / 15 : ℝ) * (Real.sin θ) ^ 4 +
        (16 / 35 : ℝ) * (Real.sin θ) ^ 6 + (128 / 315 : ℝ) * (Real.sin θ) ^ 8 +
        (256 / 693 : ℝ) * (Real.sin θ) ^ 10 + (1024 / 3003 : ℝ) * (Real.sin θ) ^ 12 +
        (2048 / 6435 : ℝ) * (Real.sin θ) ^ 14))

theorem capTheta18_eq_sphericalCapTheta : capTheta18 = sphericalCapTheta 16 := by
  funext θ
  unfold capTheta18 sphericalCapTheta
  rw [wallisIntegral_16, integral_sin_pow_add_two 14 θ, integral_sin_pow_add_two 12 θ,
    integral_sin_pow_add_two 10 θ, integral_sin_pow_add_two 8 θ,
    integral_sin_pow_add_two 6 θ, integral_sin_pow_add_two 4 θ,
    integral_sin_pow_add_two 2 θ, integral_sin_pow_add_two 0 θ]
  norm_num
  ring

theorem hasDerivAt_capTheta18 (θ : ℝ) :
    HasDerivAt capTheta18 ((32768 / (6435 * Real.pi)) * (Real.sin θ) ^ 16) θ := by
  rw [capTheta18_eq_sphericalCapTheta]
  refine (TruthMines.Core.Geometry.SphericalRotationalAverage.hasDerivAt_sphericalCapTheta 16 θ).congr_deriv ?_
  rw [wallisIntegral_16]
  ring

/-- Antiderivative of `sin^18` vanishing at zero. -/
def sinPow18Prim (θ : ℝ) : ℝ :=
  (12155 * Real.pi / 65536) * capTheta18 θ - (1 / 18 : ℝ) * (Real.sin θ) ^ 17 * Real.cos θ

theorem hasDerivAt_sinPow18Prim (θ : ℝ) :
    HasDerivAt sinPow18Prim ((Real.sin θ) ^ 18) θ := by
  have h : sinPow18Prim = fun t => ∫ u in (0 : ℝ)..t, (Real.sin u) ^ 18 := by
    funext t
    unfold sinPow18Prim
    rw [capTheta18_eq_sphericalCapTheta, sphericalCapTheta, wallisIntegral_16,
      integral_sin_pow_add_two 16 t]
    norm_num
    field_simp [Real.pi_ne_zero]
    ring
  rw [h]
  have hc := Real.continuous_sin.pow 18
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 θ)
    (hc.stronglyMeasurableAtFilter volume (𝓝 θ)) hc.continuousAt

theorem capTheta18_eq_capFrac18_cos {θ : ℝ} (h0 : 0 ≤ θ) (hpi : θ ≤ Real.pi) :
    capTheta18 θ = capFrac18 (Real.cos θ) := by
  unfold capTheta18 capFrac18
  have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi h0 hpi
  have h1c2 : 1 - (Real.cos θ) ^ 2 = (Real.sin θ) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq θ]
  rw [Real.arccos_cos h0 hpi, h1c2, Real.sqrt_sq hsin_nn]
  ring

theorem capFrac18_eq_sphericalCapFrac {c : ℝ} (hc1 : -1 ≤ c) (hc2 : c ≤ 1) :
    capFrac18 c = sphericalCapFrac 18 c := by
  have h := capTheta18_eq_capFrac18_cos (Real.arccos_nonneg c) (Real.arccos_le_pi c)
  rw [Real.cos_arccos hc1 hc2, capTheta18_eq_sphericalCapTheta] at h
  exact h.symm

theorem capFrac18_nonneg {c : ℝ} (hc1 : -1 ≤ c) (hc2 : c ≤ 1) : 0 ≤ capFrac18 c := by
  rw [capFrac18_eq_sphericalCapFrac hc1 hc2]
  exact TruthMines.Core.Geometry.SphericalRotationalAverage.sphericalCapFrac_nonneg 18

theorem volume_closedBall_18_1 :
    volume (Metric.closedBall (0 : Space18) 1) =
      ENNReal.ofReal (12155 * Real.pi / 65536) * volume (Metric.ball (0 : Space17) 1) := by
  have h := TruthMines.Core.Geometry.SphericalRotationalAverage.volume_closedBall_succ_succ 16
  have hw : wallisIntegral (16 + 2) = 12155 * Real.pi / 65536 := by
    rw [TruthMines.Core.Geometry.SphericalRotationalAverage.wallisIntegral_succ_succ, wallisIntegral_16]
    norm_num
    ring
  rw [hw] at h
  exact h

theorem volume_b18_north_cap_eq {c : ℝ} (hc1 : -1 < c) (hc2 : c ≤ 1) :
    volume {y : Space18 | y ∈ b18Ball ∧ c ≤ y 0 / ‖y‖} =
      ENNReal.ofReal (capFrac18 c) * volume b18Ball := by
  rw [capFrac18_eq_sphericalCapFrac hc1.le hc2]
  exact TruthMines.Core.Geometry.SphericalRotationalAverage.volume_puncturedUnitBall_north_cap_eq 16 hc1 hc2

theorem volume_b18_cap_eq (a : Space18) (ha : ‖a‖ = 1) {c : ℝ} (hc1 : -1 < c) (hc2 : c ≤ 1) :
    volume {y : Space18 | y ∈ b18Ball ∧ c ≤ inner ℝ a y / ‖y‖} =
      ENNReal.ofReal (capFrac18 c) * volume b18Ball := by
  rw [capFrac18_eq_sphericalCapFrac hc1.le hc2]
  exact TruthMines.Core.Geometry.SphericalRotationalAverage.volume_puncturedUnitBall_cap_eq (by decide : 2 ≤ 18) a ha hc1 hc2

theorem setIntegral_b18_cos_unit (ξ : Space18) :
    (∫ y in b18Ball, Real.cos (inner ℝ ξ (‖y‖⁻¹ • y))) =
      omega18 ‖ξ‖ * (volume b18Ball).toReal := by
  rw [omega18_eq_sphericalOmega]
  exact TruthMines.Core.Geometry.SphericalRotationalAverage.setIntegral_puncturedUnitBall_cos_unit (by decide : 2 ≤ 18) ξ

/-! ## Isometric planar frame -/

def orthoProjPerp (y z : Space18) : Space18 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.orthoProjPerp y z

def rotDomain : Set (Space18 × Space18) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.rotDomain 18

def rotUnitFirst (p : Space18 × Space18) : Space18 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.rotUnitFirst p

def rotUnitSecond (p : Space18 × Space18) : Space18 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.rotUnitSecond p

def rot2D (p : Space18 × Space18) (x0 x1 : ℝ) : Space18 :=
  x0 • rotUnitFirst p + x1 • rotUnitSecond p

theorem measurable_orthoProjPerp : Measurable (fun p : Space18 × Space18 => orthoProjPerp p.1 p.2) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.measurable_orthoProjPerp 18

theorem measurableSet_rotDomain : MeasurableSet rotDomain :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.measurableSet_rotDomain 18

theorem measurable_rot2D (x0 x1 : ℝ) : Measurable (fun p : Space18 × Space18 => rot2D p x0 x1) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.measurable_rot2D 18 x0 x1

theorem volume_rotDomain_lt_top : volume rotDomain < ⊤ :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.volume_rotDomain_lt_top 18

theorem volume_rotDomain_toReal_pos : 0 < (volume rotDomain).toReal :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.volume_rotDomain_toReal_pos (by decide : 2 ≤ 18)

theorem rotUnit_orthonormal {p : Space18 × Space18} (hp : p ∈ rotDomain) :
    ‖rotUnitFirst p‖ = 1 ∧ ‖rotUnitSecond p‖ = 1 ∧ inner ℝ (rotUnitFirst p) (rotUnitSecond p) = 0 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.rotUnit_orthonormal hp

theorem norm_rot2D {p : Space18 × Space18} (hp : p ∈ rotDomain) (x0 x1 : ℝ) :
    ‖rot2D p x0 x1‖ = Real.sqrt (x0 ^ 2 + x1 ^ 2) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.norm_rot2D hp x0 x1

theorem dist_rot2D {p : Space18 × Space18} (hp : p ∈ rotDomain) (a0 a1 b0 b1 : ℝ) :
    dist (rot2D p a0 a1) (rot2D p b0 b1) = Real.sqrt ((a0 - b0) ^ 2 + (a1 - b1) ^ 2) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.dist_rot2D hp a0 a1 b0 b1

theorem orthoProjPerp_map (U : Space18 ≃ₗᵢ[ℝ] Space18) (y z : Space18) :
    orthoProjPerp (U y) (U z) = U (orthoProjPerp y z) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.orthoProjPerp_map U y z

theorem rot2D_map (U : Space18 ≃ₗᵢ[ℝ] Space18) (p : Space18 × Space18) (x0 x1 : ℝ) :
    rot2D (U p.1, U p.2) x0 x1 = U (rot2D p x0 x1) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.rot2D_map U p x0 x1

theorem preimage_prod_rotDomain (U : Space18 ≃ₗᵢ[ℝ] Space18) :
    (Prod.map U U) ⁻¹' rotDomain = rotDomain :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.preimage_prod_rotDomain U

theorem setIntegral_rotDomain_cos_inner (ξ : Space18) (x0 x1 : ℝ) :
    (∫ p in rotDomain, Real.cos (inner ℝ ξ (rot2D p x0 x1))) =
      omega18 (‖ξ‖ * Real.sqrt (x0 ^ 2 + x1 ^ 2)) * (volume rotDomain).toReal := by
  rw [omega18_eq_sphericalOmega]
  exact TruthMines.Core.Geometry.SphericalRotationalAverage.setIntegral_rotDomain_cos_inner (by decide : 2 ≤ 18) ξ x0 x1

end

end TruthMines.UnitDistanceDensity18D
