module

public import TruthMines.Core.Geometry.SphericalRotationalAverage
public import TruthMines.Results.UnitDistanceDensity8D.Statement
public import TruthMines.Results.UnitDistanceDensity8D.SphericalProfiles

/-!
# Rotational averaging in dimension 8

Specialize the punctured ball and planar frame from the shared spherical kernel.
The Wallis recurrence identifies the explicit cap polynomial with the normalized integral.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity8D

noncomputable section

open TruthMines.Core.Analysis.BesselEnvelopes
open MeasureTheory Set Topology TruthMines.Core
open TruthMines.Core.Geometry.SphericalRotationalAverage
  (sphericalCapTheta sphericalCapFrac integral_sin_pow_add_two wallisIntegral)

/-- Seven-dimensional Euclidean space `ℝ⁷` for the orthogonal fiber of `ℝ⁸ ≃ ℝ × ℝ⁷`. -/
abbrev Space7 : Type := EuclideanSpace ℝ (Fin 7)

/-- Standard basis vector `e₀ = (1, 0, ..., 0) ∈ ℝ⁸`. -/
def e0 : Space8 := EuclideanSpace.single 0 (1 : ℝ)

/-- Standard basis vector `e₁ = (0, 1, 0, ..., 0) ∈ ℝ⁸`. -/
def e1 : Space8 := EuclideanSpace.single 1 (1 : ℝ)

@[simp] theorem e0_zero : e0 0 = 1 := by simp [e0]
@[simp] theorem e0_one : e0 1 = 0 := by simp [e0]
@[simp] theorem e1_one : e1 1 = 1 := by simp [e1]

theorem norm_e0 : ‖e0‖ = 1 := by
  simp [e0, PiLp.norm_single]

theorem norm_e1 : ‖e1‖ = 1 := by
  simp [e1, PiLp.norm_single]

theorem inner_e0 (y : Space8) : inner ℝ e0 y = y 0 := by
  simp [e0, EuclideanSpace.inner_single_left]

theorem inner_e1 (y : Space8) : inner ℝ e1 y = y 1 := by
  simp [e1, EuclideanSpace.inner_single_left]

/-- Coordinate negation `y ↦ -y` as a linear isometry equivalence of `ℝ⁸`. -/
def negIsometry8 : Space8 ≃ₗᵢ[ℝ] Space8 :=
  LinearIsometryEquiv.neg ℝ

@[simp] theorem negIsometry8_apply (y : Space8) : negIsometry8 y = -y := rfl

/-! ## Coordinate Splitting `ℝ⁸ ≃ ℝ × ℝ⁷` -/

def split1x7 (y : Space8) : ℝ × Space7 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.splitCoord 7 y

theorem norm_sq_split1x7 (y : Space8) :
    ‖y‖ ^ 2 = (y 0) ^ 2 + ‖(split1x7 y).2‖ ^ 2 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.norm_sq_splitCoord 7 y

theorem continuous_split1x7 : Continuous split1x7 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.continuous_splitCoord 7

theorem volume_preserving_split1x7 :
    MeasurePreserving split1x7 (volume : Measure Space8)
      ((volume : Measure ℝ).prod (volume : Measure Space7)) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.volume_preserving_splitCoord 7

def householderLinearMap (w : Space8) : Space8 →ₗ[ℝ] Space8 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.householderLinearMap w

theorem householderLinearMap_apply (w v : Space8) :
    householderLinearMap w v = v - ((2 * inner ℝ w v) / ‖w‖ ^ 2) • w :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.householderLinearMap_apply w v

theorem householder_norm (w : Space8) (hw : w ≠ 0) (v : Space8) :
    ‖householderLinearMap w v‖ = ‖v‖ :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.householder_norm w hw v

theorem householder_involutive (w : Space8) (hw : w ≠ 0) :
    Function.Involutive (householderLinearMap w) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.householder_involutive w hw

def householderEquiv (w : Space8) (hw : w ≠ 0) : Space8 ≃ₗᵢ[ℝ] Space8 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.householderEquiv w hw

theorem exists_linearIsometryEquiv_unit_to_e0 {a : Space8} (ha : ‖a‖ = 1) :
    ∃ U : Space8 ≃ₗᵢ[ℝ] Space8, U a = e0 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.exists_linearIsometryEquiv_unit_to_unit ha norm_e0

theorem exists_linearIsometryEquiv_unit_to_unit {a b : Space8} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ∃ U : Space8 ≃ₗᵢ[ℝ] Space8, U a = b :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.exists_linearIsometryEquiv_unit_to_unit ha hb

def b8Ball : Set Space8 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.puncturedUnitBall 8

theorem measurableSet_b8Ball : MeasurableSet b8Ball :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.measurableSet_puncturedUnitBall 8

theorem volume_b8Ball_eq :
    volume b8Ball = volume (Metric.closedBall (0 : Space8) 1) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.volume_puncturedUnitBall_eq (by decide : 1 ≤ 8)

theorem volume_b8Ball_lt_top : volume b8Ball < ⊤ :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.volume_puncturedUnitBall_lt_top 8

theorem volume_b8Ball_toReal_pos : 0 < (volume b8Ball).toReal :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.volume_puncturedUnitBall_toReal_pos (by decide : 1 ≤ 8)

/-! ## Explicit cap and ball volumes -/

/-- Eight-dimensional spherical cap fraction
`capFrac8(c) = (1 / π) * (arccos c - c √(1 - c²) (1 + 2/3 (1 - c²) + 8/15 (1 - c²)²))`. -/
def capFrac8 (c : ℝ) : ℝ :=
  (1 / Real.pi) * (Real.arccos c -
    c * Real.sqrt (1 - c ^ 2) *
      (1 + (2 / 3 : ℝ) * (1 - c ^ 2) + (8 / 15 : ℝ) * (1 - c ^ 2) ^ 2))

/-- Angular parameterization `capTheta8(θ) = capFrac8(cos θ)` on `θ ∈ [0, π]`. -/
def capTheta8 (θ : ℝ) : ℝ :=
  (1 / Real.pi) * (θ -
    Real.sin θ * Real.cos θ *
      (1 + (2 / 3 : ℝ) * (Real.sin θ) ^ 2 + (8 / 15 : ℝ) * (Real.sin θ) ^ 4))

private theorem wallisIntegral_6 : wallisIntegral 6 = 5 * Real.pi / 16 := by
  have h := integral_sin_pow_two_mul 3
  norm_num [Nat.factorial] at h
  unfold wallisIntegral
  rw [h]
  ring

private theorem omega8_eq_sphericalOmega :
    omega8 = TruthMines.Core.Geometry.SphericalRotationalAverage.sphericalOmega 8 := by
  funext x
  rw [omega8_eq_integral]
  unfold TruthMines.Core.Geometry.SphericalRotationalAverage.sphericalOmega
  norm_num [wallisIntegral_6]

private theorem capTheta8_eq_sphericalCapTheta : capTheta8 = sphericalCapTheta 6 := by
  funext θ
  unfold capTheta8 sphericalCapTheta
  rw [wallisIntegral_6, integral_sin_pow_add_two 4 θ, integral_sin_pow_add_two 2 θ, integral_sin_pow_add_two 0 θ]
  norm_num
  ring

theorem hasDerivAt_capTheta8 (θ : ℝ) :
    HasDerivAt capTheta8 ((16 / (5 * Real.pi)) * (Real.sin θ) ^ 6) θ := by
  rw [capTheta8_eq_sphericalCapTheta]
  refine (TruthMines.Core.Geometry.SphericalRotationalAverage.hasDerivAt_sphericalCapTheta 6 θ).congr_deriv ?_
  rw [wallisIntegral_6]
  ring

/-- Antiderivative of `(sin θ)^8` vanishing at `0`. -/
def sinPow8Prim (θ : ℝ) : ℝ :=
  (35 * Real.pi / 128) * capTheta8 θ - (1 / 8 : ℝ) * (Real.sin θ) ^ 7 * Real.cos θ

theorem hasDerivAt_sinPow8Prim (θ : ℝ) :
    HasDerivAt sinPow8Prim ((Real.sin θ) ^ 8) θ := by
  unfold sinPow8Prim
  have h1 := (hasDerivAt_capTheta8 θ).const_mul (35 * Real.pi / 128)
  have hs7 : HasDerivAt (fun t : ℝ => (Real.sin t) ^ 7) (7 * (Real.sin θ) ^ 6 * Real.cos θ) θ := by
    simpa using (Real.hasDerivAt_sin θ).fun_pow 7
  have h2 := ((hs7.const_mul (1 / 8 : ℝ)).mul (Real.hasDerivAt_cos θ))
  refine (h1.sub h2).congr_deriv ?_
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hcs : (Real.cos θ) ^ 2 = 1 - (Real.sin θ) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq θ]
  have hfirst : (35 * Real.pi / 128) * ((16 / (5 * Real.pi)) * (Real.sin θ) ^ 6) =
      (7 / 8 : ℝ) * (Real.sin θ) ^ 6 := by
    field_simp [hpi]; ring
  rw [hfirst]
  calc (7 / 8 : ℝ) * (Real.sin θ) ^ 6 -
        (((1 / 8 : ℝ) * (7 * (Real.sin θ) ^ 6 * Real.cos θ)) * Real.cos θ +
          ((1 / 8 : ℝ) * (Real.sin θ) ^ 7) * (-Real.sin θ))
    _ = (7 / 8 : ℝ) * (Real.sin θ) ^ 6 * (1 - (Real.cos θ) ^ 2) +
          (1 / 8 : ℝ) * (Real.sin θ) ^ 8 := by ring
    _ = (Real.sin θ) ^ 8 := by rw [hcs]; ring

theorem capTheta8_eq_capFrac8_cos {θ : ℝ} (h0 : 0 ≤ θ) (hpi : θ ≤ Real.pi) :
    capTheta8 θ = capFrac8 (Real.cos θ) := by
  unfold capTheta8 capFrac8
  have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi h0 hpi
  have h1c2 : 1 - (Real.cos θ) ^ 2 = (Real.sin θ) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq θ]
  rw [Real.arccos_cos h0 hpi, h1c2, Real.sqrt_sq hsin_nn]
  ring

private theorem capFrac8_eq_sphericalCapFrac {c : ℝ} (hc1 : -1 ≤ c) (hc2 : c ≤ 1) :
    capFrac8 c = sphericalCapFrac 8 c := by
  have h := capTheta8_eq_capFrac8_cos (Real.arccos_nonneg c) (Real.arccos_le_pi c)
  rw [Real.cos_arccos hc1 hc2, capTheta8_eq_sphericalCapTheta] at h
  exact h.symm

theorem capFrac8_nonneg {c : ℝ} (hc1 : -1 ≤ c) (hc2 : c ≤ 1) : 0 ≤ capFrac8 c := by
  rw [capFrac8_eq_sphericalCapFrac hc1 hc2]
  exact TruthMines.Core.Geometry.SphericalRotationalAverage.sphericalCapFrac_nonneg 8

theorem volume_closedBall_8_1 :
    volume (Metric.closedBall (0 : Space8) 1) =
      ENNReal.ofReal (35 * Real.pi / 128) * volume (Metric.ball (0 : Space7) 1) := by
  have h := TruthMines.Core.Geometry.SphericalRotationalAverage.volume_closedBall_succ_succ 6
  have hw : wallisIntegral (6 + 2) = 35 * Real.pi / 128 := by
    rw [TruthMines.Core.Geometry.SphericalRotationalAverage.wallisIntegral_succ_succ, wallisIntegral_6]
    norm_num
    ring
  rw [hw] at h
  exact h

theorem volume_b8_north_cap_eq {c : ℝ} (hc1 : -1 < c) (hc2 : c ≤ 1) :
    volume {y : Space8 | y ∈ b8Ball ∧ c ≤ y 0 / ‖y‖} =
      ENNReal.ofReal (capFrac8 c) * volume b8Ball := by
  rw [capFrac8_eq_sphericalCapFrac hc1.le hc2]
  exact TruthMines.Core.Geometry.SphericalRotationalAverage.volume_puncturedUnitBall_north_cap_eq 6 hc1 hc2

theorem volume_b8_cap_eq (a : Space8) (ha : ‖a‖ = 1) {c : ℝ} (hc1 : -1 < c) (hc2 : c ≤ 1) :
    volume {y : Space8 | y ∈ b8Ball ∧ c ≤ inner ℝ a y / ‖y‖} =
      ENNReal.ofReal (capFrac8 c) * volume b8Ball := by
  rw [capFrac8_eq_sphericalCapFrac hc1.le hc2]
  exact TruthMines.Core.Geometry.SphericalRotationalAverage.volume_puncturedUnitBall_cap_eq (by decide : 2 ≤ 8) a ha hc1 hc2

theorem setIntegral_b8_cos_unit (ξ : Space8) :
    (∫ y in b8Ball, Real.cos (inner ℝ ξ (‖y‖⁻¹ • y))) =
      omega8 ‖ξ‖ * (volume b8Ball).toReal := by
  rw [omega8_eq_sphericalOmega]
  exact TruthMines.Core.Geometry.SphericalRotationalAverage.setIntegral_puncturedUnitBall_cos_unit (by decide : 2 ≤ 8) ξ

/-! ## Isometric planar frame -/

def orthoProjPerp (y z : Space8) : Space8 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.orthoProjPerp y z

def rotDomain : Set (Space8 × Space8) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.rotDomain 8

def rotUnit0 (p : Space8 × Space8) : Space8 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.rotUnitFirst p

def rotUnit1 (p : Space8 × Space8) : Space8 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.rotUnitSecond p

def rot2D (p : Space8 × Space8) (x0 x1 : ℝ) : Space8 :=
  x0 • rotUnit0 p + x1 • rotUnit1 p

theorem measurable_orthoProjPerp : Measurable (fun p : Space8 × Space8 => orthoProjPerp p.1 p.2) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.measurable_orthoProjPerp 8

theorem measurableSet_rotDomain : MeasurableSet rotDomain :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.measurableSet_rotDomain 8

theorem measurable_rot2D (x0 x1 : ℝ) : Measurable (fun p : Space8 × Space8 => rot2D p x0 x1) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.measurable_rot2D 8 x0 x1

theorem volume_rotDomain_lt_top : volume rotDomain < ⊤ :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.volume_rotDomain_lt_top 8

theorem volume_rotDomain_toReal_pos : 0 < (volume rotDomain).toReal :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.volume_rotDomain_toReal_pos (by decide : 2 ≤ 8)

theorem rotUnit_orthonormal {p : Space8 × Space8} (hp : p ∈ rotDomain) :
    ‖rotUnit0 p‖ = 1 ∧ ‖rotUnit1 p‖ = 1 ∧ inner ℝ (rotUnit0 p) (rotUnit1 p) = 0 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.rotUnit_orthonormal hp

theorem norm_rot2D {p : Space8 × Space8} (hp : p ∈ rotDomain) (x0 x1 : ℝ) :
    ‖rot2D p x0 x1‖ = Real.sqrt (x0 ^ 2 + x1 ^ 2) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.norm_rot2D hp x0 x1

theorem dist_rot2D {p : Space8 × Space8} (hp : p ∈ rotDomain) (a0 a1 b0 b1 : ℝ) :
    dist (rot2D p a0 a1) (rot2D p b0 b1) = Real.sqrt ((a0 - b0) ^ 2 + (a1 - b1) ^ 2) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.dist_rot2D hp a0 a1 b0 b1

theorem orthoProjPerp_map (U : Space8 ≃ₗᵢ[ℝ] Space8) (y z : Space8) :
    orthoProjPerp (U y) (U z) = U (orthoProjPerp y z) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.orthoProjPerp_map U y z

theorem rot2D_map (U : Space8 ≃ₗᵢ[ℝ] Space8) (p : Space8 × Space8) (x0 x1 : ℝ) :
    rot2D (U p.1, U p.2) x0 x1 = U (rot2D p x0 x1) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.rot2D_map U p x0 x1

theorem preimage_prod_rotDomain (U : Space8 ≃ₗᵢ[ℝ] Space8) :
    (Prod.map U U) ⁻¹' rotDomain = rotDomain :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.preimage_prod_rotDomain U

theorem setIntegral_rotDomain_cos_inner (ξ : Space8) (x0 x1 : ℝ) :
    (∫ p in rotDomain, Real.cos (inner ℝ ξ (rot2D p x0 x1))) =
      omega8 (‖ξ‖ * Real.sqrt (x0 ^ 2 + x1 ^ 2)) * (volume rotDomain).toReal := by
  rw [omega8_eq_sphericalOmega]
  exact TruthMines.Core.Geometry.SphericalRotationalAverage.setIntegral_rotDomain_cos_inner (by decide : 2 ≤ 8) ξ x0 x1

end

end TruthMines.Results.UnitDistanceDensity8D
