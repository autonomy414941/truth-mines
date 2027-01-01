module

public import TruthMines.Core.Geometry.SphericalRotationalAverage
public import TruthMines.Results.UnitDistanceDensity6D.Statement
public import TruthMines.Results.UnitDistanceDensity6D.SphericalProfiles

/-!
# Rotational averaging in dimension 6

Specialize the punctured ball and planar frame from the shared spherical kernel.
The Wallis recurrence identifies the explicit cap polynomial with the normalized integral.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.UnitDistanceDensity6D

noncomputable section

open TruthMines.UnitDistanceDensity4D
open MeasureTheory Set Topology TruthMines.Core
open TruthMines.Core.Geometry.SphericalRotationalAverage
  (sphericalCapTheta sphericalCapFrac integral_sin_pow_add_two wallisIntegral)

/-- Five-dimensional Euclidean space `ℝ⁵` for the orthogonal fiber of `ℝ⁶ ≃ ℝ × ℝ⁵`. -/
abbrev Space5 : Type := EuclideanSpace ℝ (Fin 5)

/-- First standard basis vector `(1, 0, 0, 0, 0, 0) ∈ ℝ⁶`. -/
def basisFirst : Space6 := EuclideanSpace.single 0 (1 : ℝ)

/-- Second standard basis vector `(0, 1, 0, 0, 0, 0) ∈ ℝ⁶`. -/
def basisSecond : Space6 := EuclideanSpace.single 1 (1 : ℝ)

@[simp] theorem basisFirst_zero : basisFirst 0 = 1 := by simp [basisFirst]
@[simp] theorem basisFirst_one : basisFirst 1 = 0 := by simp [basisFirst]
@[simp] theorem basisSecond_one : basisSecond 1 = 1 := by simp [basisSecond]

theorem norm_basisFirst : ‖basisFirst‖ = 1 := by
  simp [basisFirst, PiLp.norm_single]

theorem norm_basisSecond : ‖basisSecond‖ = 1 := by
  simp [basisSecond, PiLp.norm_single]

theorem inner_basisFirst (y : Space6) : inner ℝ basisFirst y = y 0 := by
  simp [basisFirst, EuclideanSpace.inner_single_left]

theorem inner_basisSecond (y : Space6) : inner ℝ basisSecond y = y 1 := by
  simp [basisSecond, EuclideanSpace.inner_single_left]

/-- Coordinate negation `y ↦ -y` as a linear isometry equivalence of `ℝ⁶`. -/
def negIsometry6 : Space6 ≃ₗᵢ[ℝ] Space6 :=
  LinearIsometryEquiv.neg ℝ

@[simp] theorem negIsometry6_apply (y : Space6) : negIsometry6 y = -y := rfl

/-! ## Coordinate Splitting `ℝ⁶ ≃ ℝ × ℝ⁵` -/

def splitCoord6 (y : Space6) : ℝ × Space5 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.splitCoord 5 y

theorem norm_sq_splitCoord6 (y : Space6) :
    ‖y‖ ^ 2 = (y 0) ^ 2 + ‖(splitCoord6 y).2‖ ^ 2 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.norm_sq_splitCoord 5 y

theorem continuous_splitCoord6 : Continuous splitCoord6 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.continuous_splitCoord 5

theorem volume_preserving_splitCoord6 :
    MeasurePreserving splitCoord6 (volume : Measure Space6)
      ((volume : Measure ℝ).prod (volume : Measure Space5)) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.volume_preserving_splitCoord 5

def householderLinearMap (w : Space6) : Space6 →ₗ[ℝ] Space6 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.householderLinearMap w

theorem householderLinearMap_apply (w v : Space6) :
    householderLinearMap w v = v - ((2 * inner ℝ w v) / ‖w‖ ^ 2) • w :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.householderLinearMap_apply w v

theorem householder_norm (w : Space6) (hw : w ≠ 0) (v : Space6) :
    ‖householderLinearMap w v‖ = ‖v‖ :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.householder_norm w hw v

theorem householder_involutive (w : Space6) (hw : w ≠ 0) :
    Function.Involutive (householderLinearMap w) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.householder_involutive w hw

def householderEquiv (w : Space6) (hw : w ≠ 0) : Space6 ≃ₗᵢ[ℝ] Space6 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.householderEquiv w hw

theorem exists_linearIsometryEquiv_unit_to_basisFirst {a : Space6} (ha : ‖a‖ = 1) :
    ∃ U : Space6 ≃ₗᵢ[ℝ] Space6, U a = basisFirst :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.exists_linearIsometryEquiv_unit_to_unit ha norm_basisFirst

theorem exists_linearIsometryEquiv_unit_to_unit {a b : Space6} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ∃ U : Space6 ≃ₗᵢ[ℝ] Space6, U a = b :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.exists_linearIsometryEquiv_unit_to_unit ha hb

def b6Ball : Set Space6 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.puncturedUnitBall 6

theorem measurableSet_b6Ball : MeasurableSet b6Ball :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.measurableSet_puncturedUnitBall 6

theorem volume_b6Ball_eq :
    volume b6Ball = volume (Metric.closedBall (0 : Space6) 1) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.volume_puncturedUnitBall_eq (by decide : 1 ≤ 6)

theorem volume_b6Ball_lt_top : volume b6Ball < ⊤ :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.volume_puncturedUnitBall_lt_top 6

theorem volume_b6Ball_toReal_pos : 0 < (volume b6Ball).toReal :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.volume_puncturedUnitBall_toReal_pos (by decide : 1 ≤ 6)

/-! ## Explicit cap and ball volumes -/

/-- Six-dimensional spherical cap fraction
`capFrac6(c) = (1 / π) * (arccos c - c √(1 - c²) (1 + 2/3 (1 - c²)))`. -/
def capFrac6 (c : ℝ) : ℝ :=
  (1 / Real.pi) * (Real.arccos c -
    c * Real.sqrt (1 - c ^ 2) * (1 + (2 / 3 : ℝ) * (1 - c ^ 2)))

/-- Angular parameterization `capTheta6(θ) = capFrac6(cos θ)` on `θ ∈ [0, π]`. -/
def capTheta6 (θ : ℝ) : ℝ :=
  (1 / Real.pi) * (θ -
    Real.sin θ * Real.cos θ * (1 + (2 / 3 : ℝ) * (Real.sin θ) ^ 2))

private theorem wallisIntegral_4 : wallisIntegral 4 = 3 * Real.pi / 8 := by
  have h := integral_sin_pow_two_mul 2
  norm_num [Nat.factorial] at h
  unfold wallisIntegral
  rw [h]
  ring

private theorem omega6_eq_sphericalOmega :
    omega6 = TruthMines.Core.Geometry.SphericalRotationalAverage.sphericalOmega 6 := by
  funext x
  rw [omega6_eq_integral]
  unfold TruthMines.Core.Geometry.SphericalRotationalAverage.sphericalOmega
  norm_num [wallisIntegral_4]

private theorem capTheta6_eq_sphericalCapTheta : capTheta6 = sphericalCapTheta 4 := by
  funext θ
  unfold capTheta6 sphericalCapTheta
  rw [wallisIntegral_4, integral_sin_pow_add_two 2 θ, integral_sin_pow_add_two 0 θ]
  norm_num
  ring

theorem hasDerivAt_capTheta6 (θ : ℝ) :
    HasDerivAt capTheta6 ((8 / (3 * Real.pi)) * (Real.sin θ) ^ 4) θ := by
  rw [capTheta6_eq_sphericalCapTheta]
  refine (TruthMines.Core.Geometry.SphericalRotationalAverage.hasDerivAt_sphericalCapTheta 4 θ).congr_deriv ?_
  rw [wallisIntegral_4]
  ring

/-- Antiderivative of `(sin θ)^6` vanishing at `0`. -/
def sinPow6Prim (θ : ℝ) : ℝ :=
  (5 * Real.pi / 16) * capTheta6 θ - (1 / 6 : ℝ) * (Real.sin θ) ^ 5 * Real.cos θ

theorem hasDerivAt_sinPow6Prim (θ : ℝ) :
    HasDerivAt sinPow6Prim ((Real.sin θ) ^ 6) θ := by
  unfold sinPow6Prim
  have h1 := (hasDerivAt_capTheta6 θ).const_mul (5 * Real.pi / 16)
  have hs5 : HasDerivAt (fun t : ℝ => (Real.sin t) ^ 5) (5 * (Real.sin θ) ^ 4 * Real.cos θ) θ := by
    simpa using (Real.hasDerivAt_sin θ).fun_pow 5
  have h2 := ((hs5.const_mul (1 / 6 : ℝ)).mul (Real.hasDerivAt_cos θ))
  refine (h1.sub h2).congr_deriv ?_
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hcs : (Real.cos θ) ^ 2 = 1 - (Real.sin θ) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq θ]
  have hfirst : (5 * Real.pi / 16) * ((8 / (3 * Real.pi)) * (Real.sin θ) ^ 4) =
      (5 / 6 : ℝ) * (Real.sin θ) ^ 4 := by
    field_simp [hpi]; ring
  rw [hfirst]
  calc (5 / 6 : ℝ) * (Real.sin θ) ^ 4 -
        (((1 / 6 : ℝ) * (5 * (Real.sin θ) ^ 4 * Real.cos θ)) * Real.cos θ +
          ((1 / 6 : ℝ) * (Real.sin θ) ^ 5) * (-Real.sin θ))
    _ = (5 / 6 : ℝ) * (Real.sin θ) ^ 4 * (1 - (Real.cos θ) ^ 2) +
          (1 / 6 : ℝ) * (Real.sin θ) ^ 6 := by ring
    _ = (Real.sin θ) ^ 6 := by rw [hcs]; ring

theorem capTheta6_eq_capFrac6_cos {θ : ℝ} (h0 : 0 ≤ θ) (hpi : θ ≤ Real.pi) :
    capTheta6 θ = capFrac6 (Real.cos θ) := by
  unfold capTheta6 capFrac6
  have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi h0 hpi
  have h1c2 : 1 - (Real.cos θ) ^ 2 = (Real.sin θ) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq θ]
  rw [Real.arccos_cos h0 hpi, h1c2, Real.sqrt_sq hsin_nn]
  ring

private theorem capFrac6_eq_sphericalCapFrac {c : ℝ} (hc1 : -1 ≤ c) (hc2 : c ≤ 1) :
    capFrac6 c = sphericalCapFrac 6 c := by
  have h := capTheta6_eq_capFrac6_cos (Real.arccos_nonneg c) (Real.arccos_le_pi c)
  rw [Real.cos_arccos hc1 hc2, capTheta6_eq_sphericalCapTheta] at h
  exact h.symm

theorem capFrac6_nonneg {c : ℝ} (hc1 : -1 ≤ c) (hc2 : c ≤ 1) : 0 ≤ capFrac6 c := by
  rw [capFrac6_eq_sphericalCapFrac hc1 hc2]
  exact TruthMines.Core.Geometry.SphericalRotationalAverage.sphericalCapFrac_nonneg 6

theorem volume_closedBall_6_1 :
    volume (Metric.closedBall (0 : Space6) 1) =
      ENNReal.ofReal (5 * Real.pi / 16) * volume (Metric.ball (0 : Space5) 1) := by
  have h := TruthMines.Core.Geometry.SphericalRotationalAverage.volume_closedBall_succ_succ 4
  have hw : wallisIntegral (4 + 2) = 5 * Real.pi / 16 := by
    rw [TruthMines.Core.Geometry.SphericalRotationalAverage.wallisIntegral_succ_succ, wallisIntegral_4]
    norm_num
    ring
  rw [hw] at h
  exact h

theorem volume_b6_north_cap_eq {c : ℝ} (hc1 : -1 < c) (hc2 : c ≤ 1) :
    volume {y : Space6 | y ∈ b6Ball ∧ c ≤ y 0 / ‖y‖} =
      ENNReal.ofReal (capFrac6 c) * volume b6Ball := by
  rw [capFrac6_eq_sphericalCapFrac hc1.le hc2]
  exact TruthMines.Core.Geometry.SphericalRotationalAverage.volume_puncturedUnitBall_north_cap_eq 4 hc1 hc2

theorem volume_b6_cap_eq (a : Space6) (ha : ‖a‖ = 1) {c : ℝ} (hc1 : -1 < c) (hc2 : c ≤ 1) :
    volume {y : Space6 | y ∈ b6Ball ∧ c ≤ inner ℝ a y / ‖y‖} =
      ENNReal.ofReal (capFrac6 c) * volume b6Ball := by
  rw [capFrac6_eq_sphericalCapFrac hc1.le hc2]
  exact TruthMines.Core.Geometry.SphericalRotationalAverage.volume_puncturedUnitBall_cap_eq (by decide : 2 ≤ 6) a ha hc1 hc2

theorem setIntegral_b6_cos_unit (ξ : Space6) :
    (∫ y in b6Ball, Real.cos (inner ℝ ξ (‖y‖⁻¹ • y))) =
      omega6 ‖ξ‖ * (volume b6Ball).toReal := by
  rw [omega6_eq_sphericalOmega]
  exact TruthMines.Core.Geometry.SphericalRotationalAverage.setIntegral_puncturedUnitBall_cos_unit (by decide : 2 ≤ 6) ξ

/-! ## Isometric planar frame -/

def orthoProjPerp (y z : Space6) : Space6 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.orthoProjPerp y z

def rotDomain : Set (Space6 × Space6) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.rotDomain 6

def rotUnitFirst (p : Space6 × Space6) : Space6 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.rotUnitFirst p

def rotUnitSecond (p : Space6 × Space6) : Space6 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.rotUnitSecond p

def rot2D (p : Space6 × Space6) (x0 x1 : ℝ) : Space6 :=
  x0 • rotUnitFirst p + x1 • rotUnitSecond p

theorem measurable_orthoProjPerp : Measurable (fun p : Space6 × Space6 => orthoProjPerp p.1 p.2) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.measurable_orthoProjPerp 6

theorem measurableSet_rotDomain : MeasurableSet rotDomain :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.measurableSet_rotDomain 6

theorem measurable_rot2D (x0 x1 : ℝ) : Measurable (fun p : Space6 × Space6 => rot2D p x0 x1) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.measurable_rot2D 6 x0 x1

theorem volume_rotDomain_lt_top : volume rotDomain < ⊤ :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.volume_rotDomain_lt_top 6

theorem volume_rotDomain_toReal_pos : 0 < (volume rotDomain).toReal :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.volume_rotDomain_toReal_pos (by decide : 2 ≤ 6)

theorem rotUnit_orthonormal {p : Space6 × Space6} (hp : p ∈ rotDomain) :
    ‖rotUnitFirst p‖ = 1 ∧ ‖rotUnitSecond p‖ = 1 ∧ inner ℝ (rotUnitFirst p) (rotUnitSecond p) = 0 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.rotUnit_orthonormal hp

theorem norm_rot2D {p : Space6 × Space6} (hp : p ∈ rotDomain) (x0 x1 : ℝ) :
    ‖rot2D p x0 x1‖ = Real.sqrt (x0 ^ 2 + x1 ^ 2) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.norm_rot2D hp x0 x1

theorem dist_rot2D {p : Space6 × Space6} (hp : p ∈ rotDomain) (a0 a1 b0 b1 : ℝ) :
    dist (rot2D p a0 a1) (rot2D p b0 b1) = Real.sqrt ((a0 - b0) ^ 2 + (a1 - b1) ^ 2) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.dist_rot2D hp a0 a1 b0 b1

theorem orthoProjPerp_map (U : Space6 ≃ₗᵢ[ℝ] Space6) (y z : Space6) :
    orthoProjPerp (U y) (U z) = U (orthoProjPerp y z) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.orthoProjPerp_map U y z

theorem rot2D_map (U : Space6 ≃ₗᵢ[ℝ] Space6) (p : Space6 × Space6) (x0 x1 : ℝ) :
    rot2D (U p.1, U p.2) x0 x1 = U (rot2D p x0 x1) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.rot2D_map U p x0 x1

theorem preimage_prod_rotDomain (U : Space6 ≃ₗᵢ[ℝ] Space6) :
    (Prod.map U U) ⁻¹' rotDomain = rotDomain :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.preimage_prod_rotDomain U

theorem setIntegral_rotDomain_cos_inner (ξ : Space6) (x0 x1 : ℝ) :
    (∫ p in rotDomain, Real.cos (inner ℝ ξ (rot2D p x0 x1))) =
      omega6 (‖ξ‖ * Real.sqrt (x0 ^ 2 + x1 ^ 2)) * (volume rotDomain).toReal := by
  rw [omega6_eq_sphericalOmega]
  exact TruthMines.Core.Geometry.SphericalRotationalAverage.setIntegral_rotDomain_cos_inner (by decide : 2 ≤ 6) ξ x0 x1

end

end TruthMines.UnitDistanceDensity6D
