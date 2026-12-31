module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration

/-!
# Linear observations of the standard finite-dimensional Gaussian

The actual Mathlib standard Gaussian has scalar projection variance
equal to the squared length of the observation vector, an almost-surely
nonzero projection in every nonzero direction, independent orthogonal
projections, and the usual regression identity against bounded
measurable functions of a single observation.
-/

@[expose] public section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

noncomputable section

namespace TruthMines.Core.Probability.GaussianProjection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E

/-- The exact scalar law of a linear Gaussian observation. -/
lemma map_inner (u : E) :
    (stdGaussian E).map (fun x => ⟪u, x⟫) = gaussianReal 0 (‖u‖ ^ 2).toNNReal := by
  let L : StrongDual ℝ E := InnerProductSpace.toDual ℝ E u
  change (stdGaussian E).map L = _
  rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian, variance_dual_stdGaussian]
  simp [L]

/-- Nonzero linear observations of the standard Gaussian are nonzero almost surely. -/
lemma ae_inner_ne {u : E} (hu : u ≠ 0) : ∀ᵐ x ∂stdGaussian E, ⟪u, x⟫ ≠ 0 := by
  have h : (‖u‖ ^ 2).toNNReal ≠ 0 :=
    (Real.toNNReal_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr hu))).ne'
  apply (ae_map_iff (μ := stdGaussian E) (f := fun x => ⟪u, x⟫)
    (p := fun t => t ≠ 0) (by fun_prop) (by measurability)).mp
  rw [map_inner]
  exact ae_iff.mpr (gaussianReal_absolutelyContinuous 0 h (by simp))

/-- A unit-direction projection has the scalar standard normal law. -/
lemma map_inner_unit {u : E} (hu : ‖u‖ = 1) :
    (γ).map (fun x => ⟪u, x⟫) = gaussianReal 0 1 := by
  simp [map_inner, hu]

/-- Gaussian linear observations in orthogonal directions are independent. -/
lemma inner_indep {u v : E} (h : ⟪u, v⟫ = 0) :
    IndepFun (fun x => ⟪u, x⟫) (fun x => ⟪v, x⟫) γ := by
  refine HasGaussianLaw.indepFun_of_covariance_eq_zero
    (IsGaussian.hasGaussianLaw_id.map_fun ((innerSL ℝ u).prod (innerSL ℝ v))) ?_
  rw [← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id, covarianceBilin_stdGaussian]
  exact h

/-- Orthogonal projections have the independent product of their two scalar Gaussian laws. -/
lemma map_orthogonal_inner_pair {u v : E} (h : ⟪u, v⟫ = 0) :
    (γ).map (fun x => (⟪u, x⟫, ⟪v, x⟫)) =
      (gaussianReal 0 (‖u‖ ^ 2).toNNReal).prod (gaussianReal 0 (‖v‖ ^ 2).toNNReal) := by
  rw [(inner_indep h).map_prod_eq_prod_map_map (by fun_prop) (by fun_prop),
    map_inner, map_inner]

/-- Orthogonal unit observations are two independent scalar standard normals. -/
lemma map_orthogonal_inner_pair_unit {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (h : ⟪u, v⟫ = 0) :
    (γ).map (fun x => (⟪u, x⟫, ⟪v, x⟫)) = (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  rw [map_orthogonal_inner_pair h, hu, hv, one_pow, Real.toNNReal_one]

/-- Regression against a single linear observation. -/
lemma gaussian_regression (u : E) {v : E} (hv : v ≠ 0) {g : ℝ → ℝ}
    (hg : Measurable g) {K : ℝ} (hb : ∀ t, ‖g t‖ ≤ K) :
    (∫ y, ⟪u, y⟫ * g ⟪v, y⟫ ∂γ) =
      (⟪u, v⟫ / ‖v‖ ^ 2) * ∫ y, ⟪v, y⟫ * g ⟪v, y⟫ ∂γ := by
  let c := ⟪u, v⟫ / ‖v‖ ^ 2
  have hn := (sq_pos_of_pos (norm_pos_iff.mpr hv)).ne'
  have ho : ⟪u - c • v, v⟫ = 0 := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      show c = _ from rfl, div_mul_cancel₀ _ hn, sub_self]
  have hi := (inner_indep ho).comp measurable_id hg
  have H := hi.integral_fun_mul_eq_mul_integral (by fun_prop) (by apply Measurable.aestronglyMeasurable; fun_prop)
  change (∫ y, ⟪u - c • v, y⟫ * g ⟪v, y⟫ ∂γ) =
    (∫ y, ⟪u - c • v, y⟫ ∂γ) * (∫ y, g ⟪v, y⟫ ∂γ) at H
  have hI (a : E) : Integrable (fun y => ⟪a, y⟫ * g ⟪v, y⟫) γ :=
    (IsGaussian.integrable_dual γ (innerSL ℝ a)).mul_bdd
      (by apply Measurable.aestronglyMeasurable; fun_prop) (ae_of_all _ fun _ => hb _)
  have hm : (∫ y, ⟪u - c • v, y⟫ ∂γ) = 0 :=
    integral_strongDual_stdGaussian (innerSL ℝ (u - c • v))
  rw [hm, zero_mul] at H
  simp only [inner_sub_left, real_inner_smul_left, sub_mul, mul_assoc] at H
  rw [integral_sub (hI u) ((hI v).const_mul c), integral_const_mul] at H
  exact sub_eq_zero.mp H

end TruthMines.Core.Probability.GaussianProjection
