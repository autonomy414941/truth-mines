module

public import TruthMines.Core.Probability.LogConcavity.Hessian
public import Mathlib.MeasureTheory.Measure.Tilted

/-!
# Normalized strongly log-concave Boltzmann laws

The normalizing constant is the actual Lebesgue integral, proved finite
and positive from the curvature bound. The variance theorem therefore
requires neither a probability-normalization premise nor an assumed
integrability conclusion.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped ProbabilityTheory NNReal

noncomputable section

namespace TruthMines.Core.Probability.LogConcavity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Strong convexity makes the Boltzmann normalizing integral finite. -/
theorem strongConvex_integrable_density {V : E → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hVc : Continuous V) (hV : StrongConvexOn univ ρ V) (hD : DifferentiableAt ℝ V 0) :
    Integrable (fun x ↦ Real.exp (-V x)) := by
  have hi := strongConvex_integrable_exp_tilt hρ hVc hV hD (f := fun _ : E ↦ (0 : ℝ))
    (differentiable_const _) (M := 0) (fun x ↦ by simp) 0
  have hi' : Integrable (fun _ : E ↦ (1 : ℝ)) (expPotentialMeasure V) := by simpa using hi
  unfold expPotentialMeasure at hi'
  rw [integrable_withDensity_iff_integrable_smul' (by fun_prop)
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hi'
  simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_one] using hi'

/-- The canonical Mathlib exponential tilt equals a shifted unnormalized
Boltzmann potential whenever the partition integral is finite. -/
theorem tilted_eq_expPotentialMeasure_shift {V : E → ℝ}
    (hi : Integrable (fun x ↦ Real.exp (-V x))) :
    (volume : Measure E).tilted (fun x ↦ -V x) =
      expPotentialMeasure (fun x ↦ V x + Real.log (∫ y, Real.exp (-V y))) := by
  let Z := ∫ x, Real.exp (-V x)
  have hZ : 0 < Z := integral_exp_pos hi
  unfold Measure.tilted expPotentialMeasure
  congr 1
  funext x
  change ENNReal.ofReal (Real.exp (-V x) / Z) =
    ENNReal.ofReal (Real.exp (-(V x + Real.log Z)))
  rw [neg_add, Real.exp_add, Real.exp_neg (Real.log Z), Real.exp_log hZ, div_eq_mul_inv]

/-- The constant-curvature Brascamp–Lieb variance bound for a genuinely
normalized Boltzmann law. The potential and test are twice continuously
differentiable, the potential Hessian is bounded below by `ρ > 0`, and
the test has bounded first and second derivatives. No analytic moment
or measure-normalization hypothesis is left to the consumer. -/
theorem brascampLieb_uniform_normalized {V f : E → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hV : ContDiff ℝ 2 V)
    (hH : ∀ x v : E, ρ * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ V) x v v)
    (hf : ContDiff ℝ 2 f) {K M : ℝ≥0}
    (hK : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ K) (hM : ∀ x, ‖fderiv ℝ f x‖ ≤ M) :
    Var[f; (volume : Measure E).tilted (fun x ↦ -V x)] ≤
      (∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂((volume : Measure E).tilted (fun x ↦ -V x))) / ρ := by
  let W (x : E) := V x + Real.log (∫ y, Real.exp (-V y))
  have hW : ContDiff ℝ 2 W := hV.add contDiff_const
  have hWD : fderiv ℝ W = fderiv ℝ V :=
    funext fun x ↦ ((hV.differentiable (by norm_num) x).hasFDerivAt.add_const _).fderiv
  have hWH (x v : E) : ρ * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ W) x v v := by rw [hWD]; exact hH x v
  have hi := strongConvex_integrable_density hρ hV.continuous
    (strongConvexOn_of_hessian_lower hV hH) (hV.differentiable (by norm_num) 0)
  have he : (volume : Measure E).tilted (fun x ↦ -V x) = expPotentialMeasure W :=
    tilted_eq_expPotentialMeasure_shift hi
  have : IsProbabilityMeasure (expPotentialMeasure W) := by
    rw [← he]
    exact isProbabilityMeasure_tilted hi
  rw [he]
  exact brascampLieb_uniform hρ hW hWH hf hK hM

end TruthMines.Core.Probability.LogConcavity
