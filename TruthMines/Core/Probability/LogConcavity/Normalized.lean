module

public import TruthMines.Core.Probability.LogConcavity.Hessian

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

/-- The normalized Boltzmann law, represented by adding the logarithm of
the actual normalizing integral to the potential. -/
def normalizedExpPotentialMeasure (V : E → ℝ) : Measure E :=
  expPotentialMeasure (fun x ↦ V x + Real.log (∫ y, Real.exp (-V y)))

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

/-- The density constructed from any continuous integrable exponential
potential is normalized exactly, with no choice of auxiliary measure. -/
theorem normalizedExpPotentialMeasure_isProbabilityMeasure {V : E → ℝ}
    (hVc : Continuous V) (hi : Integrable (fun x ↦ Real.exp (-V x))) :
    IsProbabilityMeasure (normalizedExpPotentialMeasure V) := by
  let Z := ∫ x, Real.exp (-V x)
  have hZ : 0 < Z :=
    integral_pos_of_integrable_nonneg_nonzero (Real.continuous_exp.comp hVc.neg) hi
      (fun x ↦ (Real.exp_pos _).le) (Real.exp_pos (-V 0)).ne'
  have he (x : E) : Real.exp (-(V x + Real.log Z)) = Real.exp (-V x) / Z := by
    rw [neg_add, Real.exp_add, Real.exp_neg (Real.log Z), Real.exp_log hZ, div_eq_mul_inv]
  constructor
  unfold normalizedExpPotentialMeasure expPotentialMeasure
  change (volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-(V x + Real.log Z))))) univ = 1
  rw [withDensity_apply _ MeasurableSet.univ]
  simp only [setLIntegral_univ, he]
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.div_const Z)
    (Eventually.of_forall fun x ↦ div_nonneg (Real.exp_pos _).le hZ.le), integral_div]
  change ENNReal.ofReal (Z / Z) = 1
  rw [div_self hZ.ne', ENNReal.ofReal_one]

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
    Var[f; normalizedExpPotentialMeasure V] ≤
      (∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂normalizedExpPotentialMeasure V) / ρ := by
  let W (x : E) := V x + Real.log (∫ y, Real.exp (-V y))
  have hW : ContDiff ℝ 2 W := hV.add contDiff_const
  have hWD : fderiv ℝ W = fderiv ℝ V :=
    funext fun x ↦ ((hV.differentiable (by norm_num) x).hasFDerivAt.add_const _).fderiv
  have hWH (x v : E) : ρ * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ W) x v v := by rw [hWD]; exact hH x v
  have : IsProbabilityMeasure (expPotentialMeasure W) :=
    normalizedExpPotentialMeasure_isProbabilityMeasure hV.continuous
      (strongConvex_integrable_density hρ hV.continuous (strongConvexOn_of_hessian_lower hV hH)
        (hV.differentiable (by norm_num) 0))
  exact brascampLieb_uniform hρ hW hWH hf hK hM

end TruthMines.Core.Probability.LogConcavity
