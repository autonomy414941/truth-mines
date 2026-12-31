module

public import TruthMines.Core.Probability.LogConcavity.Variance
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Coercivity and exponential moments of strongly log-concave densities

The strong convexity inequality on a ray, evaluated at its endpoint using
the derivative at zero, gives a quadratic lower bound. Bounded derivatives
of observables then give Gaussian domination of all exponential tilts.
This removes the exponential moment assumption from the variance theorem.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ProbabilityTheory

noncomputable section

namespace TruthMines.Core.Probability.LogConcavity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The supporting quadratic bound for a differentiable strongly convex
potential, without a global boundedness assumption on its derivatives. -/
theorem strongConvexOn_supporting_quad {V : E → ℝ} {ρ : ℝ}
    (hV : StrongConvexOn univ ρ V) (hD : DifferentiableAt ℝ V 0) (x : E) :
    V 0 + fderiv ℝ V 0 x + ρ / 2 * ‖x‖ ^ 2 ≤ V x := by
  have hd0 : HasDerivAt (fun t : ℝ ↦ V (t • x)) (fderiv ℝ V 0 x) 0 := by
    have hl : HasDerivAt (fun t : ℝ ↦ t • x) x 0 := by
      simpa only [one_smul, id_eq] using (hasDerivAt_id (0 : ℝ)).smul_const x
    have hh := HasFDerivAt.comp_hasDerivAt_of_eq (x := (0 : ℝ)) hD.hasFDerivAt hl (zero_smul ℝ x).symm
    exact hh.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hlim : Tendsto (fun t : ℝ ↦ (V (t • x) - V 0) / t) (𝓝[>] 0)
      (𝓝 (fderiv ℝ V 0 x)) := by
    simpa only [zero_add, zero_smul, smul_eq_mul, div_eq_inv_mul] using hd0.tendsto_slope_zero_right
  have hlim2 : Tendsto (fun t : ℝ ↦ V x - V 0 - (1 - t) * (ρ / 2 * ‖x‖ ^ 2))
      (𝓝[>] 0) (𝓝 (V x - V 0 - ρ / 2 * ‖x‖ ^ 2)) := by
    have hc : Continuous (fun t : ℝ ↦ V x - V 0 - (1 - t) * (ρ / 2 * ‖x‖ ^ 2)) := by fun_prop
    simpa only [sub_zero, one_mul] using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  obtain ⟨_, hcv⟩ := hV
  have he : (fun t : ℝ ↦ (V (t • x) - V 0) / t) ≤ᶠ[𝓝[>] (0 : ℝ)]
      (fun t ↦ V x - V 0 - (1 - t) * (ρ / 2 * ‖x‖ ^ 2)) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    have h := hcv (mem_univ (0 : E)) (mem_univ x)
      (a := 1 - t) (b := t) (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
    simp only [smul_zero, zero_add, smul_eq_mul, zero_sub, norm_neg] at h
    apply (div_le_iff₀ ht.1).mpr
    linarith only [h]
  have h := le_of_tendsto_of_tendsto hlim hlim2 he
  linarith

private theorem strongConvex_quadratic_lower {V : E → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hV : StrongConvexOn univ ρ V) (hD : DifferentiableAt ℝ V 0) (x : E) :
    V 0 - ‖fderiv ℝ V 0‖ ^ 2 / ρ + ρ / 4 * ‖x‖ ^ 2 ≤ V x := by
  have h := strongConvexOn_supporting_quad hV hD x
  have hb : - (‖fderiv ℝ V 0‖ * ‖x‖) ≤ fderiv ℝ V 0 x :=
    (neg_le_neg ((fderiv ℝ V 0).le_opNorm x)).trans (neg_abs_le _)
  have hsq : ‖fderiv ℝ V 0‖ * ‖x‖ - ρ / 4 * ‖x‖ ^ 2 ≤ ‖fderiv ℝ V 0‖ ^ 2 / ρ := by
    apply (le_div_iff₀ hρ).mpr
    nlinarith only [sq_nonneg (ρ * ‖x‖ / 2 - ‖fderiv ℝ V 0‖)]
  linarith only [h, hb, hsq]

private theorem tilt_quadratic_bound {V f : E → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hV : StrongConvexOn univ ρ V) (hD : DifferentiableAt ℝ V 0)
    (hf : Differentiable ℝ f) {M : ℝ≥0} (hM : ∀ x, ‖fderiv ℝ f x‖ ≤ M) (u : ℝ) (x : E) :
    u * f x - V x ≤ |u| * |f 0| - V 0 + ‖fderiv ℝ V 0‖ ^ 2 / ρ +
        2 * (|u| * (M : ℝ)) ^ 2 / ρ - ρ / 8 * ‖x‖ ^ 2 := by
  have hF := (convex_univ : Convex ℝ (univ : Set E)).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ ↦ hf y) (fun y _ ↦ hM y) (mem_univ (0 : E)) (mem_univ x)
  simp only [sub_zero, Real.norm_eq_abs] at hF
  have hfabs : |f x| ≤ |f 0| + (M : ℝ) * ‖x‖ := by
    calc
      _ = |(f x - f 0) + f 0| := by rw [sub_add_cancel]
      _ ≤ _ := (abs_add_le _ _).trans (by linarith only [hF])
  have hmul : u * f x ≤ |u| * (|f 0| + (M : ℝ) * ‖x‖) := by
    calc
      _ ≤ |u * f x| := le_abs_self _
      _ = |u| * |f x| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hfabs (abs_nonneg _)
  have hsq : |u| * (M : ℝ) * ‖x‖ - ρ / 8 * ‖x‖ ^ 2 ≤
      2 * (|u| * (M : ℝ)) ^ 2 / ρ := by
    apply (le_div_iff₀ hρ).mpr
    nlinarith only [sq_nonneg (ρ * ‖x‖ / 2 - 2 * (|u| * (M : ℝ)))]
  have hVx := strongConvex_quadratic_lower hρ hV hD x
  linarith only [hmul, hsq, hVx]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem integrable_exp_neg_sq_norm {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : E ↦ Real.exp (-c * ‖x‖ ^ 2)) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (b := (c : ℂ))
    (by simpa using hc) (0 : ℂ) (0 : E)).norm
  simpa only [zero_mul, add_zero, Complex.norm_exp, ← Complex.ofReal_neg, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.ofReal_re] using h

/-- The density of every exponential tilt by a function of bounded derivative
is integrable under a differentiable strongly convex potential. -/
theorem strongConvex_integrable_exp_tilt {V f : E → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hVc : Continuous V) (hV : StrongConvexOn univ ρ V) (hD : DifferentiableAt ℝ V 0)
    (hf : Differentiable ℝ f) {M : ℝ≥0} (hM : ∀ x, ‖fderiv ℝ f x‖ ≤ M) (u : ℝ) :
    Integrable (fun x ↦ Real.exp (u * f x)) (expPotentialMeasure V) := by
  let C := |u| * |f 0| - V 0 + ‖fderiv ℝ V 0‖ ^ 2 / ρ + 2 * (|u| * (M : ℝ)) ^ 2 / ρ
  have hfc := hf.continuous
  have hi : Integrable (fun x ↦ Real.exp (-V x) * Real.exp (u * f x)) := by
    refine ((integrable_exp_neg_sq_norm (E := E) (c := ρ / 8) (by positivity)).const_mul
      (Real.exp C)).mono' (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le),
      ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h := tilt_quadratic_bound hρ hV hD hf hM u x
    dsimp [C]
    linarith
  unfold expPotentialMeasure
  rw [integrable_withDensity_iff_integrable_smul' (by fun_prop)
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul] using hi

/-- The uniform-curvature Brascamp–Lieb/Poincaré inequality for the actual
Boltzmann probability measure, with no separate integrability hypotheses.
A differentiable potential of curvature at least `ρ > 0` and a nonlinear
test of bounded Lipschitz derivative suffice. -/
theorem strongLogConcave_poincare {V f : E → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hVc : Continuous V) (hV : StrongConvexOn univ ρ V) (hD : DifferentiableAt ℝ V 0)
    (hf : Differentiable ℝ f) {K M : ℝ≥0} (hK : LipschitzWith K (fderiv ℝ f))
    (hM : ∀ x, ‖fderiv ℝ f x‖ ≤ M) [IsProbabilityMeasure (expPotentialMeasure V)] :
    Var[f; expPotentialMeasure V] ≤ (∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂expPotentialMeasure V) / ρ :=
  strongLogConcave_variance hVc hρ hV hf hK hM (strongConvex_integrable_exp_tilt hρ hVc hV hD hf hM)

end TruthMines.Core.Probability.LogConcavity
