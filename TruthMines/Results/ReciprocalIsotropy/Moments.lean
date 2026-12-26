module

public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Determination by weighted moments on the unit interval

We use the same moment argument for the bounded variable exp(-height) and
for the squared incidence cosine. Weights can be signed in the zero version.
-/

@[expose] public section

open MeasureTheory Set Real Finset Filter
open scoped Topology

noncomputable section

namespace TruthMines.ReciprocalIsotropy

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} {H D : α → ℝ} {J B : β → ℝ}

/-- The distribution of an observation, weighted by a nonnegative function. -/
def observed (μ : Measure α) (H D : α → ℝ) :=
  (μ.withDensity fun x => ENNReal.ofReal (D x)).map H

lemma observed_integral (hH : Measurable H) (hD : Measurable D) (h₀ : ∀ x, 0 ≤ D x)
    {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ t, f t ∂observed μ H D) = ∫ x, D x * f (H x) ∂μ := by
  rw [observed, integral_map hH.aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hD.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (h₀ _), smul_eq_mul]

lemma observed_integrable (hH : Measurable H) (hD : Measurable D) (h₀ : ∀ x, 0 ≤ D x)
    {f : ℝ → ℝ} (hf : Measurable f) :
    Integrable f (observed μ H D) ↔ Integrable (fun x => D x * f (H x)) μ := by
  rw [observed, integrable_map_measure hf.aestronglyMeasurable hH.aemeasurable,
    integrable_withDensity_iff_integrable_smul' hD.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (h₀ _), smul_eq_mul, Function.comp_apply]

private lemma polynomial_int (hH : Measurable H) (hH' : ∀ᵐ x ∂μ, H x ∈ Set.Icc (0 : ℝ) 1)
    (hi : Integrable D μ) (p : Polynomial ℝ) :
    Integrable (fun x => D x * p.eval (H x)) μ := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    p.continuous.continuousOn
  exact hi.mul_bdd (p.continuous.measurable.comp hH).aestronglyMeasurable
    (hH'.mono fun _ hx => hK _ hx)

private lemma poly_tendsto (hH : Measurable H) (hH' : ∀ᵐ x ∂μ, H x ∈ Set.Icc (0 : ℝ) 1)
    (hi : Integrable D μ) (f : BoundedContinuousFunction ℝ ℝ) (p : ℕ → Polynomial ℝ)
    (hp : ∀ n : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1, |(p n).eval t - f t| < 1 / ((n : ℝ) + 1)) :
    Tendsto (fun n => ∫ x, D x * (p n).eval (H x) ∂μ)
      atTop (𝓝 (∫ x, D x * f (H x) ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => ‖D x‖ * (1 + ‖f‖))
    (fun n => (polynomial_int hH hH' hi _).aestronglyMeasurable)
    (hi.norm.mul_const _) (fun n => hH'.mono fun x hx => ?_) (hH'.mono fun x hx => ?_)
  · rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    refine (norm_le_norm_sub_add _ (f (H x))).trans (add_le_add ?_ (f.norm_coe_le_norm _))
    rw [Real.norm_eq_abs]
    exact (hp n _ hx).le.trans (div_le_one_of_le₀ (by simp) (by positivity))
  · apply tendsto_const_nhds.mul
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg)
      (fun n => by rw [Real.dist_eq]; exact (hp n _ hx).le)
      tendsto_one_div_add_atTop_nhds_zero_nat

theorem observed_eq_of_moments
    (hH : Measurable H) (hH' : ∀ᵐ x ∂μ, H x ∈ Set.Icc (0 : ℝ) 1)
    (hD : Measurable D) (hD₀ : ∀ x, 0 ≤ D x) (hiD : Integrable D μ)
    (hJ : Measurable J) (hJ' : ∀ᵐ x ∂ν, J x ∈ Set.Icc (0 : ℝ) 1)
    (hB : Measurable B) (hB₀ : ∀ x, 0 ≤ B x) (hiB : Integrable B ν)
    (hm : ∀ n : ℕ, (∫ x, D x * H x ^ n ∂μ) = ∫ x, B x * J x ^ n ∂ν) :
    observed μ H D = observed ν J B := by
  have : IsFiniteMeasure (observed μ H D) := by
    have := isFiniteMeasure_withDensity_ofReal hiD.2
    unfold observed; infer_instance
  have : IsFiniteMeasure (observed ν J B) := by
    have := isFiniteMeasure_withDensity_ofReal hiB.2
    unfold observed; infer_instance
  have hpoly (p : Polynomial ℝ) :
      (∫ x, D x * p.eval (H x) ∂μ) = ∫ x, B x * p.eval (J x) ∂ν := by
    induction p using Polynomial.induction_on' with
    | add p q ha hb =>
      simp only [Polynomial.eval_add, mul_add]
      rw [integral_add (polynomial_int hH hH' hiD p) (polynomial_int hH hH' hiD q),
        integral_add (polynomial_int hJ hJ' hiB p) (polynomial_int hJ hJ' hiB q), ha, hb]
    | monomial n a =>
      simp only [Polynomial.eval_monomial, mul_left_comm _ a, integral_const_mul, hm]
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [observed_integral hH hD hD₀ f.continuous.measurable,
    observed_integral hJ hB hB₀ f.continuous.measurable]
  choose p hp using fun n : ℕ => exists_polynomial_near_of_continuousOn 0 1 f
    f.continuous.continuousOn (1 / ((n : ℝ) + 1)) (by positivity)
  have h := poly_tendsto hH hH' hiD f p hp
  simp_rw [hpoly] at h
  exact tendsto_nhds_unique h (poly_tendsto hJ hJ' hiB f p hp)

theorem weighted_zero_of_moments
    (hH : Measurable H) (hH' : ∀ᵐ x ∂μ, H x ∈ Set.Icc (0 : ℝ) 1)
    (hD : Measurable D) (hiD : Integrable D μ)
    (hm : ∀ n : ℕ, (∫ x, D x * H x ^ n ∂μ) = 0)
    {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ x, D x * f (H x) ∂μ) = 0 := by
  by_cases hi : Integrable (fun x => D x * f (H x)) μ
  swap; · exact integral_undef hi
  have ha : Integrable (fun x => |D x| * f (H x)) μ := by
    refine hi.mono (by apply Measurable.aestronglyMeasurable; fun_prop) (ae_of_all _ fun x => ?_)
    simp [norm_mul]
  have hA : Measurable (fun x => |D x|) := by fun_prop
  have hB : Measurable (fun x => |D x| + D x) := by fun_prop
  have h₀ (x) : 0 ≤ |D x| + D x := by linarith [neg_le_abs (D x)]
  have he : observed μ H (fun x => |D x| + D x) = observed μ H (fun x => |D x|) := by
    refine observed_eq_of_moments hH hH' hB h₀ (hiD.abs.add hiD)
      hH hH' hA (fun _ => abs_nonneg _) hiD.abs fun n => ?_
    have hb : ∀ᵐ x ∂μ, ‖H x ^ n‖ ≤ 1 := by
      filter_upwards [hH'] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hx.1 _)]
      exact pow_le_one₀ hx.1 hx.2
    have ht : Measurable (fun x => H x ^ n) := by fun_prop
    simp_rw [add_mul]
    rw [integral_add (hiD.abs.mul_bdd ht.aestronglyMeasurable hb)
      (hiD.mul_bdd ht.aestronglyMeasurable hb), hm, add_zero]
  have hz := congrArg (fun ρ : Measure ℝ => ∫ t, f t ∂ρ) he
  change (∫ t, f t ∂observed μ H (fun x => |D x| + D x)) = ∫ t, f t ∂observed μ H (fun x => |D x|) at hz
  rw [observed_integral hH hB h₀ hf, observed_integral hH hA (fun _ => abs_nonneg _) hf] at hz
  simp_rw [add_mul] at hz
  rw [integral_add ha hi] at hz
  exact add_left_cancel (hz.trans (add_zero _).symm)

end TruthMines.ReciprocalIsotropy
