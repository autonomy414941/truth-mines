/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Uniform L² tails give convergence of genuine real observables

Weak convergence of probability measures and a uniform second
moment bound imply convergence of every given continuous real
observable, even when it is unbounded. The limit second moment
bound follows from the open-set form of Portmanteau and the
expectations are compared using explicit bounded continuous
truncations.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open MeasureTheory Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

variable {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
  [OpensMeasurableSpace Ω] [HasOuterApproxClosed Ω]

/-- Continuous truncation of a real observable at both endpoints. -/
def clipReal (R x : ℝ) : ℝ := max (-R) (min R x)

theorem clipReal_range {R : ℝ} (hR : 0 ≤ R) (x : ℝ) :
    -R ≤ clipReal R x ∧ clipReal R x ≤ R :=
  ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

theorem clipReal_continuous (R : ℝ) : Continuous (clipReal R) :=
  continuous_const.max (continuous_const.min continuous_id)

theorem clipReal_error {R : ℝ} (hR : 0 < R) (x : ℝ) :
    |x - clipReal R x| ≤ x^2 / R := by
  rw [le_div_iff₀ hR]
  by_cases h₁ : x < -R
  · have h₂ : x ≤ R := by linarith
    rw [clipReal,min_eq_right h₂,max_eq_left h₁.le,abs_of_nonpos (by linarith)]
    nlinarith [mul_nonneg (show 0 ≤ -x-R by linarith) (show 0 ≤ -x by linarith),sq_nonneg R]
  · by_cases h₂ : R < x
    · rw [clipReal,min_eq_left h₂.le,max_eq_right (by linarith),abs_of_nonneg (by linarith)]
      nlinarith [mul_nonneg (sub_nonneg.mpr h₂.le) (show 0 ≤ x by linarith),sq_nonneg R]
    · rw [clipReal,min_eq_right (le_of_not_gt h₂),max_eq_right (le_of_not_gt h₁),sub_self,abs_zero,
        zero_mul]
      exact sq_nonneg _

/-- Bounded continuous truncation of the actual observable. -/
def clipBounded (f : Ω → ℝ) (hf : Continuous f) (R : ℝ) (hR : 0 ≤ R) : Ω →ᵇ ℝ where
  toFun x := clipReal R (f x)
  continuous_toFun := (clipReal_continuous R).comp hf
  map_bounded' := ⟨2*R,fun x y ↦ by
    rw [Real.dist_eq]
    obtain ⟨hx₁,hx₂⟩ := clipReal_range hR (f x)
    obtain ⟨hy₁,hy₂⟩ := clipReal_range hR (f y)
    exact abs_le.mpr ⟨by linarith,by linarith⟩⟩

/-- The genuine weak limit inherits a uniform second moment bound
on any continuous observable. -/
theorem secondMoment_lintegral_limit
    (μn : ℕ → ProbabilityMeasure Ω) (μ : ProbabilityMeasure Ω)
    (hμ : Tendsto μn atTop (𝓝 μ)) (f : Ω → ℝ) (hf : Continuous f)
    (C : NNReal)
    (hC : ∀ n, (∫⁻ x, ENNReal.ofReal (f x^2) ∂(μn n : Measure Ω)) ≤ (C : ℝ≥0∞)) :
    (∫⁻ x, ENNReal.ofReal (f x^2) ∂(μ : Measure Ω)) ≤ (C : ℝ≥0∞) := by
  have hPort := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (μ := (μ : Measure Ω)) (μs := fun n ↦ (μn n : Measure Ω)) (hf.pow 2) (fun x ↦ sq_nonneg (f x))
    (fun G hG ↦ ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ hG)
  exact hPort.trans (Filter.liminf_le_of_frequently_le' (Filter.Eventually.of_forall hC).frequently)

omit [HasOuterApproxClosed Ω] in
/-- A finite second moment yields both the required first moment
integrability and the real second-moment bound. -/
private theorem integrable_of_secondMoment (μ : ProbabilityMeasure Ω)
    (f : Ω → ℝ) (hf : Continuous f) (C : NNReal)
    (hC : (∫⁻ x, ENNReal.ofReal (f x^2) ∂(μ : Measure Ω)) ≤ (C : ℝ≥0∞)) :
    Integrable f (μ : Measure Ω) ∧ Integrable (fun x ↦ f x^2) (μ : Measure Ω) ∧
      (∫ x, f x^2 ∂(μ : Measure Ω)) ≤ (C : ℝ) := by
  have hsq : Integrable (fun x ↦ f x^2) (μ : Measure Ω) := by
    refine ⟨(hf.pow 2).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x ↦ sq_nonneg (f x))]
    exact hC.trans_lt ENNReal.coe_lt_top
  refine ⟨?_,hsq,?_⟩
  · have hbound : Integrable (fun x ↦ 1+f x^2) (μ : Measure Ω) := (integrable_const 1).add hsq
    refine hbound.mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    nlinarith [sq_nonneg (|f x|-1),sq_abs (f x)]
  · rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x ↦ sq_nonneg (f x))
      (hf.pow 2).aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (by simpa using hC)

omit [HasOuterApproxClosed Ω] in
/-- Explicit uniform truncation error for the original integral. -/
theorem integral_clip_error (μ : ProbabilityMeasure Ω) (f : Ω → ℝ) (hf : Continuous f)
    (C : NNReal) (hC : (∫⁻ x, ENNReal.ofReal (f x^2) ∂(μ : Measure Ω)) ≤ (C : ℝ≥0∞))
    (R : ℝ) (hR : 0 < R) :
    |(∫ x, f x ∂(μ : Measure Ω)) - (∫ x, clipReal R (f x) ∂(μ : Measure Ω))| ≤ (C : ℝ)/R := by
  obtain ⟨hfi,hsq,hsqbound⟩ := integrable_of_secondMoment μ f hf C hC
  have hclip : Integrable (fun x ↦ clipReal R (f x)) (μ : Measure Ω) :=
    (clipBounded f hf R hR.le).integrable _
  calc
    _ = ‖∫ x, f x - clipReal R (f x) ∂(μ : Measure Ω)‖ := by
      rw [integral_sub hfi hclip,Real.norm_eq_abs]
    _ ≤ ∫ x, ‖f x - clipReal R (f x)‖ ∂(μ : Measure Ω) := norm_integral_le_integral_norm _
    _ ≤ ∫ x, f x^2/R ∂(μ : Measure Ω) :=
      integral_mono (hfi.sub hclip).norm (hsq.div_const R)
        (fun x ↦ by rw [Real.norm_eq_abs]; exact clipReal_error hR (f x))
    _ = (∫ x, f x^2 ∂(μ : Measure Ω))/R := integral_div _ _
    _ ≤ _ := div_le_div_of_nonneg_right hsqbound hR.le

/-- The uniform L² moment hypothesis makes a continuous observable
integrable in the weak limit and gives convergence of its genuine
integrals. -/
theorem integral_tendsto_of_uniform_secondMoment
    (μn : ℕ → ProbabilityMeasure Ω) (μ : ProbabilityMeasure Ω)
    (hμ : Tendsto μn atTop (𝓝 μ)) (f : Ω → ℝ) (hf : Continuous f)
    (C : NNReal) (hC : ∀ n, (∫⁻ x, ENNReal.ofReal (f x^2) ∂(μn n : Measure Ω)) ≤ (C : ℝ≥0∞)) :
    Integrable f (μ : Measure Ω) ∧
      Tendsto (fun n ↦ ∫ x, f x ∂(μn n : Measure Ω)) atTop
        (𝓝 (∫ x, f x ∂(μ : Measure Ω))) := by
  have hlimC := secondMoment_lintegral_limit μn μ hμ f hf C hC
  refine ⟨(integrable_of_secondMoment μ f hf C hlimC).1,?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  let R : ℝ := 4*((C : ℝ)+1)/ε
  have hR : 0 < R := by unfold R; positivity
  have hsmall : (C : ℝ)/R < ε/4 := by
    rw [div_lt_iff₀ hR]
    unfold R
    field_simp
    linarith
  have hclip := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ)
    (clipBounded f hf R hR.le)
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hclip (ε/2) (by positivity)
  refine ⟨N,fun n hn ↦ ?_⟩
  have h₁ := integral_clip_error (μn n) f hf C (hC n) R hR
  have h₂ := integral_clip_error μ f hf C hlimC R hR
  have h₃ := hN n hn
  change dist (∫ x, clipReal R (f x) ∂(μn n : Measure Ω))
    (∫ x, clipReal R (f x) ∂(μ : Measure Ω)) < ε/2 at h₃
  rw [Real.dist_eq] at h₃ ⊢
  have htri :
      |(∫ x, f x ∂(μn n : Measure Ω)) - (∫ x, f x ∂(μ : Measure Ω))| ≤
        |(∫ x, f x ∂(μn n : Measure Ω)) - (∫ x, clipReal R (f x) ∂(μn n : Measure Ω))| +
        |(∫ x, clipReal R (f x) ∂(μn n : Measure Ω)) - (∫ x, clipReal R (f x) ∂(μ : Measure Ω))| +
        |(∫ x, f x ∂(μ : Measure Ω)) - (∫ x, clipReal R (f x) ∂(μ : Measure Ω))| := by
    have ht := abs_add_le
      ((∫ x, f x ∂(μn n : Measure Ω)) - (∫ x, clipReal R (f x) ∂(μn n : Measure Ω)))
      ((∫ x, clipReal R (f x) ∂(μn n : Measure Ω)) - (∫ x, f x ∂(μ : Measure Ω)))
    have ht' := abs_add_le
      ((∫ x, clipReal R (f x) ∂(μn n : Measure Ω)) - (∫ x, clipReal R (f x) ∂(μ : Measure Ω)))
      ((∫ x, clipReal R (f x) ∂(μ : Measure Ω)) - (∫ x, f x ∂(μ : Measure Ω)))
    rw [abs_sub_comm (∫ x, clipReal R (f x) ∂(μ : Measure Ω))] at ht'
    rw [sub_add_sub_cancel] at ht ht'
    linarith
  linarith

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
