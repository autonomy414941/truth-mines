/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Sharp covariance comparison from the actual Laplace domination

The two-sided exponential bound implies integrability of the square
and the sharp factor-one scalar second-moment bound. No
differentiation under a noncompact integral is required: the exact
hyperbolic-cosine inequality and a quantitative exponential
remainder give the bound by arbitrarily small positive Laplace tests.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open MeasureTheory Filter

private theorem exp_add_exp_neg_ge (x : ℝ) :
    2+x^2 ≤ Real.exp x+Real.exp (-x) := by
  have hsq : (x/2)^2 ≤ Real.sinh (x/2)^2 := by
    by_cases h : 0 ≤ x/2
    · exact (sq_le_sq₀ h (Real.sinh_nonneg_iff.mpr h)).mpr
        (Real.self_le_sinh_iff.mpr h)
    · have h' : x/2 ≤ 0 := le_of_not_ge h
      have h₁ := Real.sinh_le_self_iff.mpr h'
      have h₂ := Real.sinh_nonpos_iff.mpr h'
      nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (show 0 ≤ -(x/2)-Real.sinh (x/2) by linarith)]
  have h := Real.cosh_two_mul (x/2)
  rw [show (2:ℝ)*(x/2)=x by ring,Real.cosh_eq] at h
  nlinarith [Real.cosh_sq_sub_sinh_sq (x/2)]

/-- Uniform Laplace domination for all real scalar tests implies the
sharp second-moment comparison under the genuine probability
measure. -/
theorem subGaussian_secondMoment
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (hX : AEStronglyMeasurable X μ) (V : ℝ) (hV : 0 ≤ V)
    (hint : ∀ t : ℝ, Integrable (fun x ↦ Real.exp (t*X x)) μ)
    (hmgf : ∀ t : ℝ, (∫ x, Real.exp (t*X x) ∂μ) ≤ Real.exp (V*t^2/2)) :
    Integrable (fun x ↦ X x^2) μ ∧ (∫ x, X x^2 ∂μ) ≤ V := by
  have hp := (hint 1).add (hint (-1))
  have hsq : Integrable (fun x ↦ X x^2) μ := by
    refine hp.mono' (hX.pow 2) (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    change X x^2 ≤ Real.exp (1*X x)+Real.exp (-1*X x)
    rw [one_mul,neg_one_mul]
    have h := exp_add_exp_neg_ge (X x)
    linarith
  refine ⟨hsq,?_⟩
  let Q := ∫ x, X x^2 ∂μ
  have hbound (t : ℝ) : t^2*Q ≤ 2*Real.exp (V*t^2/2)-2 := by
    have hi : Integrable (fun x ↦ 2+t^2*X x^2) μ :=
      (integrable_const 2).add (hsq.const_mul _)
    have hj : Integrable (fun x ↦ Real.exp (t*X x)+Real.exp (-t*X x)) μ :=
      (hint t).add (hint (-t))
    have h := integral_mono hi hj fun x ↦ by
      simpa only [mul_pow,neg_mul] using exp_add_exp_neg_ge (t*X x)
    rw [integral_add (integrable_const 2) (hsq.const_mul _),integral_const,
      integral_const_mul,integral_add (hint t) (hint (-t))] at h
    simp only [measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at h
    have h₁ := hmgf t
    have h₂ := hmgf (-t)
    rw [neg_sq] at h₂
    change t^2*(∫ x, X x^2 ∂μ) ≤ _
    linarith
  by_cases h0 : V=0
  · have h := hbound 1
    rw [h0] at h ⊢
    simpa [Q] using h
  have hVp : 0 < V := lt_of_le_of_ne hV (Ne.symm h0)
  change Q ≤ V
  by_contra! hQV
  let ε := Q-V
  have hε : 0 < ε := sub_pos.mpr hQV
  let s : ℝ := min 1 (ε/(2*V))
  have hs : 0 < s := lt_min (by norm_num) (div_pos hε (by positivity))
  have hs1 : s ≤ 1 := min_le_left _ _
  have hsε : s ≤ ε/(2*V) := min_le_right _ _
  let t := Real.sqrt (2*s/V)
  have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have ht2 : t^2=2*s/V := Real.sq_sqrt (by positivity)
  have he : V*t^2/2=s := by rw [ht2]; field_simp
  have hTaylor := Real.abs_exp_sub_one_sub_id_le (x := s) (by rwa [abs_of_pos hs])
  have hExp : Real.exp s ≤ 1+s+s^2 := by
    linarith [(le_abs_self (Real.exp s-1-s)).trans hTaylor]
  have h := hbound t
  rw [he] at h
  have h' : t^2*Q ≤ t^2*(V+s*V) := by
    have htR : t^2*(V+s*V)=2*s+2*s^2 := by
      rw [ht2]
      field_simp
    rw [htR]
    linarith
  have hle := le_of_mul_le_mul_left h' (sq_pos_of_pos ht)
  have hh := (le_div_iff₀ (by positivity : 0 < 2*V)).mp hsε
  dsimp [ε] at hh
  linarith

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
