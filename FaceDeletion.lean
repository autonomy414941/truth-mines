module
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-!
# Exponential moments by deleting only the marked faces

μ is the retained law times Haar on the removed links. The trial
density exp(-T) is normalised. Only its mean cost is charged. All
terms common to the two sectors have already been absorbed into μ.
-/
@[expose] public section
namespace FaceDeletion
open MeasureTheory Real
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem lower {T A : Ω → ℝ} {d : ℝ}
    (ht : Integrable (fun x => exp (-T x)) μ)
    (ha : Integrable (fun x => exp (-A x)) μ)
    (hf : Integrable (fun x => exp (-T x) * (A x - T x)) μ)
    (hn : (∫ x, exp (-T x) ∂μ) = 1)
    (hc : (∫ x, exp (-T x) * (A x - T x) ∂μ) ≤ d) :
    1 ≤ exp d * ∫ x, exp (-A x) ∂μ := by
  have h : (∫ x, (1+d)*exp (-T x) - exp (-T x)*(A x - T x) ∂μ) ≤
      ∫ x, exp d * exp (-A x) ∂μ := by
    apply integral_mono ((ht.const_mul _).sub hf) (ha.const_mul _)
    intro x
    change (1+d)*exp (-T x) - exp (-T x)*(A x-T x) ≤ exp d*exp (-A x)
    have aux := mul_le_mul_of_nonneg_left (add_one_le_exp (d-A x+T x)) (exp_pos (-T x)).le
    rw [← exp_add, show -T x+(d-A x+T x)= d + -A x by ring, exp_add] at aux
    linarith
  rw [integral_sub (ht.const_mul _) hf, integral_const_mul, integral_const_mul, hn] at h
  linarith

theorem charge {T A Q : Ω → ℝ} {d e : ℝ}
    (ht : Integrable (fun x => exp (-T x)) μ)
    (ha : Integrable (fun x => exp (-A x)) μ)
    (hf : Integrable (fun x => exp (-T x) * (A x - T x)) μ)
    (hq : Integrable (fun x => exp (Q x - A x)) μ)
    (hn : (∫ x, exp (-T x) ∂μ) = 1)
    (hc : (∫ x, exp (-T x) * (A x - T x) ∂μ) ≤ d)
    (he : ∀ x, Q x - A x ≤ e) :
    (∫ x, exp (Q x - A x) ∂μ) ≤ exp (d+e) * ∫ x, exp (-A x) ∂μ := by
  calc
    _ ≤ ∫ _ : Ω, exp e ∂μ :=
      integral_mono hq (integrable_const _) (fun x => exp_le_exp.mpr (he x))
    _ = exp e * 1 := by simp
    _ ≤ exp e * (exp d * ∫ x, exp (-A x) ∂μ) :=
      mul_le_mul_of_nonneg_left (lower ht ha hf hn hc) (exp_pos _).le
    _ = _ := by rw [exp_add]; ring

omit [IsProbabilityMeasure μ] in
theorem tail {A Q : Ω → ℝ} {d r : ℝ} {E : Set Ω}
    (ha : Integrable (fun x => exp (-A x)) μ)
    (hq : Integrable (fun x => exp (Q x - A x)) μ)
    (hh : (∫ x, exp (Q x-A x) ∂μ) ≤ exp d * ∫ x, exp (-A x) ∂μ)
    (hm : MeasurableSet E) (he : ∀ x ∈ E, r ≤ Q x) :
    (∫ x in E, exp (-A x) ∂μ) ≤ exp (d-r) * ∫ x, exp (-A x) ∂μ := by
  calc
    _ ≤ ∫ x in E, exp (-r) * exp (Q x-A x) ∂μ := by
      apply integral_mono_ae ha.integrableOn ((hq.const_mul _).integrableOn)
      filter_upwards [ae_restrict_mem (μ := μ) hm] with x hx
      rw [← exp_add, exp_le_exp]
      linarith [he x hx]
    _ ≤ ∫ x, exp (-r) * exp (Q x-A x) ∂μ :=
      setIntegral_le_integral (hq.const_mul _) (Filter.Eventually.of_forall fun _ =>
        mul_nonneg (exp_pos _).le (exp_pos _).le)
    _ ≤ exp (-r) * (exp d * ∫ x, exp (-A x) ∂μ) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hh (exp_pos _).le
    _ = _ := by rw [sub_eq_add_neg, exp_add]; ring

end FaceDeletion

