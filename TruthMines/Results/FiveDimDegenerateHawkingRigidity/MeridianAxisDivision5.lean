/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Analysis.ParametricIntervalIntegral
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.CollingCalibration5
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public noncomputable section

open Filter Finset Function Matrix Metric Real Set
open scoped ContDiff Real Topology

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity

lemma contDiff_deriv_top {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ→E} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (deriv f) := by
  have he : deriv f=fun t => fderiv ℝ f t 1 := funext fun _ => rfl
  rw [he]
  exact (hf.fderiv_right (m:=(⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const

/-- Smooth signed radial quotient at an axis, with the value at zero
given by the first derivative rather than by totalized division. -/
def axisQuotient (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..1, deriv f (t*x)

lemma axisQuotient_smooth {f : ℝ→ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (axisQuotient f) := by
  rw [←contDiffOn_univ]
  have hd : ContDiff ℝ (⊤ : ℕ∞) (deriv f) := contDiff_deriv_top hf
  exact TruthMines.Core.Analysis.contDiffOn_intervalIntegral_finiteDim isOpen_univ zero_le_one
    (ε_s:=1) (by norm_num) (hd.comp (contDiff_snd.mul contDiff_fst)).contDiffOn

lemma axisQuotient_mul {f : ℝ→ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x : ℝ) :
    x*axisQuotient f x=f x-f 0 := by
  have hd (t : ℝ) :
      HasDerivAt (fun t => f (t*x)) (x*deriv f (t*x)) t := by
    have h := ((hf.differentiable (by simp) (t*x)).hasDerivAt).comp t
      ((hasDerivAt_id t).mul_const x)
    simpa [Function.comp_def,mul_comm] using h
  have hc : Continuous (fun t => x*deriv f (t*x)) :=
    continuous_const.mul ((contDiff_deriv_top hf).continuous.comp (continuous_id.mul continuous_const))
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hd t) (hc.intervalIntegrable (0:ℝ) 1)
  rw [intervalIntegral.integral_const_mul,one_mul,zero_mul] at ht
  exact ht

@[simp] lemma axisQuotient_zero (f : ℝ→ℝ) : axisQuotient f 0=deriv f 0 := by
  simp [axisQuotient]

lemma axisQuotient_even_of_odd {f : ℝ→ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (ho : ∀ t, f (-t)=-f t) : ∀ t,axisQuotient f (-t)=axisQuotient f t := by
  have h0 : f 0=0 := by have h := ho 0; simp at h; linarith
  intro t
  by_cases ht : t=0
  · simp [ht]
  · have h₁ := axisQuotient_mul hf (-t)
    have h₂ := axisQuotient_mul hf t
    rw [ho,h0,sub_zero] at h₁
    rw [h0,sub_zero] at h₂
    exact mul_left_cancel₀ ht (by linear_combination -h₁-h₂)

lemma axisQuotient_odd_of_even {f : ℝ→ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (he : ∀ t,f (-t)=f t) : ∀ t,axisQuotient f (-t)=-axisQuotient f t := by
  intro t
  by_cases ht : t=0
  · subst t
    have hd₀ : HasDerivAt f (deriv f 0) (- (0:ℝ)) := by
      simpa using (hf.differentiable (by simp) (0:ℝ)).hasDerivAt
    have h : HasDerivAt (fun t => f (-t)) (-deriv f 0) 0 := by
      simpa [Function.comp_def] using hd₀.comp 0 ((hasDerivAt_id (0:ℝ)).neg)
    have heq : (fun t => f (-t))=f := funext he
    rw [heq] at h
    have hz := h.unique (hf.differentiable (by simp) 0).hasDerivAt
    simp only [neg_zero,axisQuotient_zero]
    linarith
  · have h₁ := axisQuotient_mul hf (-t)
    have h₂ := axisQuotient_mul hf t
    rw [he] at h₁
    exact mul_left_cancel₀ ht (by linear_combination -h₁+h₂)

lemma smooth_even_factor_square {f : ℝ→ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (he : ∀ t,f (-t)=f t) (h0 : f 0=0) :
    ∃ F : ℝ→ℝ,ContDiff ℝ (⊤ : ℕ∞) F ∧ (∀ t,F (-t)=F t) ∧ ∀ t,f t=t^2*F t := by
  let q := axisQuotient f
  have hq := axisQuotient_smooth hf
  have hqo := axisQuotient_odd_of_even hf he
  have hq0 : q 0=0 := by have h := hqo 0; rw [neg_zero] at h; linarith
  refine ⟨axisQuotient q,axisQuotient_smooth hq,axisQuotient_even_of_odd hq hqo,?_⟩
  intro t
  have h₁ := axisQuotient_mul hf t
  have h₂ := axisQuotient_mul hq t
  change t*axisQuotient q t=q t-q 0 at h₂
  change t*q t=f t-f 0 at h₁
  rw [h0,sub_zero] at h₁
  rw [hq0,sub_zero] at h₂
  calc
    f t=t*q t := h₁.symm
    _=t^2*axisQuotient q t := by rw [←h₂]; ring

lemma smooth_odd_factor_cube {f : ℝ→ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (ho : ∀ t,f (-t)=-f t) (hd : deriv f 0=0) :
    ∃ F : ℝ→ℝ,ContDiff ℝ (⊤ : ℕ∞) F ∧ (∀ t,F (-t)=F t) ∧ ∀ t,f t=t^3*F t := by
  have h0 : f 0=0 := by have h := ho 0; simp at h; linarith
  let q := axisQuotient f
  have hq := axisQuotient_smooth hf
  have hqe := axisQuotient_even_of_odd hf ho
  have hq0 : q 0=0 := by simpa [q] using hd
  obtain ⟨F,hF,hFe,hfac⟩ := smooth_even_factor_square hq hqe hq0
  refine ⟨F,hF,hFe,?_⟩
  intro t
  have hh := axisQuotient_mul hf t
  change t*q t=f t-f 0 at hh
  have he : q t=t^2*F t := hfac t
  rw [h0,sub_zero,he] at hh
  linarith [show t*(t^2*F t)=t^3*F t by ring]

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
