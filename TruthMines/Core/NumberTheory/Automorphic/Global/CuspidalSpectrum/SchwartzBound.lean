/- SPDX-License-Identifier: MIT -/
module
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.LocallyConvex.WithSeminorms

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Bornology
open scoped SchwartzMap ContDiff BigOperators
namespace TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The standard Schwartz seminorm estimate under a real linear change
of variables, with bounds for both the map and its inverse. -/
theorem schwartzLinearPullback_seminorm_le (f : 𝓢(E,ℂ)) (A : E≃L[ℝ]E) (k j : ℕ)
    (C D : ℝ) (hC : 0≤C) (hD : 0≤D)
    (hA : ‖A.toContinuousLinearMap‖≤C) (hAi : ‖A.symm.toContinuousLinearMap‖≤D) :
    SchwartzMap.seminorm ℝ k j (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ A f) ≤
      D^k*C^j*SchwartzMap.seminorm ℝ k j f := by
  apply SchwartzMap.seminorm_le_bound _ _ _ _ (by positivity)
  intro x
  let L := A.toContinuousLinearMap
  change ‖x‖^k*‖iteratedFDeriv ℝ j ((f:E→ℂ) ∘ L) x‖ ≤ _
  rw [L.iteratedFDeriv_comp_right (f:=(f:E→ℂ)) f.smooth' x (i:=j) (by simp)]
  have hx : ‖x‖≤D*‖A x‖ := by
    calc
      _ = ‖A.symm (A x)‖ := by rw [A.symm_apply_apply]
      _ ≤ ‖A.symm.toContinuousLinearMap‖*‖A x‖ := A.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ _ := mul_le_mul_of_nonneg_right hAi (norm_nonneg _)
  have hder := (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin j=>L)).le_opNorm
    (iteratedFDeriv ℝ j (f:E→ℂ) (L x))
  have hnorm : ‖ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin j=>L) (F:=ℂ)‖ ≤ C^j := by
    calc
      _ ≤ ‖L‖^j := by simpa using
        (ContinuousMultilinearMap.norm_compContinuousLinearMapL_le ℂ (fun _ : Fin j=>L))
      _ ≤ _ := pow_le_pow_left₀ (norm_nonneg _) hA _
  calc
    _ ≤ (D*‖A x‖)^k * (C^j*‖iteratedFDeriv ℝ j (f:E→ℂ) (A x)‖) := by
      apply mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx k) ?_ (norm_nonneg _) (by positivity)
      exact hder.trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
    _ = D^k*C^j*(‖A x‖^k*‖iteratedFDeriv ℝ j (f:E→ℂ) (A x)‖) := by rw [mul_pow];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (SchwartzMap.le_seminorm ℝ _ _ f _) (by positivity)

theorem isVonNBounded_schwartzLinearPullback {A : Set (E≃L[ℝ]E)} (f : 𝓢(E,ℂ))
    {C D : ℝ} (hC : 0≤C) (hD : 0≤D)
    (hA : ∀ a∈A,‖a.toContinuousLinearMap‖≤C)
    (hAi : ∀ a∈A,‖a.symm.toContinuousLinearMap‖≤D) :
    IsVonNBounded ℝ ((fun a=>SchwartzMap.compCLMOfContinuousLinearEquiv ℝ a f) '' A) := by
  apply ((schwartz_withSeminorms ℝ E ℂ).image_isVonNBounded_iff_seminorm_bounded _).2
  rintro ⟨k,j⟩
  let B := D^k*C^j*SchwartzMap.seminorm ℝ k j f
  refine ⟨B+1,by positivity,fun a ha=>?_⟩
  exact (schwartzLinearPullback_seminorm_le f a k j C D hC hD (hA a ha) (hAi a ha)).trans_lt
    (lt_add_one B)

end TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
end
end
