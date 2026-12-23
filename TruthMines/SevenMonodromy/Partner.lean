module

public import TruthMines.SevenMonodromy.Normal
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The partner lattice of the unramified twist

Over the rationals the first lattice embeds in three hyperbolic
planes and a negative line of square −2.
-/

@[expose] public section


namespace TruthMines.SevenMonodromy

open Matrix
open scoped Matrix


noncomputable section

/-- Three hyperbolic planes and one negative rank-one lattice. -/
def small : Sq 7 :=
  !![0, 1, 0, 0, 0, 0, 0;
     1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, -2]

theorem small_apply {K : Type} [Field K] (x : Fin 7 → K) :
    form K small x = 2 * (x 0 * x 1 + x 2 * x 3 + x 4 * x 5 - x 6 ^ 2) := by
  rw [form_apply]
  simp [dotProduct, mulVec, scalar_apply, small, Fin.sum_univ_succ]
  ring

def intoSmall : (Fin 6 → ℚ) →ₗ[ℚ] (Fin 7 → ℚ) where
  toFun x := ![x 0 + x 2, (x 0 - x 2)/2, x 1 + x 3, (x 1 - x 3)/2, x 5, -21*x 5, x 4]
  map_add' x y := by funext i; fin_cases i <;> simp <;> ring
  map_smul' r x := by funext i; fin_cases i <;> simp <;> ring

theorem intoSmall_injective : Function.Injective intoSmall := by
  intro x y h
  have h₀ := congrFun h 0
  have h₁ := congrFun h 1
  have h₂ := congrFun h 2
  have h₃ := congrFun h 3
  have h₄ := congrFun h 4
  have h₆ := congrFun h 6
  simp [intoSmall] at h₀ h₁ h₂ h₃ h₄ h₆
  funext i
  fin_cases i <;> simp <;> linarith

theorem intoSmall_form (x : Fin 6 → ℚ) :
    form ℚ small (intoSmall x) = form ℚ firstDiag x := by
  rw [small_apply, firstDiag, form_diagonal]
  norm_num [intoSmall, Fin.sum_univ_succ]
  ring

theorem partner_embedding :
    ∃ f : (Fin 6 → ℚ) →ₗ[ℚ] (Fin 7 → ℚ), Function.Injective f ∧
      ∀ x, form ℚ small (f x) = form ℚ untwisted x := by
  obtain ⟨e⟩ := untwisted_normal ℚ
  refine ⟨intoSmall.comp e.symm.toLinearEquiv.toLinearMap,
    intoSmall_injective.comp e.symm.toLinearEquiv.injective, fun x => ?_⟩
  change form ℚ small (intoSmall (e.symm x)) = _
  rw [intoSmall_form, e.symm.map_app]

end

end TruthMines.SevenMonodromy
