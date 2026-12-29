module

public import TruthMines.Results.ZetaMultiplicity.Transvections
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! # Conjugating a unipotent element to a translation -/

@[expose] public noncomputable section

open Matrix Subgroup
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

open Split

variable {F : Type} [Field F]

theorem conjugate_translation {g : SL(2,F)} (ht : g.val.trace = 2) :
    ∃ (Q : SL(2,F)) (b : F), Q * upper 1 b * Q⁻¹ = g := by
  rw [trace_fin_two] at ht
  have he := det_entries g
  by_cases hc : g 1 0 = 0
  · have ha : g 0 0 = 1 := by
      rw [hc, mul_zero] at he
      apply sub_eq_zero.mp
      apply sq_eq_zero_iff.mp
      linear_combination g 0 0 * ht - he
    have hd : g 1 1 = 1 := by linear_combination ht - ha
    refine ⟨1, g 0 1, ?_⟩
    rw [one_mul, inv_one, mul_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [upper, ha, hc, hd]
  let Q : SL(2,F) := ⟨!![g 0 0 - 1, -(g 1 0)⁻¹; g 1 0, 0], by simp [hc]⟩
  refine ⟨Q, -(g 1 0)⁻¹, ?_⟩
  rw [mul_inv_eq_iff_eq_mul]
  apply Subtype.ext
  change Q.val * (upper 1 _).val = g.val * Q.val
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two] <;> simp [Q, upper, hc]
  · linear_combination -g 0 0 * ht + he
  · ring
  · linear_combination -g 1 0 * ht

end TruthMines.ZetaMultiplicity.Odd
