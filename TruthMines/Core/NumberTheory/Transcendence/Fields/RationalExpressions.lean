module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Finite rational expressions: inverse matrices and common denominators
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Transcendence.Fields.RationalExpressions

open Matrix Module Finset

variable {ι : Type} [Fintype ι]

lemma inverse_over {E : IntermediateField ℚ ℂ} (M : Matrix ι ι ℂ) (hM : LinearIndependent ℂ M.row)
    (hE : ∀ i j, M i j ∈ E) :
    ∃ X : Matrix ι ι ℂ, (∀ i j, X i j ∈ E) ∧
      ∀ x : ι → ℂ, X *ᵥ M *ᵥ x = x := by
  classical
  let f := algebraMap E ℂ
  let N : Matrix ι ι E := Matrix.of fun i j => ⟨M i j, hE i j⟩
  have he : f.mapMatrix N = M := rfl
  have hd : IsUnit N.det := by
    refine isUnit_iff_ne_zero.mpr ?_
    intro hz
    have hh := ((isUnit_iff_isUnit_det M).mp (linearIndependent_row_iff_isUnit.mp hM)).ne_zero
    exact hh (by rw [← he, ← f.map_det N, hz, map_zero])
  refine ⟨f.mapMatrix N⁻¹, fun i j => (N⁻¹ i j).property, fun x => ?_⟩
  rw [mulVec_mulVec, ← he, ← map_mul, nonsing_inv_mul _ hd, map_one, one_mulVec]

/-- Simultaneous denominator clearing for rational expressions in a set. -/
lemma clear_adjoin {ι : Type} [Fintype ι] {S : Set ℂ} (x : ι → ℂ)
    (hx : ∀ i, x i ∈ IntermediateField.adjoin ℚ S) :
    ∃ a : ℂ, a ≠ 0 ∧ ∀ i, a * x i ∈ Algebra.adjoin ℚ S := by
  classical
  let E := Algebra.adjoin ℚ S
  have h (i) : ∃ b : ℂ, b ∈ E ∧ b ≠ 0 ∧ b * x i ∈ E := by
    obtain ⟨r, hr, s, hs, he⟩ := IntermediateField.mem_adjoin_iff_div.mp (hx i)
    by_cases hz : s = 0
    · refine ⟨1, E.one_mem, one_ne_zero, ?_⟩
      rw [he, hz, div_zero, mul_zero]
      exact E.zero_mem
    · refine ⟨s, hs, hz, ?_⟩
      rw [he, mul_div_cancel₀ _ hz]
      exact hr
  choose b hb hn he using h
  let a := ∏ i, b i
  have ha (i) : a * x i ∈ E := by
    unfold a
    rw [← mul_prod_erase _ b (mem_univ i), mul_right_comm]
    exact E.mul_mem (he i) (E.prod_mem (fun j _ => hb j))
  exact ⟨a, prod_ne_zero_iff.mpr (fun i _ => hn i), ha⟩

end TruthMines.Core.NumberTheory.Transcendence.Fields.RationalExpressions
