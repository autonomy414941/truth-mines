-- SPDX-License-Identifier: MIT
module

public import TruthMines.Core.NumberTheory.Transcendence.Groups.MatrixField
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.Localization.Integer

/-!
# Finite rational expressions: inverse matrices and common denominators
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Transcendence.Fields.RationalExpressions

open Matrix Module
open TruthMines.Core.NumberTheory.Transcendence.Groups
open scoped IntermediateField.algebraAdjoinAdjoin

variable {F E : Type*} [Field F] [Field E] [Algebra F E]
variable {ι : Type*} [Fintype ι]

lemma inverse_over {K : IntermediateField F E} (M : Matrix ι ι E)
    (hM : LinearIndependent E M.row) (hK : ∀ i j, M i j ∈ K) :
    ∃ X : Matrix ι ι E, (∀ i j, X i j ∈ K) ∧
      ∀ x : ι → E, X *ᵥ M *ᵥ x = x := by
  classical
  let p : GL ι E := (linearIndependent_row_iff_isUnit.mp hM).unit
  have hp : (p : Matrix ι ι E) = M := rfl
  have hle : matrixField F p ≤ K :=
    matrixField_le_iff.mpr (fun i j => by simpa only [hp] using hK i j)
  have hinv : matrixField F p⁻¹ ≤ K := by rwa [matrixField_inv]
  refine ⟨p⁻¹.val, matrixField_le_iff.mp hinv, fun x => ?_⟩
  rw [mulVec_mulVec, ← hp, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]

/-- Simultaneous denominator clearing for rational expressions in a set. -/
lemma clear_adjoin {S : Set E} (x : ι → E)
    (hx : ∀ i, x i ∈ IntermediateField.adjoin F S) :
    ∃ a : E, a ≠ 0 ∧ ∀ i, a * x i ∈ Algebra.adjoin F S := by
  let z (i : ι) : IntermediateField.adjoin F S := ⟨x i, hx i⟩
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (Algebra.adjoin F S)) z
  refine ⟨((b : Algebra.adjoin F S) : E), ?_, fun i => ?_⟩
  · exact_mod_cast (mem_nonZeroDivisors_iff_ne_zero.mp b.property)
  · obtain ⟨c,hc⟩ := hb i
    have he : (c : E) = ((b : Algebra.adjoin F S) : E) * x i :=
      congrArg Subtype.val hc
    rw [← he]
    exact c.property

end TruthMines.Core.NumberTheory.Transcendence.Fields.RationalExpressions
