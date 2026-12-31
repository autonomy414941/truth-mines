module

public import TruthMines.Results.Cobham.Independence
public import TruthMines.Core.FieldTheory.LinearDisjointOver

/-!
# Disjointness over the original number field

In particular an approximable value belongs to the field of definition
or is transcendental over the field of all curve periods.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Cobham

open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables

open Core.NumberTheory.Transcendence CurvePeriods
open Module IntermediateField
open TruthMines.Core.Combinatorics.Words (Sampling standardSampling along along_le sampling_of_frequently)

variable (K : IntermediateField ℚ ℂ) [NumberField K] [Sampling]

/-- Joint field of all numbers approximable by shifted blocks over K. -/
def blockField : IntermediateField ℚ ℂ :=
  (adjoin K (blockAlgebra K : Set ℂ)).restrictScalars ℚ

theorem base_le : K ≤ blockField K :=
  fun z hz => (adjoin K (blockAlgebra K : Set ℂ)).algebraMap_mem ⟨z,hz⟩

omit [Sampling] in
theorem base_period : K ≤ PeriodComplex := fun z hz => map_period (⟨z,hz⟩ : K)

theorem blockField_disjoint : LinearDisjointOver K (blockField K) PeriodComplex := by
  refine ⟨base_le K,base_period K,?_⟩
  have he : extendScalars (base_le K) = adjoin K (blockAlgebra K : Set ℂ) :=
    restrictScalars_injective ℚ (by rw [extendScalars_restrictScalars]; rfl)
  rw [he]
  apply LinearDisjoint.symm
  apply LinearDisjoint.of_algebra_adjoin
  rw [Algebra.adjoin_eq]
  let b := Free.chooseBasis K (blockAlgebra K)
  apply Subalgebra.LinearDisjoint.of_basis_right _ _ b
  rw [linearIndependent_iff_finset_linearIndependent]
  intro s
  have hb := b.linearIndependent.map' (blockAlgebra K).val.toLinearMap
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  exact independent (fun i : s => (b i.val).property) (hb.comp _ Subtype.val_injective)

variable {K} {z : ℂ}

theorem approximable_mem_blockField (h : Approximable K z) : z ∈ blockField K :=
  subset_adjoin K (blockAlgebra K : Set ℂ) h

/-- No additional algebraic values, even with curve periods as coefficients. -/
theorem dichotomy (h : z ∈ blockField K) :
    z ∈ K ∨ Transcendental PeriodComplex z := by
  by_cases hz : z ∈ K
  · exact Or.inl hz
  have ht : Transcendental K z := by
    intro halg
    have him : z ∈ qbar := mem_algebraicClosure_iff.mpr (halg.restrictScalars ℚ)
    have hper : z ∈ PeriodComplex := Curves.periodField.algebraMap_mem ⟨z,him⟩
    exact hz (show z ∈ K by rw [← (blockField_disjoint K).inf_eq]; exact ⟨h,hper⟩)
  have hi : AlgebraicIndependent K (fun _ : Unit => z) :=
    algebraicIndependent_unique_type_iff.mpr ht
  exact Or.inr (((blockField_disjoint K).algebraicIndependent_left hi (fun _ => h)).transcendental ())

end TruthMines.Cobham
