module

public import TruthMines.Results.MahlerPeriods.Statement
public import TruthMines.Results.MahlerPeriods.Companion
public import TruthMines.Core.FieldTheory.LinearDisjointIndependence

/-!
# The field of all Mahler values and the field of curve periods

The generating set allows all integer bases and all algebraic points in
the open unit disk. Algebraic relations among these values gain no new
coefficients upon adjoining the curve periods.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MahlerPeriods
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions
open TruthMines.Core.Combinatorics.Words (Sampling standardSampling)

open Core.NumberTheory.Transcendence

theorem mahlerField_finite_le [Sampling] : mahlerField ≤ finiteApproximationField := by
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨q, f, a, h, ha, hf, rfl⟩
  exact h.value_finite ha hf

theorem mahlerField_le [Sampling] : mahlerField ≤ approximationField :=
  mahlerField_finite_le.trans finiteApproximationField_le

/-- The field of all Mahler values is linearly disjoint from the field
of curve periods over the algebraic numbers. -/
theorem mahlerField_linearDisjoint : mahlerField.LinearDisjoint Curves.periodField := by
  let _ := standardSampling
  exact approximationField_linearDisjoint.of_le_left mahlerField_le

/-- The intersection consists of precisely the algebraic numbers. -/
theorem mahlerField_inf_periodField : mahlerField ⊓ Curves.periodField = ⊥ :=
  mahlerField_linearDisjoint.inf_eq_bot

/-- Every family in the Mahler field that is algebraically independent
over the algebraic numbers stays so over the field of curve periods. -/
theorem mahlerField_algebraicIndependent {I : Type} {y : I → ℂ}
    (h : ∀ i, y i ∈ mahlerField) (hy : AlgebraicIndependent qbar y) :
    AlgebraicIndependent Curves.periodField y :=
  TruthMines.Core.FieldTheory.algebraicIndependent_of_disjoint mahlerField_linearDisjoint h hy

end TruthMines.MahlerPeriods
