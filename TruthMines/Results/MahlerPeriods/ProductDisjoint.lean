module

public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions.ProductField
public import TruthMines.Results.MahlerPeriods.Subseries

/-!
# Disjointness from the joint field of Mahler values and sparse expansions
-/

public section
noncomputable section

namespace TruthMines.MahlerPeriods
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions (ProductField)

open Core.NumberTheory.Transcendence

/-- Linear disjointness over the algebraic numbers of the relative
algebraic closures of the two fields inside the complex numbers. -/
theorem ProductField.combined_disjoint {K : IntermediateField qbar ℂ} (hK : ProductField K) :
    combinedField.acl.LinearDisjoint K.acl := by
  apply hK.closures_disjoint
  intro I _ x hx
  obtain ⟨σ, hs⟩ := values_sampling (A := mahlerField ⊔ lacunaryField) x hx
  exact ⟨σ, fun i => sup_le (sup_le mahlerField_finite_le lacunaryField_finite_le) le_rfl (hs i)⟩

end TruthMines.MahlerPeriods
