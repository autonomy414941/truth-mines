module

public import TruthMines.Results.ExponentialDigits.Monomials
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions.ProductField

/-!
# Disjoint algebraic closures

A sampling need only work for one finite list of values at a time.
Moving to the algebraic closures allows arbitrary algebraic coefficients
on the exponential side after the application of the product estimate.
-/

public section
noncomputable section

namespace TruthMines.ExponentialDigits

open Core.NumberTheory.Transcendence MahlerPeriods ExponentialSubspace
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions
open TruthMines.Core.Combinatorics.Words (Sampling)

theorem product_field : ProductField exponentialExtension :=
  ⟨exponentialField, fun [_] => productBound_of_integer integerProduct (fun z => z.property),
    extension_le⟩

theorem exp_mem (a : qbar) : Complex.exp a ∈ exponentialExtension :=
  IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩

/-- Linear disjointness over the algebraic numbers, even after taking
both relative algebraic closures inside the complex numbers. -/
theorem closures_disjoint {M : IntermediateField qbar ℂ}
    (hm : ∀ (I : Type) [Fintype I] (x : I → ℂ), (∀ i, x i ∈ M) →
      ∃ _ : Sampling, ∀ i, x i ∈ finiteApproximationField) :
    M.acl.LinearDisjoint exponentialExtension.acl :=
  product_field.closures_disjoint hm

end TruthMines.ExponentialDigits
