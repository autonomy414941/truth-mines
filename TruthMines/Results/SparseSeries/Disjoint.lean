module

public import TruthMines.Results.SparseSeries.Statement
public import TruthMines.Results.SparseSeries.Series
public import TruthMines.Results.SparseSeries.Joint

/-!
# Linear disjointness for the field of sparse algebraic series

The bases, number field, supports, and coefficients can all vary
between generators. Take relative algebraic closures in ℂ on both
sides, over the algebraic numbers.
-/

@[expose] public section
noncomputable section

namespace TruthMines.SparseSeries

open TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.Transcendence
open TruthMines.MahlerPeriods Filter Real Finset Module
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions
open scoped Classical Topology

open TruthMines.LacunarySeries (Small)
open TruthMines.Core.NumberTheory.ContinuedFractions (fractionField)
open TruthMines.ContinuedFractions (curve_product)

theorem sparse_le : sparseField ≤ windowField := by
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨K,I,_,_,_,σ,α,u,c,hα,hd,hc,rfl⟩
  exact (admits hd hc hα).mem

theorem disjoint {E : IntermediateField qbar ℂ} (h : ProductField E) :
    jointField.acl.LinearDisjoint E.acl :=
  disjoint_of_le (sup_le sparse_le joint_le) h

/-- Linear disjointness from iterated curve periods. -/
theorem curve_disjoint : jointField.acl.LinearDisjoint Curves.periodField.acl :=
  disjoint curve_product

/-- Linear disjointness from strict E-values. -/
theorem e_disjoint : jointField.acl.LinearDisjoint EFunctions.eExtension.acl :=
  disjoint EFunctions.product_field

end TruthMines.SparseSeries
