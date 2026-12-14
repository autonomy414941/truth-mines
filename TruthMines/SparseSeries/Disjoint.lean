module

public import TruthMines.SparseSeries.Series
public import TruthMines.SparseSeries.Joint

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
open scoped Classical Topology

open TruthMines.LacunarySeries (Small)
open TruthMines.ContinuedFractions (fractionField curve_product)

/-- Values at contracting algebraic tuples of series with logarithmic
counting in total degree and sublinear coefficient heights. -/
def IsValue (z : ℂ) : Prop :=
  ∃ (K I : Type) (_ : Field K) (_ : NumberField K) (_ : Fintype I)
    (σ : K →ₐ[ℚ] ℂ) (α : I → K) (u : ℕ → I → ℕ) (c : ℕ → K),
    (∀ i, ‖σ (α i)‖ < 1) ∧ Sparse (degrees u) ∧ Small (degrees u) c ∧ z = value σ α u c

def sparseField : IntermediateField qbar ℂ :=
  IntermediateField.adjoin qbar {z | IsValue z}

theorem sparse_le : sparseField ≤ windowField := by
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨K,I,_,_,_,σ,α,u,c,hα,hd,hc,rfl⟩
  exact (admits hd hc hα).mem

/-- Adjoin the series together with all the generators from the
continued fraction and Mahler disjointness theorem. -/
def jointField := sparseField ⊔ (fractionField ⊔ combinedField)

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
