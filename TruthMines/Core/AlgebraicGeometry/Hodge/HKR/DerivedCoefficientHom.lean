module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.ResolvedCoefficientAdjunction
public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import Mathlib.CategoryTheory.Linear.Basic

/-! # Total Hom cohomology computes the native shifted Hom groups

Only one side must admit the proper resolution. The comparison is additive,
as needed for geometric Ext rather than merely its underlying set.
-/

@[expose] public noncomputable section

open CategoryTheory DerivedCategory CochainComplex.HomComplex

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory C]

/-- Comparing total Hom computed on two complexes to the genuine derived
Hom group; either K-projectivity of the source or K-injectivity of the
target suffices. -/
def resolvedCoefficientHomAddEquiv (P I : CochainComplex C ℤ) (n : ℤ)
    (h : P.IsKProjective ∨ I.IsKInjective) :
    CohomologyClass P I n ≃+ ShiftedHom (Q.obj P) (Q.obj I) n := by
  let H := HomotopyCategory.quotient C (.up ℤ)
  have hQ : Function.Bijective (Qh.map :
      (H.obj P ⟶ H.obj (I⟦n⟧)) → _) := by
    rcases h with h | h
    · exact CochainComplex.IsKProjective.Qh_map_bijective P _
    · exact CochainComplex.IsKInjective.Qh_map_bijective _ (I⟦n⟧)
  let D := quotientCompQhIso C
  exact CohomologyClass.homAddEquiv.trans <| (AddEquiv.ofBijective Qh.mapAddHom hQ).trans <|
    (Linear.homCongr ℤ (D.app P) (D.app (I⟦n⟧) ≪≫ (Q.commShiftIso n).app I)).toAddEquiv

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR
