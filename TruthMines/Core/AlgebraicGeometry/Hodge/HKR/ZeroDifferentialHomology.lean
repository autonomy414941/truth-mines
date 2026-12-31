module

public import Mathlib.Algebra.Homology.Embedding.ExtendHomology

/-! The common identification of homology in a zero-differential complex. -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Abelian HomologicalComplex

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ResolvedCap

universe u v
variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Homology of a zero-differential complex is its term. -/
@[expose] def zeroTermIso {ι : Type*} {c : ComplexShape ι}
    (K : HomologicalComplex C c) (hz : ∀ i j, K.d i j = 0) (a : ι) :
    K.homology a ≅ K.X a :=
  (ShortComplex.LeftHomologyData.ofZeros (K.sc a) (hz _ _) (hz _ _)).homologyIso

set_option backward.isDefEq.respectTransparency false in
/-- The zero-differential comparison sends a cycle to its underlying term. -/
@[reassoc]
theorem zeroTermIso_homologyπ {ι : Type*} {c : ComplexShape ι}
    (K : HomologicalComplex C c) (hz : ∀ i j, K.d i j = 0) (a : ι) :
    K.homologyπ a ≫ (zeroTermIso K hz a).hom = K.iCycles a := by
  let h := ShortComplex.LeftHomologyData.ofZeros (K.sc a) (hz _ _) (hz _ _)
  change (K.sc a).homologyπ ≫ h.homologyIso.hom = (K.sc a).iCycles
  rw [ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom]
  exact h.cyclesIso_hom_comp_i

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ResolvedCap
