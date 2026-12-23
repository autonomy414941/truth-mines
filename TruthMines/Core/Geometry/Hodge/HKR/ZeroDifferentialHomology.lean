module

public import Mathlib.Algebra.Homology.Embedding.ExtendHomology

/-! The common identification of homology in a zero-differential complex. -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Abelian HomologicalComplex

namespace TruthMines.Core.Geometry.Hodge.Hochschild.ResolvedCap

universe u v
variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Homology of a zero-differential complex is its term. -/
@[expose] def zeroTermIso {ι : Type*} {c : ComplexShape ι}
    (K : HomologicalComplex C c) (hz : ∀ i j, K.d i j = 0) (a : ι) :
    K.homology a ≅ K.X a :=
  (ShortComplex.LeftHomologyData.ofZeros (K.sc a) (hz _ _) (hz _ _)).homologyIso

end TruthMines.Core.Geometry.Hodge.Hochschild.ResolvedCap
