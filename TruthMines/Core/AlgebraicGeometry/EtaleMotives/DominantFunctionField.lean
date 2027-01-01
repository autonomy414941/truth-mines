/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap

/-! # Pullback of rational functions under a dominant morphism -/

@[expose] public noncomputable section
open CategoryTheory _root_.AlgebraicGeometry TopologicalSpace
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives

universe u
variable {V X : Scheme.{u}} [IsIntegral V] [IsIntegral X]

/-- Dominance sends the generic point to the generic point. -/
theorem map_generic_of_dominant (j : V ⟶ X) [IsDominant j] :
    j (genericPoint V) = genericPoint X := by
  apply IsGenericPoint.eq _ (genericPoint_spec X)
  simpa only [Set.image_univ, IsDominant.denseRange (f := j) |>.closure_eq] using
    (genericPoint_spec V).image j.continuous

/-- The actual map on the two generic stalks. A witness that the generic
point maps to the generic point can be obtained from dominance. -/
def functionFieldMapOfGeneric (j : V ⟶ X) (hj : j (genericPoint V) = genericPoint X) :
    X.functionField ⟶ V.functionField :=
  (X.presheaf.stalkCongr (.of_eq hj.symm)).hom ≫ j.stalkMap (genericPoint V)

/-- Rational pullback is compatible with every map of local rings. -/
theorem functionFieldMapOfGeneric_algebraMap (j : V ⟶ X)
    (hj : j (genericPoint V) = genericPoint X) (v : V) (a : X.presheaf.stalk (j v)) :
    functionFieldMapOfGeneric j hj (algebraMap (X.presheaf.stalk (j v)) X.functionField a) =
      algebraMap (V.presheaf.stalk v) V.functionField (j.stalkMap v a) := by
  let h := (genericPoint_spec V).specializes (Set.mem_univ v)
  have hh : X.presheaf.stalkSpecializes ((genericPoint_spec X).specializes (Set.mem_univ (j v))) ≫
      functionFieldMapOfGeneric j hj = j.stalkMap v ≫ V.presheaf.stalkSpecializes h := by
    let hX := (genericPoint_spec X).specializes (Set.mem_univ (j v))
    let hg : j (genericPoint V) ⤳ genericPoint X := (.of_eq hj : Inseparable _ _).le
    change X.presheaf.stalkSpecializes hX ≫ X.presheaf.stalkSpecializes hg ≫ _ = _
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun m => m ≫ j.stalkMap (genericPoint V))
        (X.presheaf.stalkSpecializes_comp hg hX)).trans (j.stalkSpecializes_stalkMap _ _ h))
  exact congr($(CommRingCat.hom_ext_iff.mp hh) a)

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
