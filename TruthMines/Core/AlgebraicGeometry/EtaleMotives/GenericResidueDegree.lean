/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FiniteSchemeFieldNorm

/-! # Generic residue degree and function-field degree -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
universe u
variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
set_option backward.isDefEq.respectTransparency false

/-- The generic coefficient calculated with residue fields equals the
rank of the induced map of function fields, without a separability condition. -/
theorem residueDegree_generic_eq_functionField (f : X ⟶ Y) [IsDominant f] :
    letI := (functionFieldMapOfGeneric f (map_generic_of_dominant f)).hom.toAlgebra
    Module.finrank Y.functionField X.functionField = f.residueDegree (genericPoint X) := by
  let x := genericPoint X
  let hf := map_generic_of_dominant f
  let e := Y.presheaf.stalkCongr (.of_eq hf.symm)
  let a : X.functionField ⟶ X.residueField x := X.residue x
  let c : Y.functionField ⟶ Y.residueField (f x) := e.hom ≫ Y.residue (f x)
  let r := f.residueFieldMap x
  let F := functionFieldMapOfGeneric f hf
  let := F.hom.toAlgebra
  let := r.hom.toAlgebra
  let u := RingEquiv.ofBijective c.hom
    ⟨c.hom.injective,(Y.residue_surjective (f x)).comp (ConcreteCategory.bijective_of_isIso e.hom).2⟩
  let v := RingEquiv.ofBijective a.hom ⟨a.hom.injective,X.residue_surjective x⟩
  have h : c ≫ r = F ≫ a := by
    dsimp only [c,F,functionFieldMapOfGeneric]
    simp only [Category.assoc]
    rw [Scheme.residue_residueFieldMap]
  apply Algebra.finrank_eq_of_equiv_equiv u v
  exact congrArg CommRingCat.Hom.hom h

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
