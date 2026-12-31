module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.DiagramBarResolution
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective

/-! # Exactness and local projectivity of the genuine envelope resolution

Acyclicity is checked on charts. Over a field every chartwise bar term is
projective, but no projectivity of its sheafification is asserted.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology HomologicalComplex Opposite
open scoped Simplicial

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ZariskiHKR

open SignedBar

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C : Type u} [Category.{u} C]

/-- Exact chart evaluations detect quasi-isomorphisms of presheaf complexes. -/
theorem presheafQuasiIsoOfEvaluations {ι : Type*} {c : ComplexShape ι} {R : Cᵒᵖ ⥤ RingCat.{u}}
    {P Q : HomologicalComplex (PresheafOfModules.{u} R) c} (t : P ⟶ Q)
    (ht : ∀ U : Cᵒᵖ, QuasiIso (((PresheafOfModules.evaluation R U).mapHomologicalComplex
      c).map t)) : QuasiIso t := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let m := homologyMap t n
  have h (U : Cᵒᵖ) : IsIso (m.app U) := by
    let E := PresheafOfModules.evaluation R U
    let g := (E.mapHomologicalComplex c).map t
    let a := (P.sc n).mapHomologyIso E
    let b := (Q.sc n).mapHomologyIso E
    have : QuasiIso g := ht U
    have : IsIso (homologyMap g n) := (quasiIsoAt_iff_isIso_homologyMap g n).mp inferInstance
    have hn : homologyMap g n ≫ b.hom = a.hom ≫ E.map m :=
      ShortComplex.mapHomologyIso_hom_naturality ((shortComplexFunctor _ _ n).map t) E
    have : IsIso (a.hom ≫ E.map m) := hn ▸ inferInstance
    exact IsIso.of_isIso_comp_left a.hom (E.map m)
  let e := PresheafOfModules.isoMk (fun U => asIso (m.app U))
    (by intro U V g; exact m.naturality g)
  change IsIso e.hom
  infer_instance

variable {k : Type u} [CommRing k] (A : Cᵒᵖ ⥤ CommAlgCat.{u} k)

/-- Evaluation commutes with the signed differential and recovers the
original projective bar on that chart. -/
def diagramBarEvaluation (U : Cᵒᵖ) :
    ((PresheafOfModules.evaluation _ U).mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (diagramBarComplex A) ≅ barComplex (A.obj U) :=
  (alternatingFaceMapComplexCompMapHomologicalComplexIso
    (PresheafOfModules.evaluation _ U)).app (diagramBimoduleAugmented A).left

/-- The evaluated augmentation coincides with the native chart bar
augmentation, including its degree-zero multiplication map. -/
theorem diagramBarEvaluation_epsilon (U : Cᵒᵖ) :
    let E := PresheafOfModules.evaluation.{u}
      ((A ⋙ tensorEnvelopeFunctor ⋙ forget₂ _ CommRingCat.{u}) ⋙ forget₂ _ RingCat) U
    (E.mapHomologicalComplex (ComplexShape.down ℕ)).map (diagramBarEpsilon A) ≫
      (singleMapHomologicalComplex E (ComplexShape.down ℕ) 0).hom.app (diagramBimoduleAugmented A).right =
    (diagramBarEvaluation A U).hom ≫ barEpsilon (A.obj U) := by
  apply HomologicalComplex.to_single_hom_ext
  simp [diagramBarEvaluation, diagramBarEpsilon, barEpsilon, AlternatingFaceMapComplex.ε_app_f_zero]
  rfl

/-- The global bar is a resolution of the actual multiplication module
already in the presheaf category, without a smoothness hypothesis. -/
theorem diagramBarEpsilon_quasiIso : QuasiIso (diagramBarEpsilon A) := by
  apply presheafQuasiIsoOfEvaluations
  intro U
  let E := PresheafOfModules.evaluation.{u}
    ((A ⋙ tensorEnvelopeFunctor ⋙ forget₂ _ CommRingCat.{u}) ⋙ forget₂ _ RingCat) U
  let j := (singleMapHomologicalComplex E (ComplexShape.down ℕ) 0).app (diagramBimoduleAugmented A).right
  letI : QuasiIso (barEpsilon (A.obj U)) := barEpsilon_quasiIso _
  have : QuasiIso ((diagramBarEvaluation A U).hom ≫ barEpsilon (A.obj U)) := inferInstance
  rw [← diagramBarEvaluation_epsilon] at this
  exact quasiIso_of_comp_right (hφφ' := this)

section Field

variable {K : Type u} [Field K] (B : Cᵒᵖ ⥤ CommAlgCat.{u} K)

/-- Projectivity on every chart suffices after any scalar change at that chart. -/
theorem diagramBarProjectiveAt (U : Cᵒᵖ) (n : ℕ) :
    Projective (((diagramBarComplex B).X n).obj U) := barDegreeProjective (B.obj U) n

end Field

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ZariskiHKR
