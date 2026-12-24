module

public import TruthMines.Core.Geometry.Hodge.HKR.PresheafEnvelopeBar
public import TruthMines.Core.Geometry.Hodge.HKR.PresheafProjectiveEvaluation

/-! # The augmented two-sided bar resolution of a diagram of algebras

The bar differential and augmentation are defined globally on presheaves
over the tensor envelope. Evaluation gives the original signed two-sided
bar, with its natural augmentation, at every chart.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology HomologicalComplex
open CategoryTheory.Functor
open scoped Simplicial

namespace TruthMines.Core.Geometry.Hodge.Hochschild.ZariskiHKR

open SignedBar

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [CommRing k] {C : Type u} [Category.{u} C]
variable (A : Cᵒᵖ ⥤ CommAlgCat.{u} k)

/-- A simplex operator as a natural transformation in the input algebra. -/
def barSlotOperator {J K : SimplexCategoryᵒᵖ} (e : J ⟶ K) :
    barSlotFunctor (k := k) J ⟶ barSlotFunctor K where
  app B := (barAlgebra B).map e
  naturality _ _ g := ((sigmaConst.map g).naturality (cutIndexFunctor.map e)).symm

/-- The diagonal multiplication on each chart, natural on genuine
tensor products (not a chosen pair of compatible scalar actions). -/
def diagramMultiplication : A ⋙ tensorEnvelopeFunctor ⟶ A where
  app U := diagonalMap (A.obj U)
  naturality U V g := by
    apply (CommAlgCat.binaryCofanIsColimit (A.obj U) (A.obj U)).hom_ext
    rintro ⟨i⟩
    cases i <;> ext a <;> simp [tensorEnvelopeFunctor, diagonalMap, CommAlgCat.binaryCofanIsColimit,
      CommAlgCat.binaryCofan, BinaryCofan.IsColimit.mk]

/-- True two-sided coproduct bar, as a simplicial object under the
tensor-envelope diagram. -/
def diagramBarUnder : SimplicialObject (Under (A ⋙ tensorEnvelopeFunctor)) where
  obj J := Under.mk (whiskerLeft A (barSlotEndpoints J))
  map {J K} e := Under.homMk (whiskerLeft A (barSlotOperator e)) (by
    apply NatTrans.ext
    funext U
    exact ((barEndpoints (A.obj U)).naturality e).symm.trans (Category.id_comp _))
  map_id J := by
    apply (Under.forget _).map_injective
    apply NatTrans.ext
    funext U
    exact (barAlgebra (A.obj U)).map_id J
  map_comp e e' := by
    apply (Under.forget _).map_injective
    apply NatTrans.ext
    funext U
    exact (barAlgebra (A.obj U)).map_comp e e'

/-- Multiplication of all slots to one is compatible with chart maps. -/
def diagramBarFold (J : SimplexCategoryᵒᵖ) : A ⋙ barSlotFunctor J ⟶ A where
  app U := augmentationApp (A.obj U) J
  naturality U V e := by
    apply Limits.Sigma.hom_ext _ _
    intro i
    change barFactor (A.obj U) J i ≫ (barSlotFunctor J).map (A.map e) ≫ _ =
      barFactor (A.obj U) J i ≫ augmentationApp (A.obj U) J ≫ _
    simp only [barFactor_restrict_assoc, barFactor_augmentation, barFactor_augmentation_assoc,
      Category.comp_id]

/-- The augmentation over the tensor envelope. -/
def diagramBarUnderAugmented : SimplicialObject.Augmented (Under (A ⋙ tensorEnvelopeFunctor)) where
  left := diagramBarUnder A
  right := Under.mk (diagramMultiplication A)
  hom :=
    { app := fun J => Under.homMk (diagramBarFold A J) (by
        apply NatTrans.ext
        funext U
        exact endpoint_augmentation (A.obj U) J)
      naturality := fun J K e => by
        apply (Under.forget _).map_injective
        apply NatTrans.ext
        funext U
        exact (augmentation (A.obj U)).naturality e }

/-- The augmented module bar on the entire diagram. -/
def diagramBimoduleAugmented : SimplicialObject.Augmented
    (PresheafOfModulesOfCommRing.{u} (A ⋙ tensorEnvelopeFunctor ⋙ forget₂ _ CommRingCat.{u})) :=
  ((SimplicialObject.Augmented.whiskering _ _).obj (diagramUnderModules
      (A ⋙ tensorEnvelopeFunctor))).obj (diagramBarUnderAugmented A)

/-- Evaluation is exactly the original two-sided augmented bar, already
as a simplicial module and not merely on degreewise homology. -/
theorem diagramBimodule_evaluation (U : Cᵒᵖ) :
    ((SimplicialObject.Augmented.whiskering _ _).obj (PresheafOfModules.evaluation _ U)).obj
        (diagramBimoduleAugmented A) = barBimoduleAugmented (A.obj U) := rfl

/-- The actual chain resolution before applying the diagonal fold on scalars. -/
def diagramBarComplex := (alternatingFaceMapComplex _).obj (diagramBimoduleAugmented A).left

/-- Its augmentation is the signed alternating complex augmentation. -/
def diagramBarEpsilon : diagramBarComplex A ⟶
    (ChainComplex.single₀ _).obj (diagramBimoduleAugmented A).right :=
  AlternatingFaceMapComplex.ε.app (diagramBimoduleAugmented A)

end TruthMines.Core.Geometry.Hodge.Hochschild.ZariskiHKR
