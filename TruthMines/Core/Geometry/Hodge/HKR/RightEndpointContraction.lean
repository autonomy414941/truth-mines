module

public import TruthMines.Core.Geometry.Hodge.HKR.SignedBarResolution

/-! # The two-sided bar contracts over its right endpoint

Inserting an initial unit does not preserve the whole enveloping action.
It does preserve the untouched right endpoint. Thus the contracting
homotopy survives tensor with every coefficient at that end, with no
flatness inference about an arbitrary coefficient.
-/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology
open scoped Simplicial TensorProduct
namespace TruthMines.Core.Geometry.Hodge.Hochschild.KernelAction
open SignedBar
universe u
variable {k : Type u} [CommRing k] (A : CommAlgCat.{u} k)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev rightInclusion : A →+* envelopeRing A :=
  ((forget₂ _ CommRingCat).map (CommAlgCat.binaryCofan A A).inr).hom

/-- The simplicial algebra under just its last endpoint. -/
def rightUnderBar : SimplicialObject (Under A) where
  obj J := Under.mk (barFactor A J (lastIndex J))
  map {X Y} e := Under.homMk ((barAlgebra A).map e) (by
    change barFactor A X (lastIndex X) ≫ (barAlgebra A).map e = barFactor A Y (lastIndex Y)
    rw [barFactor_map, cutIndexFunctor_last])
  map_id J := (Under.forget A).map_injective ((barAlgebra A).map_id J)
  map_comp e g := (Under.forget A).map_injective ((barAlgebra A).map_comp e g)

def rightUnderAugmentation : rightUnderBar A ⟶ (Functor.const _).obj (Under.mk (𝟙 A)) where
  app J := Under.homMk (augmentationApp A J) (barFactor_augmentation A J (lastIndex J))
  naturality _ _ e := (Under.forget A).map_injective ((augmentation A).naturality e)

def rightUnderAugmented : SimplicialObject.Augmented (Under A) :=
  ⟨rightUnderBar A, Under.mk (𝟙 A), rightUnderAugmentation A⟩

/-- The contraction is linear for the last endpoint. Its image after
forgetting is the pre-existing initial-unit extra degeneracy. -/
def rightUnderExtra : SimplicialObject.Augmented.ExtraDegeneracy (rightUnderAugmented A) where
  s' := Under.homMk (barFactor A (op ⦋0⦌) (lastIndex _)) (Category.id_comp _)
  s n := Under.homMk (barShift A n) (by
    change barFactor A _ (lastIndex _) ≫ barShift A n = barFactor A _ (lastIndex _)
    rw [barFactor_shift]
    rfl)
  s'_comp_ε := (Under.forget A).map_injective (barAlgebraExtra A).s'_comp_ε
  s₀_comp_δ₁ := (Under.forget A).map_injective (barAlgebraExtra A).s₀_comp_δ₁
  s_comp_δ₀ n := (Under.forget A).map_injective ((barAlgebraExtra A).s_comp_δ₀ n)
  s_comp_δ n i := (Under.forget A).map_injective ((barAlgebraExtra A).s_comp_δ n i)
  s_comp_σ n i := (Under.forget A).map_injective ((barAlgebraExtra A).s_comp_σ n i)

abbrev rightRestrictedAugmented :=
  ((SimplicialObject.Augmented.whiskering _ _).obj (ModuleCat.restrictScalars (rightInclusion A))).obj
    (barBimoduleAugmented A)

abbrev rightUnderModuleAugmented :=
  ((SimplicialObject.Augmented.whiskering _ _).obj (underModuleFunctor A)).obj (rightUnderAugmented A)

/-- Restriction from the full envelope agrees with algebra over the
last factor. This comparison is identity on the underlying group but
uses the two-endpoint identities for scalar linearity. -/
def rightBarLevelIso (J : SimplexCategoryᵒᵖ) :
    (rightRestrictedAugmented A).left.obj J ≅ (rightUnderModuleAugmented A).left.obj J :=
  ModuleCat.isoMk (Iso.refl _) (fun a => by
    ext x
    let y : (barAlgebra A).obj J := x
    change (barFactor A J (lastIndex J)).hom a * y =
      (endpointApp A J).hom ((CommAlgCat.binaryCofan A A).inr.hom a) * y
    exact congrArg (fun z : (barAlgebra A).obj J => z * y)
      (congrArg (fun t : A ⟶ (barAlgebra A).obj J => t.hom a) (endpointApp_inr A J)).symm)

def rightBarPointIso :
    (rightRestrictedAugmented A).right ≅ (rightUnderModuleAugmented A).right :=
  ModuleCat.isoMk (Iso.refl _) (fun a => by
    ext x
    let y : A := x
    change a * y = (diagonalMap A).hom ((CommAlgCat.binaryCofan A A).inr.hom a) * y
    exact congrArg (fun z : A => z * y)
      (congrArg (fun t : A ⟶ A => t.hom a) (diagonalMap_inr A)).symm)

def rightBarAugmentedIso : rightRestrictedAugmented A ≅ rightUnderModuleAugmented A :=
  Comma.isoMk (NatIso.ofComponents (rightBarLevelIso A) (fun _ => by ext x; rfl))
    (rightBarPointIso A) (by ext J x; rfl)

/-- Any ordinary module, including a nonflat module, can be tensored
into this right-linear extra degeneracy. No false envelope-linear
splitting of the underlying jet or bar is introduced. -/
def rightCoefficientBarContraction (M : ModuleCat.{u} A) :=
  (((SimplicialObject.Augmented.ExtraDegeneracy.ofIso (rightBarAugmentedIso A).symm
    ((rightUnderExtra A).map (underModuleFunctor A))).map (MonoidalCategory.tensorRight M))).homotopyEquiv

end TruthMines.Core.Geometry.Hodge.Hochschild.KernelAction
