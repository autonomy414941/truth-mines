module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleSite
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
public import TruthMines.Core.CategoryTheory.PointInverseImage
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleClosedImmersionDirectImage
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleExtensionByZero
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
/-!
# Small étale inverse image in the coefficient universe

The affine étale site is essentially small and dense in the actual small
étale site. Restrict there before forming the pointwise left Kan extension
and sheafifying, to obtain the left adjoint to restriction along any
continuous functor between small étale sites without increasing the
coefficient universe. For base change of schemes this is the actual
inverse image, with its geometric stalk and étale restriction comparisons.
-/

@[expose] public section
open _root_.AlgebraicGeometry CategoryTheory Limits Opposite
noncomputable section
universe u v w
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleInverseImage
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

section Dense
variable {X Z : Scheme.{u}} (G : X.Etale ⥤ Z.Etale)
    [G.IsContinuous X.smallEtaleTopology Z.smallEtaleTopology]

abbrev affineComposite : X.AffineEtale ⥤ Z.Etale := Scheme.AffineEtale.Spec X ⋙ G

instance : (affineComposite G).IsContinuous (Scheme.AffineEtale.topology X) Z.smallEtaleTopology :=
  Functor.isContinuous_comp (Scheme.AffineEtale.Spec X) G (Scheme.AffineEtale.topology X)
    X.smallEtaleTopology Z.smallEtaleTopology

variable (A : Type w) [Category.{v} A] [HasColimitsOfSize.{u,u} A]
  [HasWeakSheafify Z.smallEtaleTopology A]
  [((Scheme.AffineEtale.Spec X).sheafPushforwardContinuous A
    (Scheme.AffineEtale.topology X) X.smallEtaleTopology).IsEquivalence]

instance (F : X.AffineEtaleᵒᵖ ⥤ A) : (affineComposite G).op.HasPointwiseLeftKanExtension F := by
  intro Y
  change HasColimit (CostructuredArrow.proj (affineComposite G).op Y ⋙ F)
  let : EssentiallySmall.{u} (CostructuredArrow (affineComposite G).op Y) := inferInstance
  have : HasColimitsOfShape (CostructuredArrow (affineComposite G).op Y) A :=
    hasColimitsOfShape_of_essentiallySmall _ _
  infer_instance

abbrev denseRestriction :
    Sheaf X.smallEtaleTopology A ≌ Sheaf (Scheme.AffineEtale.topology X) A :=
  ((Scheme.AffineEtale.Spec X).sheafPushforwardContinuous A _ _).asEquivalence

/-- In the original coefficient universe the dense-site construction is left adjoint to actual direct image. -/
def affineAdj : ((denseRestriction (X := X) A).functor ⋙
      (affineComposite G).sheafPullback A _ _) ⊣
      G.sheafPushforwardContinuous A X.smallEtaleTopology Z.smallEtaleTopology := by
  let E := denseRestriction (X := X) A
  let Q := G.sheafPushforwardContinuous A X.smallEtaleTopology Z.smallEtaleTopology
  have e : (affineComposite G).sheafPushforwardContinuous A _ _ ≅ Q ⋙ E.functor :=
    (Functor.sheafPushforwardContinuousComp (Scheme.AffineEtale.Spec X) G A _ _ _).symm
  let r : ((affineComposite G).sheafPushforwardContinuous A _ _) ⋙ E.inverse ≅ Q :=
    Functor.isoWhiskerRight e E.inverse ≪≫ Functor.associator Q E.functor E.inverse ≪≫
      Functor.isoWhiskerLeft Q E.unitIso.symm ≪≫ Functor.rightUnitor Q
  exact (E.toAdjunction.comp ((affineComposite G).sheafAdjunctionContinuous A _ _)).ofNatIsoRight r

end Dense

open ClosedImmersionDirectImage

section SchemeInverse
variable {X Z : Scheme.{u}} (i : Z ⟶ X)
variable (A : Type w) [Category.{u} A]
  {FA : A → A → Type*} {CA : A → Type u}
  [instFL : ∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [instCC : ConcreteCategory.{u} A FA]
  [instPL : PreservesLimits (forget A)] [instColim : HasColimits A] [instLim : HasLimits A]
  [instRef : (forget A).ReflectsIsomorphisms] [instFC : PreservesFilteredColimitsOfSize.{u,u} (forget A)]

/-- Actual small étale inverse image, constructed in the original coefficient universe. -/
abbrev etaleInverseImage : Sheaf X.smallEtaleTopology A ⥤ Sheaf Z.smallEtaleTopology A :=
  (denseRestriction (X := X) A).functor ⋙
    (affineComposite (etaleBase i)).sheafPullback A _ _

/-- The adjunction with the native direct image. -/
def etaleInverseAdjunction : etaleInverseImage i A ⊣ etaleDirectImage i :=
  affineAdj (etaleBase i) A


open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleExtensionByZero

/-- For an étale morphism inverse image is naturally the genuine site restriction. -/
def etaleInverseRestrictionIso [Etale i] :
    etaleInverseImage i A ≅ (postcomposeEtale i).sheafPushforwardContinuous A
      Z.smallEtaleTopology X.smallEtaleTopology := by
  let a : postcomposeEtale i ⊣ etaleBase i :=
    MorphismProperty.Over.mapPullbackAdj (@Etale : MorphismProperty Scheme.{u}) ⊤ i
      (show Etale i from inferInstance) trivial
  exact (etaleInverseAdjunction i A).leftAdjointUniq
    (a.sheafPushforwardContinuous Z.smallEtaleTopology X.smallEtaleTopology)

section Geometric
variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ Z)

/-- Inverse image at a geometric point has the original stalk at its composite. -/
def etaleInverseStalkIso :
    etaleInverseImage i A ⋙ (Scheme.pointSmallEtale z).sheafFiber ≅
    (Scheme.pointSmallEtale (z ≫ i)).sheafFiber :=
  TruthMines.Core.CategoryTheory.PointInverseImage.invStalkIso (etaleBase i) _ _ (pointBaseFiberIso i z) (etaleInverseAdjunction i A)

end Geometric
end SchemeInverse
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleInverseImage
