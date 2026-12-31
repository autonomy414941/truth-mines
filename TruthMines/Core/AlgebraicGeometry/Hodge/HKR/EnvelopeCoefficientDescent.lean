module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.GeometricEnvelopeModuleSite

/-! # The actual diagonal coefficients on the affine basis

The source resolution is for exactly the sheaf module on the geometric
diagonal. The compatibility below holds for arbitrary coefficients and
is natural, not a quasi-coherent approximation.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped AlgebraicGeometry

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR

open ZariskiHKR
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X S : Scheme.{u}} (f : X ⟶ S)

abbrev ordinaryChartSections (X : Scheme.{u}) :
    X.Modules ⥤ PresheafOfModulesOfCommRing.{u} (siteRings X) :=
  (ordinaryModuleEquiv X).inverse ⋙ SheafOfModules.forget _

abbrev restrictSiteFold := PresheafOfModulesOfCommRing.restrictScalars.{u} (siteFoldRings f)

/-- The actual geometric restriction of coefficients and restriction of
chart sections along multiplication commute by the canonical identity
on additive sections. -/
def geometricCoefficientSectionsIso :
    envelopeRestriction f ⋙ geometricEnvelopeSections f ≅ ordinaryChartSections X ⋙ restrictSiteFold f :=
  NatIso.ofComponents (fun M => PresheafOfModules.isoMk (fun U =>
    ModuleCat.isoMk (Iso.refl _) (fun r => by
      ext x
      let V := (basisOpposite X).obj U
      let t := (siteEnvelopeUnit f).app U r
      have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (siteEnvelopeUnit_multiplication f) U) r
      have h₂ := ConcreteCategory.congr_hom
        (congrArg (fun g : diagonalEnvelopeSheaf f ⟶ X.sheaf => g.hom.app V)
          (geometricEnvelope_multiplication f)) t
      exact congrArg (fun a : (siteRings X).obj U => a • (show M.val.obj V from x))
        (h₁.symm.trans h₂.symm))) (fun {_ _} _ => by rfl)) (fun {_ _} _ => by rfl)

/-- The actual degree-zero augmentation module is the ordinary structure
module, restricted through the multiplication of the affine section rings. -/
def diagramAugmentationCoefficientIso :
    (diagramBimoduleAugmented (siteChartDiagram f)).right ≅
      (restrictSiteFold f).obj ((ordinaryChartSections X).obj (SheafOfModules.unit X.ringCatSheaf)) :=
  PresheafOfModules.isoMk (fun U => ModuleCat.isoMk (Iso.refl _) (fun r => by
    ext x
    let A := barChartAlgebra f U.unop
    let F := forget₂ (CommAlgCat (baseGlobalSections S)) CommRingCat
    have h : (F.map (SignedBar.diagonalMap A)).hom = SignedBar.envelopeMultiplication A :=
      SignedBar.diagonalMap_ringHom A
    exact congrArg (fun a : A => a * (show A from x)) (DFunLike.congr_fun h r).symm))
    (fun {_ _} _ => by rfl)

/-- Sheafification of the augmentation is canonically the actual geometric
coefficient, not a sheaf with merely isomorphic stalks. -/
def sheafifiedDiagonalAugmentationIso :
    (geometricEnvelopeSheafification f).obj (diagramBimoduleAugmented (siteChartDiagram f)).right ≅
      (envelopeRestriction f).obj (SheafOfModules.unit X.ringCatSheaf) := by
  let O := SheafOfModules.unit X.ringCatSheaf
  let E := (geometricCoefficientSectionsIso f).app O
  let a := geometricEnvelopeSheafificationAdj f
  have : IsIso (a.counit.app ((envelopeRestriction f).obj O)) := by
    change IsIso (((PresheafOfModules.sheafificationAdjunction (R := basisEnvelopeModuleRing f)
      (basisEnvelopeModuleMap f)).comp (envelopeModuleEquivalence f).toAdjunction).counit.app _)
    rw [Adjunction.comp_counit_app]
    infer_instance
  exact (geometricEnvelopeSheafification f).mapIso
    (diagramAugmentationCoefficientIso f ≪≫ E.symm) ≪≫ asIso (a.counit.app _)

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR
