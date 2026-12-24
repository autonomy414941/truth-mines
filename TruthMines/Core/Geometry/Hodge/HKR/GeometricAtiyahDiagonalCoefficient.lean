module

public import TruthMines.Core.Geometry.Hodge.HKR.GeometricAtiyahRightPullback

/-! # The endpoints of a realized jet sequence are actual diagonal modules -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
namespace TruthMines.Core.Geometry.Hodge.Hochschild.Atiyah
open ZariskiHKR GlobalHKR ZariskiHKR.DenseModuleSite
universe u
variable {X S : Scheme.{u}} (f : X ⟶ S) [IsAffine S] [IsSeparated f]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev envelopeFoldScalar : ordinaryEnvelopeModuleRing f ⟶ X.ringCatSheaf :=
  (sheafCompose (Opens.grothendieckTopology X) (forget₂ CommRingCat RingCat)).map (sheafFold f)

def foldGermRestrictionIso (N : X.Modules) :
    (SheafOfModules.restrictScalars (envelopeFoldScalar f)).obj N ≅ (envelopeRestriction f).obj N :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso <| PresheafOfModules.isoMk
    (fun U => ModuleCat.isoMk (Iso.refl _) (fun b => by
      ext z
      have h := congrArg (fun t : diagonalEnvelopeSheaf f ⟶ X.sheaf => t.hom.app U)
        (geometricEnvelope_multiplication f)
      exact congrArg (fun a : X.presheaf.obj U => a • (show N.val.obj U from z))
        (ConcreteCategory.congr_hom h (show (diagonalEnvelopeSheaf f).obj.obj U from b))))
    (fun {_ _} _ => by rfl)

theorem envelopeFoldScalarSquare :
    basisEnvelopeModuleMap f ≫ (((Scheme.AffineZariskiSite.toOpensFunctor X).sheafPushforwardContinuous
      RingCat (Scheme.AffineZariskiSite.grothendieckTopology X) (Opens.grothendieckTopology X)).map
      (envelopeFoldScalar f)).hom =
      whiskerRight (siteFoldRings f) (forget₂ CommRingCat RingCat) ≫ 𝟙 ((siteRingSheaf X).obj) := by
  apply NatTrans.ext
  funext U
  apply RingCat.hom_ext
  ext b
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (siteEnvelopeUnit_multiplication f) U) b

set_option maxHeartbeats 1200000 in
/-- For arbitrary site coefficients, affine sheafification and scalar
folding followed by realization give the standard geometric diagonal
pushforward of the associated ordinary module. -/
def realizedDiagonalCoefficientIso (M : PresheafOfModulesOfCommRing.{u} (siteRings X)) :
    (realizeEnvelope f).obj ((restrictSiteFold f).obj M) ≅
      (diagonalPushforward f).obj ((ordinaryModuleSheafification X).obj M) := by
  let P := (ordinaryModuleSheafification X).obj M
  let a := denseSheafifyRestrictedIso (J := Scheme.AffineZariskiSite.grothendieckTopology X)
    (Scheme.AffineZariskiSite.toOpensFunctor X) (envelopeFoldScalar f)
    (basisEnvelopeModuleMap f) (𝟙 ((siteRingSheaf X).obj))
    (whiskerRight (siteFoldRings f) (forget₂ CommRingCat RingCat)) (envelopeFoldScalarSquare f) M
  exact (localizeEnvelope f ⋙ pushAmbientGerms f).mapIso (a ≪≫ foldGermRestrictionIso f P) ≪≫
    (pushAmbientGerms f).mapIso (localizeGermIso f ((germRestriction (pullback.diagonal f)).obj P)) ≪≫
    (schemeGermPushIso (pullback.diagonal f)).app P

end TruthMines.Core.Geometry.Hodge.Hochschild.Atiyah
