module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.GeometricAtiyahRightPullback
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.GeometricAtiyahRealizedJet

/-! # The endpoints of a realized jet sequence are actual diagonal modules -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
open ZariskiHKR GlobalHKR ZariskiHKR.DenseModuleSite
universe u
variable {X S : Scheme.{u}} (f : X ⟶ S) [IsAffine S] [IsSeparated f]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev envelopeJetScalar : ordinaryEnvelopeModuleRing f ⟶ ordinaryJetModuleRing f :=
  (sheafCompose (Opens.grothendieckTopology X) (forget₂ CommRingCat RingCat)).map
    (envelopeToDiagonalGerms f ≫ germToSourceJetRing f)

abbrev germJetRestriction := SheafOfModules.restrictScalars.{u}
  ((sheafCompose (Opens.grothendieckTopology X) (forget₂ CommRingCat RingCat)).map (germToSourceJetRing f))

/-- Ring equality needed for linear sheafification, with both restrictions
induced from the actual ambient germ map into the nonreduced jet. -/
theorem envelopeJetScalarSquare :
    basisEnvelopeModuleMap f ≫ (((Scheme.AffineZariskiSite.toOpensFunctor X).sheafPushforwardContinuous
      RingCat (Scheme.AffineZariskiSite.grothendieckTopology X) (Opens.grothendieckTopology X)).map
      (envelopeJetScalar f)).hom =
      whiskerRight (siteJetQuotientRings f) (forget₂ CommRingCat RingCat) ≫ basisJetModuleMap f := by
  have h : siteEnvelopeUnit f ≫ whiskerLeft (basisOpposite X)
      ((envelopeToDiagonalGerms f ≫ germToSourceJetRing f).hom) =
      siteJetQuotientRings f ≫ (siteGeometricJetsIso f).inv := by
    rw [← siteEnvelope_ambientJet f]
    simp
  exact congrArg (fun m => whiskerRight m (forget₂ CommRingCat RingCat)) h

/-- Over the tensor envelope this scalar action really factors through the
ambient germs and their genuine quotient onto the jets. -/
def envelopeJetRestrictionIso (N : SheafOfModules.{u} (ordinaryJetModuleRing f)) :
    (SheafOfModules.restrictScalars (envelopeJetScalar f)).obj N ≅
      (coefficientPushforward (𝟙 (X : TopCat)) (scalarMapOverId (envelopeToDiagonalGerms f))).obj
        ((germJetRestriction f).obj N) :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso <| PresheafOfModules.isoMk
    (fun _ => ModuleCat.isoMk (Iso.refl _) (fun _ => by rfl)) (fun {_ _} _ => by rfl)

/-- Realizing arbitrary right-tensored jet coefficients on the actual
product equals taking their sheaf on the genuine thickening and extending
it from its support, with the nonreduced ambient action. -/
def realizeJetCoefficientIso (M : PresheafOfModulesOfCommRing.{u} (siteRings X)) :
    (realizeEnvelope f).obj ((siteJetCoefficient f).obj M) ≅
    (pushAmbientGerms f).obj ((germJetRestriction f).obj ((jetModuleSheafification f).obj
      ((diagramExtension (siteJetRightRings f)).obj M))) := by
  let C := (diagramExtension (siteJetRightRings f)).obj M
  let N := (jetModuleSheafification f).obj C
  let v := denseSheafifyRestrictedIso (J := Scheme.AffineZariskiSite.grothendieckTopology X)
    (Scheme.AffineZariskiSite.toOpensFunctor X) (envelopeJetScalar f)
      (basisEnvelopeModuleMap f) (basisJetModuleMap f)
      (whiskerRight (siteJetQuotientRings f) (forget₂ CommRingCat RingCat)) (envelopeJetScalarSquare f) C
  exact (localizeEnvelope f ⋙ pushAmbientGerms f).mapIso (v ≪≫ envelopeJetRestrictionIso f N) ≪≫
    (pushAmbientGerms f).mapIso (localizeGermIso f ((germJetRestriction f).obj N))

/-- The enveloping-bar jet with arbitrary coefficients realizes on the
ambient product to pullback by the second endpoint followed by the actual
geometric first-neighborhood scalar action and direct image from its support. -/
def realizedRightJetIso (M : PresheafOfModulesOfCommRing.{u} (siteRings X)) :
    (realizeEnvelope f).obj ((siteJetCoefficient f).obj M) ≅
    (pushAmbientGerms f).obj ((germJetRestriction f).obj
      ((pullRightJet f).obj ((ordinaryModuleSheafification X).obj M))) :=
  realizeJetCoefficientIso f M ≪≫
    (germJetRestriction f ⋙ pushAmbientGerms f).mapIso ((jetRightExtensionIso f).app M)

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

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
