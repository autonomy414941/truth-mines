module

public import TruthMines.Core.Geometry.Hodge.HKR.AtiyahDenseScalarChange
public import TruthMines.Core.Geometry.Hodge.HKR.GeometricAtiyahRealizedJet

/-! # Ambient realization of jets with arbitrary coefficients
Restriction along the *entire* ring quotient commutes with sheafification;
the right scalar extension is never replaced by the left endpoint.
-/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Functor AlgebraicGeometry Opposite TopologicalSpace
namespace TruthMines.Core.Geometry.Hodge.Hochschild.Atiyah
open ZariskiHKR GlobalHKR ZariskiHKR.DenseModuleSite
universe u
variable {X S : Scheme.{u}} (f : X ⟶ S) [IsAffine S] [IsSeparated f]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev ordinaryJetModuleRing :=
  (sheafCompose (Opens.grothendieckTopology X) (forget₂ CommRingCat RingCat)).obj (sourceJetRing f)

abbrev basisJetModuleRing := smallRing (J := Scheme.AffineZariskiSite.grothendieckTopology X)
  (Scheme.AffineZariskiSite.toOpensFunctor X) (ordinaryJetModuleRing f)

abbrev basisJetModuleMap : siteJetRings f ⋙ forget₂ CommRingCat RingCat ⟶ (basisJetModuleRing f).obj :=
  whiskerRight (siteGeometricJetsIso f).inv (forget₂ CommRingCat RingCat)

instance : IsIso (basisJetModuleMap f) := by unfold basisJetModuleMap; infer_instance

abbrev jetModuleSheafification :=
  PresheafOfModules.sheafification.{u} (R := basisJetModuleRing f) (basisJetModuleMap f) ⋙
    (denseModuleSheafEquiv (J := Scheme.AffineZariskiSite.grothendieckTopology X)
      (Scheme.AffineZariskiSite.toOpensFunctor X) (ordinaryJetModuleRing f)).functor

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

end TruthMines.Core.Geometry.Hodge.Hochschild.Atiyah
