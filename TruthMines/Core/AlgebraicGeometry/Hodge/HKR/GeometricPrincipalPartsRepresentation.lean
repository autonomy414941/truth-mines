module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.AtiyahSheafOperatorRepresentation
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.GeometricAtiyahRightPullback

/-! # Geometric identification of the representing module of principal parts
Pull the coefficient module back using the genuine second endpoint of the
nonreduced diagonal, and read the result as a source module via the first.
-/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits AlgebraicGeometry Opposite
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
open ZariskiHKR GlobalHKR ZariskiHKR.DenseModuleSite
universe u
variable {X S : Scheme.{u}} (f : X ⟶ S) [IsSeparated f] [IsAffine S]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Over the common support of the two projections, the structural map
of the *first* projection acts through its actual map into the germ jet. -/
abbrev sourceToLeftJetRing : X.sheaf ⟶ sourceJetRing f := diagonalLeftGerm f ≫ germToSourceJetRing f

abbrev leftJetScalar := (sheafCompose (Opens.grothendieckTopology X) (forget₂ CommRingCat RingCat)).map
  (sourceToLeftJetRing f)
abbrev geometricLeftJets := pullRightJet f ⋙ SheafOfModules.restrictScalars.{u} (leftJetScalar f)
abbrev siteLeftJetMap := siteEnvelopeLeft f ≫ siteJetQuotientRings f

theorem leftJetScalarSquare :
    𝟙 ((siteRingSheaf X).obj) ≫ (((Scheme.AffineZariskiSite.toOpensFunctor X).sheafPushforwardContinuous
      RingCat (Scheme.AffineZariskiSite.grothendieckTopology X) (Opens.grothendieckTopology X)).map
      (leftJetScalar f)).hom = whiskerRight (siteLeftJetMap f) (forget₂ CommRingCat RingCat) ≫
      basisJetModuleMap f := by
  apply NatTrans.ext
  funext U
  apply RingCat.hom_ext
  ext a
  let i := siteJetChart f U.unop
  apply (ConcreteCategory.bijective_of_isIso i.hom).injective
  change i.hom.hom ((sourceToLeftJetRing f).hom.app (op U.unop.toOpens) a) =
    i.hom.hom (i.inv (((siteLeftJetMap f).app U) a))
  rw [leftGermJet, ← ConcreteCategory.comp_apply, Iso.inv_hom_id]
  exact siteJetChart_left f U.unop a

def ordinarySectionCounit (E : X.Modules) :
    (ordinaryModuleSheafification X).obj ((ordinaryChartSections X).obj E) ≅ E :=
  ordinaryAlreadySheafIso ((ordinaryModuleEquiv X).inverse.obj E) ≪≫ (ordinaryModuleEquiv X).counitIso.app E

set_option maxHeartbeats 1000000 in
/-- The actual representing functor on ordinary sheaves uses the true
first neighborhood and its two distinct projections. -/
def sheafPrincipalPartsGeometry (E : X.Modules) :
    (sheafPrincipalParts f).obj E ≅ (geometricLeftJets f).obj E := by
  let M := (ordinaryChartSections X).obj E
  let C := (diagramExtension (siteJetRightRings f)).obj M
  let v := denseSheafifyRestrictedIso (J := Scheme.AffineZariskiSite.grothendieckTopology X)
    (Scheme.AffineZariskiSite.toOpensFunctor X) (leftJetScalar f)
    (𝟙 ((siteRingSheaf X).obj)) (basisJetModuleMap f)
    (whiskerRight (siteLeftJetMap f) (forget₂ CommRingCat RingCat)) (leftJetScalarSquare f) C
  exact v ≪≫ (SheafOfModules.restrictScalars (leftJetScalar f)).mapIso ((jetRightExtensionIso f).app M) ≪≫
    (geometricLeftJets f).mapIso (ordinarySectionCounit E)

/-- Differential operators out of arbitrary coefficient sheaves can
therefore be represented using the independently defined geometric jets. -/
def geometricFirstJetHomEquiv (E F : X.Modules) :
    ((geometricLeftJets f).obj E ⟶ F) ≃ sheafFirstOperator f E F :=
  ((sheafPrincipalPartsGeometry f E).symm.homCongr (Iso.refl F)).trans (sheafFirstJetHomEquiv f E F)

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
