module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.GeometricAtiyahRealization
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction

/-! # The realized scalar jet is the geometric first-neighborhood module -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open scoped TensorProduct ChangeOfRings MonoidalCategory
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
open ZariskiHKR GlobalHKR
universe u
variable {X S : Scheme.{u}} (f : X ⟶ S) [IsAffine S] [IsSeparated f]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Actual jets regarded as a sheaf over the two-endpoint tensor envelope. -/
abbrev envelopeGeometricJet :=
  (coefficientPushforward (𝟙 (X : TopCat)) (scalarMapOverId (envelopeToDiagonalGerms f))).obj
    (geometricGermJetModule f)

def actualJetChartUnitIso (U : X.AffineZariskiSite) :
    ((geometricEnvelopeSections f).obj (envelopeGeometricJet f)).obj (op U) ≅
      ((siteJetCoefficient f).obj (siteOrderedForms f 0)).obj (op U) := by
  let A := affineSectionRing U
  let J := (siteJetRings f).obj (op U)
  let q := (siteJetQuotientRings f).app (op U)
  let r := (siteJetRightRings f).app (op U)
  let i : jetsOver f U.toOpens ≅ J := siteJetChart f U
  let G := ((geometricEnvelopeSections f).obj (envelopeGeometricJet f)).obj (op U)
  let T := (ModuleCat.restrictScalars q.hom).obj (ModuleCat.of J J)
  let e : G ≅ T := ModuleCat.isoMk
    (((forget₂ CommRingCat RingCat) ⋙ (forget₂ RingCat Ab)).mapIso i) (fun a => by
      ext z
      let z' : jetsOver f U.toOpens := z
      let a' : (siteTensorEnvelope f).obj (op U) := a
      have ha := ConcreteCategory.congr_hom (NatTrans.congr_app (siteEnvelope_ambientJet f) (op U)) a'
      change q.hom a' * i.hom.hom z' = i.hom.hom (_ * z')
      rw [map_mul]
      exact congrArg (· * i.hom.hom z') ha.symm)
  letI : Algebra A J := r.hom.toAlgebra
  exact e ≪≫ (ModuleCat.restrictScalars q.hom).mapIso
    (TensorProduct.AlgebraTensorModule.rid A J J).symm.toModuleIso

theorem actualJetChartUnitIso_apply (U : X.AffineZariskiSite) (j : jetsOver f U.toOpens) :
    (actualJetChartUnitIso f U).hom j =
      siteJetTmul f (siteOrderedForms f 0) U ((siteJetChart f U).hom j) (1 : affineSectionRing U) := rfl

/-- The isomorphism from actual geometric jets into once-tensored site jets
carries a section to its tensor with 1. Hence it commutes with restrictions
as a morphism of the *full* envelope modules, not just on the right. -/
def actualJetUnitSectionsIso :
    (geometricEnvelopeSections f).obj (envelopeGeometricJet f) ≅
      (siteJetCoefficient f).obj (siteOrderedForms f 0) :=
  PresheafOfModules.isoMk (fun U => actualJetChartUnitIso f U.unop) (fun {U V} g => by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    let j : jetsOver f U.unop.toOpens := z
    have h := siteJetTmul_res f (siteOrderedForms f 0) g.unop
      ((siteJetChart f U.unop).hom j) (1 : affineSectionRing U.unop)
    have hn := ConcreteCategory.congr_hom ((siteGeometricJetsIso f).hom.naturality g) j
    change (actualJetChartUnitIso f V.unop).hom (((siteGeometricJetRings f).map g) j) =
      ((siteJetCoefficient f).obj (siteOrderedForms f 0)).map g ((actualJetChartUnitIso f U.unop).hom j)
    rw [actualJetChartUnitIso_apply, actualJetChartUnitIso_apply]
    refine (congrArg (fun x => siteJetTmul f (siteOrderedForms f 0) V.unop x (1 : affineSectionRing V.unop)) hn).trans ?_
    have h1 : (siteOrderedForms f 0).map g (1 : affineSectionRing U.unop) = (1 : affineSectionRing V.unop) :=
      ((siteRings X).map g).hom.map_one
    change siteJetTmul f (siteOrderedForms f 0) V.unop
      (((siteJetRings f).map g) ((siteJetChart f U.unop).hom j)) (1 : affineSectionRing V.unop) = _
    refine (congrArg (fun m => siteJetTmul f (siteOrderedForms f 0) V.unop
      (((siteJetRings f).map g) ((siteJetChart f U.unop).hom j)) m) h1.symm).trans h.symm)

/-- The geometric realization of the middle term for scalar coefficients
is the actual pushforward of the first infinitesimal neighborhood's structure
sheaf, not a replacement defined through HKR. -/
def realizedScalarJetIso :
    (realizeEnvelope f).obj ((siteJetCoefficient f).obj (siteOrderedForms f 0)) ≅ geometricPrincipalParts f := by
  let H := geometricEnvelopeSheafificationAdj f
  let M := envelopeGeometricJet f
  have : IsIso (H.counit.app M) := by
    change IsIso (((PresheafOfModules.sheafificationAdjunction (R := basisEnvelopeModuleRing f)
      (basisEnvelopeModuleMap f)).comp (envelopeModuleEquivalence f).toAdjunction).counit.app M)
    rw [Adjunction.comp_counit_app]
    infer_instance
  exact (realizeEnvelope f).mapIso (actualJetUnitSectionsIso f).symm ≪≫
    (localizeEnvelope f ⋙ pushAmbientGerms f).mapIso (asIso (H.counit.app M)) ≪≫
    (pushAmbientGerms f).mapIso (localizeGermIso f (geometricGermJetModule f)) ≪≫ geometricGermJetPushIso f

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
