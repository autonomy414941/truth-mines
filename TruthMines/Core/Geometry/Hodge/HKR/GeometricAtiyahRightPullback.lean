module

public import TruthMines.Core.Geometry.Hodge.HKR.GeometricAtiyahJetSheaf
public import TruthMines.Core.Geometry.Hodge.HKR.GeometricDerivedCoefficientChange
public import Mathlib.CategoryTheory.Adjunction.Unique

/-! # Right-coefficient base change to the genuine infinitesimal neighborhood
A section on the source acts by the second scheme projection before
sheafification. The proof identifies the two right adjoints; in particular
it does not claim that tensor and sections commute on arbitrary opens.
-/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Functor AlgebraicGeometry Opposite TopologicalSpace
namespace TruthMines.Core.Geometry.Hodge.Hochschild.Atiyah
open ZariskiHKR GlobalHKR ZariskiHKR.DenseModuleSite
universe u
variable {X S : Scheme.{u}} (f : X ⟶ S) [IsAffine S] [IsSeparated f]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Second (not first) structural homomorphism into the nonreduced ring. -/
def sourceToRightJetRing : X.sheaf ⟶ sourceJetRing f := ⟨(firstJetRight f).c⟩

abbrev pullRightJet := coefficientPullback (𝟙 (X : TopCat)) (scalarMapOverId (sourceToRightJetRing f))
abbrev restrictRightJet := coefficientPushforward (𝟙 (X : TopCat)) (scalarMapOverId (sourceToRightJetRing f))

abbrev jetChartSections := (denseModuleSheafEquiv (J := Scheme.AffineZariskiSite.grothendieckTopology X)
    (Scheme.AffineZariskiSite.toOpensFunctor X) (ordinaryJetModuleRing f)).inverse ⋙
  SheafOfModules.forget _ ⋙ PresheafOfModules.restrictScalars (basisJetModuleMap f)

def jetChartSectionAdj : jetModuleSheafification f ⊣ jetChartSections f :=
  (PresheafOfModules.sheafificationAdjunction (R := basisJetModuleRing f) (basisJetModuleMap f)).comp
    (denseModuleSheafEquiv (J := Scheme.AffineZariskiSite.grothendieckTopology X)
      (Scheme.AffineZariskiSite.toOpensFunctor X) (ordinaryJetModuleRing f)).toAdjunction

/-- The two right adjoints act on exactly the same underlying sections,
with the actual second endpoint acting through the jet-ring chart. -/
def jetRightSectionIso :
    jetChartSections f ⋙ PresheafOfModulesOfCommRing.restrictScalars.{u} (siteJetRightRings f) ≅
      restrictRightJet f ⋙ ordinaryChartSections X :=
  NatIso.ofComponents (fun N => PresheafOfModules.isoMk
    (fun U => ModuleCat.isoMk (Iso.refl _) (fun r => by
      ext z
      let V := U.unop.toOpens
      let i := siteJetChart f U.unop
      let r' : affineSectionRing U.unop := r
      have hr : i.inv.hom (((siteJetRightRings f).app U) r') = rightScalars f V r' := by
        apply (ConcreteCategory.bijective_of_isIso i.hom).injective
        change i.hom (i.inv _) = _
        rw [← ConcreteCategory.comp_apply, Iso.inv_hom_id]
        exact (siteJetChart_right f U.unop r').symm
      exact congrArg (fun b : jetsOver f V => b • (show N.val.obj (op V) from z)) hr.symm))
    (fun {_ _} _ => by rfl)) (fun {_ _} _ => by rfl)

/-- The two whole coefficient-extension functors (for arbitrary input
modules) agree canonically and naturally on the true thickening. -/
def jetRightExtensionIso :
    diagramExtension (siteJetRightRings f) ⋙ jetModuleSheafification f ≅
      ordinaryModuleSheafification X ⋙ pullRightJet f := by
  let a := (diagramExtensionAdjunction (siteJetRightRings f)).comp (jetChartSectionAdj f)
  let b : pullRightJet f ⊣ restrictRightJet f := SheafOfModules.pullbackPushforwardAdjunction _
  exact Adjunction.leftAdjointUniq (a.ofNatIsoRight (jetRightSectionIso f))
    ((ordinaryCoefficientSectionAdj X).comp b)

/-- The enveloping-bar jet with arbitrary coefficients realizes on the
ambient product to pullback by the second endpoint followed by the actual
geometric first-neighborhood scalar action and direct image from its support. -/
def realizedRightJetIso (M : PresheafOfModulesOfCommRing.{u} (siteRings X)) :
    (realizeEnvelope f).obj ((siteJetCoefficient f).obj M) ≅
    (pushAmbientGerms f).obj ((germJetRestriction f).obj
      ((pullRightJet f).obj ((ordinaryModuleSheafification X).obj M))) :=
  realizeJetCoefficientIso f M ≪≫
    (germJetRestriction f ⋙ pushAmbientGerms f).mapIso ((jetRightExtensionIso f).app M)

end TruthMines.Core.Geometry.Hodge.Hochschild.Atiyah
