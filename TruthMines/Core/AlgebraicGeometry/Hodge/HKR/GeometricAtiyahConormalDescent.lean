module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.GeometricAtiyahConormal
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.OrdinaryZariskiHKR

/-! # Descent of the conormal map itself on the ordinary Zariski site

The endpoint maps are restrictions of scheme morphisms. Consequently the
universal linearizations commute with restriction of differentials, before
taking any derived functor or extension class.
-/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
open ZariskiHKR
universe u
variable {X S : Scheme.{u}} (f : X ⟶ S)

abbrev jetRes {V W : X.Opens} (i : V ≤ W) : jetsOver f W ⟶ jetsOver f V :=
  (geometricFirstNeighborhood f).presheaf.map
    (homOfLE (show firstJetRight f ⁻¹ᵁ V ≤ firstJetRight f ⁻¹ᵁ W from fun _ hx => i hx)).op

@[reassoc] theorem leftScalars_res [IsSeparated f] {V W : X.Opens} (i : V ≤ W) :
    leftScalars f W ≫ jetRes f i = X.presheaf.map (homOfLE i).op ≫ leftScalars f V := by
  simp only [leftScalars, jetRes, Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]

@[reassoc] theorem rightScalars_res {V W : X.Opens} (i : V ≤ W) :
    rightScalars f W ≫ jetRes f i = X.presheaf.map (homOfLE i).op ≫ rightScalars f V := by
  simp only [rightScalars, Scheme.Hom.app_eq_appLE, jetRes, Scheme.Hom.map_appLE,
    Scheme.Hom.appLE_map]

@[reassoc] theorem jetReduction_res {V W : X.Opens} (i : V ≤ W) :
    jetRes f i ≫ jetReduction f V = jetReduction f W ≫ X.presheaf.map (homOfLE i).op := by
  simp only [jetReduction, jetRes, Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]

theorem geometricDifference_res [IsSeparated f] {V W : X.Opens} (i : V ≤ W) (a : Γ(X, W)) :
    jetRes f i (geometricDifference f W a).val =
      (geometricDifference f V (X.presheaf.map (homOfLE i).op a)).val := by
  change jetRes f i (leftScalars f W a - rightScalars f W a) = _
  rw [map_sub]
  exact congrArg₂ (· - ·) (ConcreteCategory.congr_hom (leftScalars_res f i) a)
    (ConcreteCategory.congr_hom (rightScalars_res f i) a)

/-- Push first-neighborhood sections to the source using its right endpoint. -/
abbrev rightJets : X.Modules :=
  (Scheme.Modules.pushforward (firstJetRight f)).obj
    (SheafOfModules.unit (geometricFirstNeighborhood f).ringCatSheaf)

/-- The component of the actual injection, on a small affine chart, written
as a morphism to the genuine pushforward module. -/
def chartConormalInclusion [IsSeparated f] (U : X.AffineZariskiSite) :
    (siteDifferentials f).obj (op U) ⟶ (rightJets f).val.obj (op U.toOpens) := by
  let := siteGroundAlgebra f U
  let := jetRightAlgebra f U.toOpens
  let := jetGroundAlgebra f U.toOpens
  let := jetGroundTower f U.toOpens
  change ModuleCat.of (affineSectionRing U) Ω[affineSectionRing U⁄baseGlobalSections S] ⟶
    ModuleCat.of (affineSectionRing U) (jetsOver f U.toOpens)
  exact ModuleCat.ofHom (X := ModuleCat.of (affineSectionRing U) Ω[affineSectionRing U⁄baseGlobalSections S])
    (Y := ModuleCat.of (affineSectionRing U) (jetsOver f U.toOpens))
    (((RingHom.ker (jetReduction f U.toOpens).hom).restrictScalars (affineSectionRing U)).subtype.comp
      (conormalOnSections f U.toOpens))

open PresheafOfModulesOfCommRing.DifferentialsConstruction

/-- All covectors glue, not just their local extension classes: both maps
are linear and agree on every universal differential. -/
theorem chartConormalInclusion_natural [IsSeparated f] {U V : X.AffineZariskiSite} (e : V ⟶ U) :
    (siteDifferentials f).map e.op ≫ (ModuleCat.restrictScalars (siteRes e).hom).map
      (chartConormalInclusion f V) =
      chartConormalInclusion f U ≫ (rightJets f).val.map
        ((Scheme.AffineZariskiSite.toOpensFunctor X).map e).op := by
  apply CommRingCat.KaehlerDifferential.ext
  intro a
  let i : V.toOpens ≤ U.toOpens := leOfHom ((Scheme.AffineZariskiSite.toOpensFunctor X).map e)
  let := siteGroundAlgebra f U
  let := siteGroundAlgebra f V
  change (conormalOnSections f V.toOpens (((siteDifferentials f).map e.op)
      (KaehlerDifferential.D (baseGlobalSections S) (affineSectionRing U) a))).1 =
    jetRes f i (conormalOnSections f U.toOpens (KaehlerDifferential.D (baseGlobalSections S) (affineSectionRing U) a)).1
  rw [show ((siteDifferentials f).map e.op) (KaehlerDifferential.D (baseGlobalSections S) (affineSectionRing U) a) =
      KaehlerDifferential.D (baseGlobalSections S) (affineSectionRing V) (siteRes e a) from
        relativeDifferentials'_map_d (siteGroundNat f) e.op a]
  exact (congrArg Subtype.val (conormalOnSections_D f V.toOpens (siteRes e a))).trans
    ((geometricDifference_res f i a).symm.trans (congrArg
      (fun z : RingHom.ker (jetReduction f U.toOpens).hom => jetRes f i z.1)
      (conormalOnSections_D f U.toOpens a).symm))

/-- Identify degree-one exterior forms with ordinary relative differentials
without a new model for one-forms. -/
def chartOneForm (U : X.AffineZariskiSite) :
    siteForms f 1 U ⟶ (siteDifferentials f).obj (op U) := by
  let := siteGroundAlgebra f U
  change siteForms f 1 U ⟶ ModuleCat.of (affineSectionRing U) Ω[affineSectionRing U⁄baseGlobalSections S]
  exact ModuleCat.ofHom (X := siteForms f 1 U)
    (Y := ModuleCat.of (affineSectionRing U) Ω[affineSectionRing U⁄baseGlobalSections S])
    (exteriorPower.oneEquiv (affineSectionRing U) Ω[affineSectionRing U⁄baseGlobalSections S]).toLinearMap

theorem chartOneForm_natural {U V : X.AffineZariskiSite} (e : V ⟶ U) :
    siteFormRes f e 1 ≫ (ModuleCat.restrictScalars (siteRes e).hom).map (chartOneForm f V) =
      chartOneForm f U ≫ (siteDifferentials f).map e.op := by
  let := siteGroundAlgebra f U
  let := siteGroundAlgebra f V
  apply ModuleCat.hom_ext
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  change exteriorPower.oneEquiv (affineSectionRing V) Ω[affineSectionRing V⁄baseGlobalSections S]
      (siteFormRes f e 1 (exteriorPower.ιMulti _ 1 v)) =
    ((siteDifferentials f).map e.op) (exteriorPower.oneEquiv (affineSectionRing U)
      Ω[affineSectionRing U⁄baseGlobalSections S] (exteriorPower.ιMulti _ 1 v))
  rw [siteFormRes_wedge, exteriorPower.oneEquiv_ιMulti]
  exact exteriorPower.oneEquiv_ιMulti (R := affineSectionRing V)
    (M := Ω[affineSectionRing V⁄baseGlobalSections S]) _

variable [IsSeparated f] [IsAffine S] [Smooth f]

/-- The actual underived map of sheaves on the affine basis, from existing
exterior one-forms to right jets. -/
def conormalBasisMap :
    formsZariskiSheaf f 1 ⟶ (ordinaryModuleEquiv X).inverse.obj (rightJets f) := by
  refine ⟨{ app := fun U => chartOneForm f U.unop ≫ chartConormalInclusion f U.unop
            naturality := ?_ }⟩
  intro U V e
  change siteFormRes f e.unop 1 ≫ (ModuleCat.restrictScalars (siteRes e.unop).hom).map
      (chartOneForm f V.unop ≫ chartConormalInclusion f V.unop) =
    (chartOneForm f U.unop ≫ chartConormalInclusion f U.unop) ≫
      (rightJets f).val.map ((Scheme.AffineZariskiSite.toOpensFunctor X).map e.unop).op
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have h₁ := ConcreteCategory.congr_hom (chartOneForm_natural f e.unop) x
  have h₂ := ConcreteCategory.congr_hom (chartConormalInclusion_natural f e.unop)
    ((chartOneForm f U.unop).hom x)
  exact (congrArg (fun y => (chartConormalInclusion f V.unop).hom y) h₁).trans h₂

/-- A morphism on ordinary Zariski opens, obtained by descent of the
endpoint difference itself and not from a family of local Ext classes. -/
def ordinaryConormalToRightJets : ordinaryForms f 1 ⟶ rightJets f :=
  (ordinaryModuleEquiv X).functor.map (conormalBasisMap f) ≫
    ((ordinaryModuleEquiv X).counitIso.app (rightJets f)).hom

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
