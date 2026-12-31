module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.AtiyahDerivedExteriorProjection

/-! # The original exterior coefficient identifies the two ordinary adjoints
The isomorphism is obtained from sheafification and its genuine counit.
No derived equivalence is used to define an extension or its endpoint.
-/
@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry HomologicalComplex
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
open GlobalHKR ZariskiHKR
universe u
variable {X S : Scheme.{u}} (f : X ⟶ S) [IsAffine S] [Smooth f]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The exterior coefficient presheaf is already the sheaf on the affine
basis. Its canonical sheafification mate is therefore an isomorphism. -/
def ordinaryExteriorSectionIso (n : ℕ) :
    siteFormsPresheaf f n ≅ (ordinaryChartSections X).obj (ordinaryForms f n) := by
  let a := ordinaryCoefficientSectionAdj X
  let v : (ordinaryModuleSheafification X).obj (siteFormsPresheaf f n) ⟶
      ordinaryForms f n := (ordinarySignedExteriorTermIso f n).hom
  let ff := (ordinaryModuleEquiv X).fullyFaithfulInverse.comp (SheafOfModules.fullyFaithfulForget (siteRingSheaf X))
  letI : (ordinaryChartSections X).Faithful := ff.faithful
  letI : (ordinaryChartSections X).Full := ff.full
  let h := (SheafOfModules.forget (siteRingSheaf X)).mapIso
    ((ordinaryModuleEquiv X).unitIso.app (formsZariskiSheaf f n))
  have : IsIso (a.unit.app (siteFormsPresheaf f n)) := a.isIso_unit_app_of_iso h
  have : IsIso (a.homEquiv (siteFormsPresheaf f n) (ordinaryForms f n) v) := by
    rw [Adjunction.homEquiv_unit]
    have : IsIso v := inferInstanceAs (IsIso (ordinarySignedExteriorTermIso f n).hom)
    infer_instance
  exact asIso (a.homEquiv (siteFormsPresheaf f n) (ordinaryForms f n) v)

/-- The true exterior coefficient over the geometric tensor-envelope:
sheafify after chartwise restriction of scalars. -/
def envelopeExteriorEndpointIso (n : ℕ) :
    (geometricEnvelopeSheafification f).obj ((restrictSiteFold f).obj (siteFormsPresheaf f n)) ≅
      (envelopeRestriction f).obj (ordinaryForms f n) := by
  let a := geometricEnvelopeSheafificationAdj f
  let M := (envelopeRestriction f).obj (ordinaryForms f n)
  let t := (restrictSiteFold f).mapIso (ordinaryExteriorSectionIso f n) ≪≫
    ((geometricCoefficientSectionsIso f).app (ordinaryForms f n)).symm
  have : IsIso (a.counit.app M) := by
    change IsIso (((PresheafOfModules.sheafificationAdjunction (R := basisEnvelopeModuleRing f)
      (basisEnvelopeModuleMap f)).comp (envelopeModuleEquivalence f).toAdjunction).counit.app M)
    rw [Adjunction.comp_counit_app]
    infer_instance
  exact (geometricEnvelopeSheafification f).mapIso t ≪≫ asIso (a.counit.app M)

theorem exteriorEndpoint_adjoints (n : ℕ)
    {P : PresheafOfModulesOfCommRing.{u} (siteTensorEnvelope f)}
    (z : P ⟶ (restrictSiteFold f).obj (siteFormsPresheaf f n)) :
    (geometricEnvelopeSheafificationAdj f).homEquiv _ _
        ((geometricEnvelopeSheafification f).map z ≫ (envelopeExteriorEndpointIso f n).hom) ≫
      (geometricCoefficientSectionsIso f).hom.app (ordinaryForms f n) =
    (diagonalCoefficientAdj f).homEquiv _ _
      ((ordinaryModuleSheafification X).map
          (((diagramExtensionAdjunction (siteFoldRings f)).homEquiv _ _).symm z) ≫
        (ordinarySignedExteriorTermIso f n).hom) := by
  let a := geometricEnvelopeSheafificationAdj f
  let b := diagramExtensionAdjunction (siteFoldRings f)
  let c := ordinaryCoefficientSectionAdj X
  let k := (geometricCoefficientSectionsIso f).app (ordinaryForms f n)
  let v : (ordinaryModuleSheafification X).obj (siteFormsPresheaf f n) ⟶
      ordinaryForms f n := (ordinarySignedExteriorTermIso f n).hom
  let t := (restrictSiteFold f).map (c.homEquiv _ _ v) ≫ k.inv
  have ha : a.homEquiv _ _ (envelopeExteriorEndpointIso f n).hom = t := by
    change a.homEquiv _ _ ((geometricEnvelopeSheafification f).map t ≫ a.counit.app _) = t
    exact (a.homEquiv ((restrictSiteFold f).obj (siteFormsPresheaf f n))
      ((envelopeRestriction f).obj (ordinaryForms f n))).apply_symm_apply t
  change a.homEquiv _ _ (_ ≫ _) ≫ k.hom = _
  rw [a.homEquiv_naturality_left, ha]
  change (z ≫ (restrictSiteFold f).map (c.homEquiv _ _ v) ≫ k.inv) ≫ k.hom =
    (b.comp c).homEquiv _ _ ((ordinaryModuleSheafification X).map ((b.homEquiv _ _).symm z) ≫ v)
  rw [Adjunction.comp_homEquiv]
  change _ = b.homEquiv _ _ (c.homEquiv _ _
    ((ordinaryModuleSheafification X).map ((b.homEquiv _ _).symm z) ≫ v))
  rw [c.homEquiv_naturality_left, b.homEquiv_naturality_right, Equiv.apply_symm_apply]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
