module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.CartesianTensorSheaves
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.GlobalSectionsAsExt
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.GeometricExtCoefficientNaturality
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction

/-! # Cohomology with coefficients dual to the differential forms

Tensoring by exterior forms and tensoring by their dual are adjoint in
both directions even on the category of *all* module sheaves. Hence
ordinary Ext from the exterior forms is represented by derived sections
of the tensor with their dual. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite MonoidalCategory
open scoped TensorProduct ZeroObject

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR

open ZariskiHKR

universe u
variable {X S : Scheme.{u}} (f : X ⟶ S) [IsAffine S] [Smooth f]

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem polyComparison (q : ℕ) {U V : X.AffineZariskiSiteᵒᵖ} (e : U ⟶ V) :
    IsIso (comparison (sitePolyDual f q) e) := by
  let := siteExtComparisonIso f q e
  exact cartesianComparison_of_iso (siteExtHKRIso f q) e

/-- Tensoring affine-chart sections with smooth exterior forms preserves the sheaf condition. -/
theorem formSheafPreserves (q : ℕ) :
    TensorPreservesSheaves (siteCommRingSheaf X) (siteFormsPresheaf f q) := by
  intro M
  exact tensor_isSheaf_of_projective _ M.val _ (fun {_ _} e => formsCompareIso f q e)
    (fun U => (siteFormsFiniteProjective f U.unop q).1)
    (fun U => (siteFormsFiniteProjective f U.unop q).2) M.isSheaf

private theorem polyFinite (q : ℕ) (U : X.AffineZariskiSiteᵒᵖ) :
    Module.Finite ((siteRings X).obj U) ((sitePolyDual f q).obj U) ∧
    Module.Projective ((siteRings X).obj U) ((sitePolyDual f q).obj U) := by
  let := (siteFormsFiniteProjective f U.unop q).1
  let := (siteFormsFiniteProjective f U.unop q).2
  change Module.Finite (affineSectionRing U.unop)
    (Module.Dual (affineSectionRing U.unop) (siteForms f q U.unop)) ∧
    Module.Projective (affineSectionRing U.unop)
    (Module.Dual (affineSectionRing U.unop) (siteForms f q U.unop))
  exact ⟨inferInstance, inferInstance⟩

private theorem polySheafPreserves (q : ℕ) :
    TensorPreservesSheaves (siteCommRingSheaf X) (sitePolyDual f q) := by
  intro M
  exact tensor_isSheaf_of_projective _ M.val _ (fun {_ _} e => polyComparison f q e)
    (fun U => (polyFinite f q U).1) (fun U => (polyFinite f q U).2) M.isSheaf

private abbrev formTensor (q : ℕ) :=
  chartSheafTensor (siteCommRingSheaf X) (siteFormsPresheaf f q) (formSheafPreserves f q)

private abbrev polyTensor (q : ℕ) :=
  chartSheafTensor (siteCommRingSheaf X) (sitePolyDual f q) (polySheafPreserves f q)

private def formPolyAdj (q : ℕ) : formTensor f q ⊣ polyTensor f q := by
  letI ff (U : X.AffineZariskiSiteᵒᵖ) : Module.Finite ((siteRings X).obj U)
    ((siteFormsPresheaf f q).obj U) := (siteFormsFiniteProjective f U.unop q).1
  letI fp (U : X.AffineZariskiSiteᵒᵖ) : Module.Projective ((siteRings X).obj U)
    ((siteFormsPresheaf f q).obj U) := (siteFormsFiniteProjective f U.unop q).2
  exact chartSheafTensorAdjunction _ _ _ _ _
    (cartesianTensorAdjunction (siteFormsPresheaf f q) (fun {_ _} e => formsCompareIso f q e))

private def polyFormAdj (q : ℕ) : polyTensor f q ⊣ formTensor f q := by
  letI ff (U : X.AffineZariskiSiteᵒᵖ) : Module.Finite ((siteRings X).obj U)
    ((siteFormsPresheaf f q).obj U) := (siteFormsFiniteProjective f U.unop q).1
  letI fp (U : X.AffineZariskiSiteᵒᵖ) : Module.Projective ((siteRings X).obj U)
    ((siteFormsPresheaf f q).obj U) := (siteFormsFiniteProjective f U.unop q).2
  letI df (U : X.AffineZariskiSiteᵒᵖ) : Module.Finite ((siteRings X).obj U)
    ((sitePolyDual f q).obj U) := (polyFinite f q U).1
  letI dp (U : X.AffineZariskiSiteᵒᵖ) : Module.Projective ((siteRings X).obj U)
    ((sitePolyDual f q).obj U) := (polyFinite f q U).2
  let a := cartesianTensorAdjunction (sitePolyDual f q) (fun {_ _} e => polyComparison f q e)
  let b := cartesianBidualIso (siteFormsPresheaf f q) (fun {_ _} e => formsCompareIso f q e) (fun {_ _} e => polyComparison f q e)
  exact chartSheafTensorAdjunction _ _ _ _ _ (a.ofNatIsoRight ((curriedTensor _).mapIso b.symm))

private def formTensorUnit (q : ℕ) :
    (formTensor f q).obj ((ordinaryModuleEquiv X).inverse.obj (SheafOfModules.unit X.ringCatSheaf)) ≅
      formsZariskiSheaf f q :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso (ρ_ (siteFormsPresheaf f q))

private def polyTensorComparison (q : ℕ) (M : X.Modules) :
    (ordinaryModuleEquiv X).functor.obj ((polyTensor f q).obj ((ordinaryModuleEquiv X).inverse.obj M)) ≅
      ordinaryTensor X (ordinaryPolyDual f q) M :=
  DenseModuleSite.denseTensorPresentation (Scheme.AffineZariskiSite.toOpensFunctor X)
    X.sheaf (sitePolyDualSheaf f q) ((ordinaryModuleEquiv X).inverse.obj M) (polySheafPreserves f q _) ≪≫
    ordinaryTensorIso X (Iso.refl _) ((ordinaryModuleEquiv X).counitIso.app M)

set_option maxHeartbeats 700000 in
private theorem polyTensorComparison_natural (q : ℕ) {M N : X.Modules} (k : M ⟶ N) :
    (ordinaryModuleEquiv X).functor.map ((polyTensor f q).map ((ordinaryModuleEquiv X).inverse.map k)) ≫
      (polyTensorComparison f q N).hom = (polyTensorComparison f q M).hom ≫
      DenseModuleSite.sheafTensorMap X.sheaf (𝟙 (ordinaryPolyDual f q)) k := by
  let E := ordinaryModuleEquiv X
  let G := Scheme.AffineZariskiSite.toOpensFunctor X
  let P := sitePolyDualSheaf f q
  let g := E.inverse.map k
  have hmap : (polyTensor f q).map g =
      DenseModuleSite.pointwiseTensorSheafMap (siteCommRingSheaf X) (𝟙 P) g
        (polySheafPreserves f q _) (polySheafPreserves f q _) := by
    apply SheafOfModules.Hom.ext
    exact (id_tensorHom (C := PresheafOfModulesOfCommRing (siteCommRingSheaf X).obj) P.val g.val).symm
  have h1 := DenseModuleSite.denseTensorPresentation_map G X.sheaf (𝟙 P) g
    (polySheafPreserves f q _) (polySheafPreserves f q _)
  let A := E.functor.obj P
  let L := DenseModuleSite.moduleSheafification X.sheaf
  have h2 : DenseModuleSite.sheafTensorMap X.sheaf (E.functor.map (𝟙 P)) (E.functor.map g) ≫
      (ordinaryTensorIso X (Iso.refl A) (E.counitIso.app N)).hom =
      (ordinaryTensorIso X (Iso.refl A) (E.counitIso.app M)).hom ≫
        DenseModuleSite.sheafTensorMap X.sheaf (𝟙 A) k := by
    change L.map (DenseModuleSite.sectionTensorMap X.sheaf (E.functor.map (𝟙 P)) (E.functor.map g)) ≫
        L.map (DenseModuleSite.sectionTensorMap X.sheaf (𝟙 A) (E.counit.app N)) =
      L.map (DenseModuleSite.sectionTensorMap X.sheaf (𝟙 A) (E.counit.app M)) ≫
        L.map (DenseModuleSite.sectionTensorMap X.sheaf (𝟙 A) k)
    rw [← L.map_comp, ← L.map_comp, DenseModuleSite.sectionTensorMap_comp, DenseModuleSite.sectionTensorMap_comp,
      E.functor.map_id, E.counit_naturality k]
  change E.functor.map ((polyTensor f q).map g) ≫ _ = _
  rw [hmap]
  exact ((show CommSq _ _ _ _ from ⟨h1⟩).vert_comp (show CommSq _ _ _ _ from ⟨h2⟩)).w

/-- Exterior forms are locally finite projective, so their Ext against any
module sheaf is ordinary sheaf cohomology with coefficients in the dual
exterior forms tensored with that module sheaf. -/
@[no_expose] def exteriorSheafExtToCohomology (q : ℕ) (M : X.Modules) (n : ℕ) :
    Abelian.Ext.{u} (ordinaryForms f q) M n ≃+
      ((ordinaryGlobalSections X).rightDerived n).obj (ordinaryTensor X (ordinaryPolyDual f q) M) := by
  let E := ordinaryModuleEquiv X
  letI : E.functor.Additive := Functor.additive_of_preserves_binary_products E.functor
  letI : E.inverse.Additive := Functor.additive_of_preserves_binary_products E.inverse
  letI : E.symm.functor.Additive := Functor.additive_of_preserves_binary_products E.symm.functor
  letI : E.symm.inverse.Additive := Functor.additive_of_preserves_binary_products E.symm.inverse
  let A := formTensor f q
  let B := polyTensor f q
  let adj : A ⊣ B := formPolyAdj f q
  let rev : B ⊣ A := polyFormAdj f q
  letI := adj.isLeftAdjoint
  letI := adj.isRightAdjoint
  letI := rev.isLeftAdjoint
  letI := rev.isRightAdjoint
  letI : A.Additive := Functor.additive_of_preserves_binary_products A
  letI : B.Additive := Functor.additive_of_preserves_binary_products B
  let U := SheafOfModules.unit X.ringCatSheaf
  let N := E.inverse.obj M
  let t := (((Abelian.extFunctor.{u} n).mapIso (formTensorUnit f q).op).app N).addCommGroupIsoToAddEquiv
  let c := ((Abelian.extFunctorObj.{u} U n).mapIso (polyTensorComparison f q M)).addCommGroupIsoToAddEquiv
  exact (E.toAdjunction.extEquiv (X := formsZariskiSheaf f q) (Y := M) (n := n)).trans <|
    t.trans <| (adj.extEquiv (X := E.inverse.obj U) (Y := N) (n := n)).trans <|
    (E.symm.toAdjunction.extEquiv (X := U) (Y := B.obj N) (n := n)).trans <|
    c.trans (structureSheafExtGlobalSections _ n)

set_option maxHeartbeats 750000 in
/-- The Ext-to-polyvector-cohomology comparison respects genuine, possibly
noninvertible coefficient maps. Its target map is obtained by first
sheafifying the ordinary tensor map and then taking derived sections. -/
theorem exteriorSheafExtToCohomology_postcomp (q : ℕ) {M N : X.Modules} (k : M ⟶ N)
    (n : ℕ) (x : Abelian.Ext.{u} (ordinaryForms f q) M n) :
    exteriorSheafExtToCohomology f q N n (x.comp (Abelian.Ext.mk₀ k) (add_zero n)) =
      ((ordinaryGlobalSections X).rightDerived n).map
        (DenseModuleSite.sheafTensorMap X.sheaf (𝟙 (ordinaryPolyDual f q)) k)
        (exteriorSheafExtToCohomology f q M n x) := by
  let E := ordinaryModuleEquiv X
  let : E.functor.Additive := Functor.additive_of_preserves_binary_products E.functor
  let : E.inverse.Additive := Functor.additive_of_preserves_binary_products E.inverse
  let : E.symm.functor.Additive := Functor.additive_of_preserves_binary_products E.symm.functor
  let : E.symm.inverse.Additive := Functor.additive_of_preserves_binary_products E.symm.inverse
  let A := formTensor f q
  let B := polyTensor f q
  let a : A ⊣ B := formPolyAdj f q
  let b : B ⊣ A := polyFormAdj f q
  let := a.isLeftAdjoint
  let := a.isRightAdjoint
  let := b.isLeftAdjoint
  let := b.isRightAdjoint
  let : A.Additive := Functor.additive_of_preserves_binary_products A
  let : B.Additive := Functor.additive_of_preserves_binary_products B
  let v := DenseModuleSite.sheafTensorMap X.sheaf (𝟙 (ordinaryPolyDual f q)) k
  let g := E.functor.map (B.map (E.inverse.map k))
  have sq : g ≫ (polyTensorComparison f q N).hom = (polyTensorComparison f q M).hom ≫ v :=
    polyTensorComparison_natural f q k
  simp only [exteriorSheafExtToCohomology, AddEquiv.trans_apply]
  erw [Adjunction.extEquiv_naturality_right₀.{u,u} E.toAdjunction (X := formsZariskiSheaf f q) x k]
  erw [extChangeFirst_natural (formTensorUnit f q) (E.inverse.map k) n]
  erw [Adjunction.extEquiv_naturality_right₀.{u,u} a (X := E.inverse.obj (SheafOfModules.unit X.ringCatSheaf))]
  erw [Adjunction.extEquiv_naturality_right₀.{u,u} E.symm.toAdjunction (X := SheafOfModules.unit X.ringCatSheaf)]
  erw [extChangeSecond_natural (polyTensorComparison f q M) (polyTensorComparison f q N)
    _ _ sq, structureSheafExtGlobalSections_postcomp]
  rfl

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR
