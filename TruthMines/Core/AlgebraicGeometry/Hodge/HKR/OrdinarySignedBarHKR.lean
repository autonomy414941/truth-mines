module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.ZariskiSignedComparison
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.OrdinaryZariskiHKR
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.CategoryTheory.Sites.LeftExact

/-!
# The ordinary sheafified signed Hochschild complex

Sheafify each term of the true signed Hochschild chains as modules
over the restricted structure sheaf and transfer to ordinary scheme
modules. This is the chain-sheaf of Weibel, *Cyclic homology for schemes*,
§1 (also Weibel–Geller, §4). The chain terms are sheaves of modules,
not assumed quasi-coherent; we do not first take homology or compute
hypercohomology.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory HomologicalComplex Opposite

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ZariskiHKR

open SignedBar

universe u

open Limits
open DenseModuleSite (moduleSheafification moduleSheafifyAdj)

abbrev barSiteSheafification (X : Scheme.{u}) :
    PresheafOfModulesOfCommRing.{u} (siteRings X) ⥤ SheafOfModules.{u} (siteRingSheaf X) :=
  moduleSheafification (siteCommRingSheaf X)

/-- Exact module sheafification on the affine basis followed by the canonical
comparison with ordinary open sets. -/
def ordinaryModuleSheafification (X : Scheme.{u}) :
    PresheafOfModulesOfCommRing (siteRings X) ⥤ X.Modules :=
  barSiteSheafification X ⋙ (ordinaryModuleEquiv X).functor

instance ordinaryModuleSheafification_additive (X : Scheme.{u}) :
    (ordinaryModuleSheafification X).Additive := by
  let : (barSiteSheafification X).Additive :=
    (moduleSheafifyAdj (siteCommRingSheaf X)).left_adjoint_additive
  let : (ordinaryModuleEquiv X).functor.Additive :=
    (ordinaryModuleEquiv X).functor.additive_of_preserves_binary_products
  unfold ordinaryModuleSheafification
  infer_instance

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- The genuine signed Hochschild chain complex in ordinary structure-sheaf modules. -/
def ordinarySignedBar : ChainComplex X.Modules ℕ :=
  ((ordinaryModuleSheafification X).mapHomologicalComplex (ComplexShape.down ℕ)).obj
    (siteSignedBar f)

section Ordinary

variable (X)

instance ordinaryModuleSheafification_limits :
    PreservesFiniteLimits (ordinaryModuleSheafification X) := by
  have : PreservesFiniteLimits (barSiteSheafification X) :=
    DenseModuleSite.moduleSheafification_preservesFiniteLimits (siteCommRingSheaf X)
  exact comp_preservesFiniteLimits _ _

instance ordinaryModuleSheafification_leftAdjoint :
    (ordinaryModuleSheafification X).IsLeftAdjoint := by
  unfold ordinaryModuleSheafification
  have : (barSiteSheafification X).IsLeftAdjoint :=
    DenseModuleSite.moduleSheafification_isLeftAdjoint (siteCommRingSheaf X)
  infer_instance

end Ordinary

/-- The ordinary module-sheaf complex with zero differential obtained from the
exterior forms on the affine basis. -/
def ordinarySignedExterior : ChainComplex X.Modules ℕ :=
  ((ordinaryModuleSheafification X).mapHomologicalComplex (ComplexShape.down ℕ)).obj
    (siteExteriorComplex f)

variable [Fact (IsField (baseGlobalSections S))] [CharZero (baseGlobalSections S)]

/-- The actual ordinary HKR sheaf chain map, obtained by sheafifying the signed map. -/
def ordinarySignedBarHKR :
    ordinarySignedBar f ⟶ ordinarySignedExterior f :=
  ((ordinaryModuleSheafification X).mapHomologicalComplex (ComplexShape.down ℕ)).map
    (siteSignedComparison f)

variable [IsAffine S] [Smooth f]

/-- The signed normalized HKR comparison is a quasi-isomorphism of ordinary
structure-sheaf module complexes in every degree. -/
theorem ordinarySignedBarHKR_quasiIso : QuasiIso (ordinarySignedBarHKR f) := by
  have : QuasiIso (siteSignedComparison f) := siteSignedComparison_quasiIso f
  exact HomologicalComplex.quasiIso_map_of_preservesHomology (siteSignedComparison f)
    (ordinaryModuleSheafification X)

open CategoryTheory.Preadditive

set_option backward.isDefEq.respectTransparency false in
/-- Sheafification followed by the ordinary-site equivalence returns the
existing ordinary sheaf when the input was already a sheaf. -/
def ordinaryAlreadySheafIso (M : SheafOfModules (siteRingSheaf X)) :
    (ordinaryModuleSheafification X).obj M.val ≅ (ordinaryModuleEquiv X).functor.obj M := by
  let a := moduleSheafifyAdj (siteCommRingSheaf X)
  exact (ordinaryModuleEquiv X).functor.mapIso (asIso (a.counit.app M))

set_option backward.isDefEq.respectTransparency false in
/-- The counit comparison intertwines genuine morphisms of module sheaves. -/
theorem ordinaryAlreadySheafIso_naturality {M N : SheafOfModules (siteRingSheaf X)}
    (g : M ⟶ N) :
    (ordinaryModuleSheafification X).map g.val ≫ (ordinaryAlreadySheafIso N).hom =
      (ordinaryAlreadySheafIso M).hom ≫ (ordinaryModuleEquiv X).functor.map g := by
  let a := moduleSheafifyAdj (siteCommRingSheaf X)
  let E := (ordinaryModuleEquiv X).functor
  let L := barSiteSheafification X
  change E.map (L.map g.val) ≫ E.map (a.counit.app N) =
    E.map (a.counit.app M) ≫ E.map g
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (fun k => E.map k) (a.counit.naturality g)

/-- Degree terms of the ordinary exterior complex are the pre-existing actual
exterior Kähler module sheaves, by the sheafification counit. -/
def ordinarySignedExteriorTermIso (n : ℕ) :
    (ordinarySignedExterior f).X n ≅ ordinaryForms f n :=
  ordinaryAlreadySheafIso (formsZariskiSheaf f n)

/-- Identify the homology of the sheafified zero-differential complex with
the corresponding ordinary exterior Kähler sheaf. -/
def ordinarySignedExteriorHomology (n : ℕ) :
    (ordinarySignedExterior f).homology n ≅ ordinaryForms f n :=
  ((siteExteriorComplex f).sc n).mapHomologyIso (ordinaryModuleSheafification X) ≪≫
    (ordinaryModuleSheafification X).mapIso (siteExteriorHomologyIso f n) ≪≫
    ordinarySignedExteriorTermIso f n

/-- The native ordinary Tor sheaf identifies with the homology of the actual
ordinary signed Hochschild complex through its independently specified
affine bar-resolution isomorphisms. -/
def ordinaryNativeToSignedBar (n : ℕ) :
    ordinaryTor f n ≅ (ordinarySignedBar f).homology n :=
  (ordinaryAlreadySheafIso (nativeZariskiSheaf f n)).symm ≪≫
    (ordinaryModuleSheafification X).mapIso (siteSignedNativeIso f n) ≪≫
    (((siteSignedBar f).sc n).mapHomologyIso (ordinaryModuleSheafification X)).symm

set_option backward.isDefEq.respectTransparency false in
/-- On ordinary homology sheaves the actual normalized Hochschild chain map
is the intrinsic diagonal-Tor HKR isomorphism, multiplied by the degree sign. -/
theorem ordinarySignedBarHKR_on_native (n : ℕ) :
    (ordinaryNativeToSignedBar f n).hom ≫ homologyMap (ordinarySignedBarHKR f) n ≫
      (ordinarySignedExteriorHomology f n).hom =
        (-1 : ℤ) ^ n • (ordinaryHKRIso f n).hom := by
  let F := ordinaryModuleSheafification X
  let C := siteSignedBar f
  let D := siteExteriorComplex f
  let t := siteSignedComparison f
  let g := ordinarySignedBarHKR f
  let a := (C.sc n).mapHomologyIso F
  let b := (D.sc n).mapHomologyIso F
  let cN := ordinaryAlreadySheafIso (nativeZariskiSheaf f n)
  let cD := ordinarySignedExteriorTermIso f n
  let w := siteSignedNativeIso f n
  let z := siteExteriorHomologyIso f n
  let p := siteHKRIso f n
  have hn : a.inv ≫ homologyMap g n = F.map (homologyMap t n) ≫ b.inv :=
    (ShortComplex.mapHomologyIso_inv_naturality ((shortComplexFunctor _ _ n).map t) F).symm
  have hs : w.hom ≫ homologyMap t n ≫ z.hom = (-1 : ℤ) ^ n • p.hom := by
    change w.hom ≫ (siteSignedFormsIso f n).hom = _
    exact siteSignedNativeIso_on_forms f n
  have hc : F.map p.hom ≫ cD.hom = cN.hom ≫ (ordinaryHKRIso f n).hom :=
    ordinaryAlreadySheafIso_naturality (zariskiHKRSheafIso f n).hom
  change ((cN.inv ≫ F.map w.hom) ≫ a.inv) ≫ homologyMap g n ≫
    (b.hom ≫ F.map z.hom) ≫ cD.hom = _
  calc
    _ = cN.inv ≫ F.map (w.hom ≫ homologyMap t n ≫ z.hom) ≫ cD.hom := by
      simp only [Functor.map_comp, Category.assoc]
      rw [reassoc_of% hn, Iso.inv_hom_id_assoc]
    _ = (-1 : ℤ) ^ n • (ordinaryHKRIso f n).hom := by
      rw [hs, Functor.map_zsmul, zsmul_comp, comp_zsmul, hc, Iso.inv_hom_id_assoc]


end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ZariskiHKR
