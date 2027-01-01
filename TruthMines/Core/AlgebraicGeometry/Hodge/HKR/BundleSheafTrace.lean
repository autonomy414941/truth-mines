module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.CartesianModuleTrace
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.PerfectDualBaseChange
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.ExteriorSheafCoefficientDuality

/-! # Trace of a bundle-valued Ext class in every degree

This is a trace on Ext in the category of module sheaves, not a
collection of traces of affine sections. The dual tensor is exact on
all sheaves by its two adjunctions, even when the value sheaf is
not quasi-coherent. The coefficient is a bundle, not yet a complex.
-/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry MonoidalCategory Opposite
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
open ZariskiHKR GlobalHKR
universe u
variable {X : Scheme.{u}}

abbrev basisModuleSheaf (X : Scheme.{u}) :=
  SheafOfModules.{u} (DenseModuleSite.underlyingRing (siteCommRingSheaf X))

abbrev basisSections (T : basisModuleSheaf X) :
    PresheafOfModulesOfCommRing.{u} (siteCommRingSheaf X).obj := T.val

variable (P : basisModuleSheaf X)
  (h : ∀ ⦃U V : X.AffineZariskiSiteᵒᵖ⦄ (e : U ⟶ V), IsIso (comparison (basisSections P) e))
  [∀ U, Module.Finite ((siteCommRingSheaf X).obj.obj U) ((basisSections P).obj U)]
  [∀ U, Module.Projective ((siteCommRingSheaf X).obj.obj U) ((basisSections P).obj U)]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem cartesianSheafStable (Q : PresheafOfModulesOfCommRing.{u} (siteCommRingSheaf X).obj)
    (hq : ∀ ⦃U V : X.AffineZariskiSiteᵒᵖ⦄ (e : U ⟶ V), IsIso (comparison Q e))
    [hf : ∀ U, Module.Finite ((siteCommRingSheaf X).obj.obj U) (Q.obj U)]
    [hp : ∀ U, Module.Projective ((siteCommRingSheaf X).obj.obj U) (Q.obj U)] :
    TensorPreservesSheaves (siteCommRingSheaf X) Q :=
  fun M => tensor_isSheaf_of_projective _ M.val _ (fun {_ _} e => hq e)
    (fun U => hf U) (fun U => hp U) M.isSheaf

theorem dualFinite (U : X.AffineZariskiSiteᵒᵖ) :
    Module.Finite ((siteCommRingSheaf X).obj.obj U) ((dualPresheaf (basisSections P) h).obj U) :=
  inferInstanceAs (Module.Finite _ (Module.Dual ((siteCommRingSheaf X).obj.obj U) ((basisSections P).obj U)))

theorem dualProjective (U : X.AffineZariskiSiteᵒᵖ) :
    Module.Projective ((siteCommRingSheaf X).obj.obj U) ((dualPresheaf (basisSections P) h).obj U) :=
  inferInstanceAs (Module.Projective _ (Module.Dual ((siteCommRingSheaf X).obj.obj U) ((basisSections P).obj U)))

def bundleTensor : basisModuleSheaf X ⥤ basisModuleSheaf X :=
  chartSheafTensor (siteCommRingSheaf X) (basisSections P) (cartesianSheafStable _ h)

def dualBundleTensor : basisModuleSheaf X ⥤ basisModuleSheaf X :=
  chartSheafTensor (siteCommRingSheaf X) (dualPresheaf (basisSections P) h)
    (@cartesianSheafStable X _ (fun {_ _} e => projectiveDualComparison (basisSections P) h e)
      (fun U => dualFinite P h U) (fun U => dualProjective P h U))

def bundleForwardAdj : bundleTensor P h ⊣ dualBundleTensor P h :=
  chartSheafTensorAdjunction _ _ _ _ _ (cartesianTensorAdjunction (basisSections P) h)

def bundleReverseAdj : dualBundleTensor P h ⊣ bundleTensor P h := by
  letI df (U : X.AffineZariskiSiteᵒᵖ) : Module.Finite ((siteCommRingSheaf X).obj.obj U)
    ((dualPresheaf (basisSections P) h).obj U) := dualFinite P h U
  letI dp (U : X.AffineZariskiSiteᵒᵖ) : Module.Projective ((siteCommRingSheaf X).obj.obj U)
    ((dualPresheaf (basisSections P) h).obj U) := dualProjective P h U
  let hd := fun {U V : X.AffineZariskiSiteᵒᵖ} (e : U ⟶ V) => projectiveDualComparison (basisSections P) h e
  let a := cartesianTensorAdjunction (dualPresheaf (basisSections P) h) (fun {_ _} e => hd e)
  let b := cartesianBidualIso (basisSections P) h (fun {_ _} e => hd e)
  exact chartSheafTensorAdjunction _ _ _ _ _ (a.ofNatIsoRight ((curriedTensor _).mapIso b.symm))

abbrev basisStructureModule (X : Scheme.{u}) : basisModuleSheaf X :=
  SheafOfModules.unit (DenseModuleSite.underlyingRing (siteCommRingSheaf X))

/-- Standard duality trace in sheaf Ext, before rewriting Ext from the
unit as ordinary sheaf cohomology. -/
def bundleExtTrace {n : ℕ} {N : basisModuleSheaf X}
    (x : Ext.{u} P ((bundleTensor P h).obj N) n) : Ext.{u} (basisStructureModule X) N n := by
  let F := dualBundleTensor P h
  letI := (bundleForwardAdj P h).isRightAdjoint
  letI := (bundleReverseAdj P h).isLeftAdjoint
  letI : F.Additive := Functor.additive_of_preserves_binary_products F
  let coev : basisStructureModule X ⟶ F.obj P := ⟨coefficientCoevaluation (basisSections P) h⟩
  let eval : F.obj ((bundleTensor P h).obj N) ⟶ N :=
    ⟨(dualPresheaf (basisSections P) h ◁ (β_ (basisSections P) (basisSections N)).hom) ≫ coefficientContraction (basisSections P) h (basisSections N)⟩
  exact ((Ext.mk₀ coev).comp (x.mapExactFunctor F) (zero_add n)).comp (Ext.mk₀ eval) (add_zero n)

/-- The sectionwise tensor is already a sheaf for a bundle, and its
transport from the affine basis is the genuine sheaf tensor on all opens. -/
def bundleTensorPresentation (N : X.Modules) :
    (ordinaryModuleEquiv X).functor.obj ((bundleTensor P h).obj ((ordinaryModuleEquiv X).inverse.obj N)) ≅
      ordinaryTensor X ((ordinaryModuleEquiv X).functor.obj P) N :=
  DenseModuleSite.denseTensorPresentation (Scheme.AffineZariskiSite.toOpensFunctor X)
    X.sheaf P ((ordinaryModuleEquiv X).inverse.obj N) (cartesianSheafStable _ h _) ≪≫
      ordinaryTensorIso X (Iso.refl _) ((ordinaryModuleEquiv X).counitIso.app N)

/-- The all-open, all-degree trace of a bundle-valued sheaf Ext class,
with target ordinary sheaf cohomology of the value sheaf. -/
def ordinaryBundleTraceToCohomology {N : X.Modules} {n : ℕ}
    (t : Ext.{u} ((ordinaryModuleEquiv X).functor.obj P)
      (ordinaryTensor X ((ordinaryModuleEquiv X).functor.obj P) N) n) :
    ((ordinaryGlobalSections X).rightDerived n).obj N := by
  let E := ordinaryModuleEquiv X
  letI : E.functor.Additive := Functor.additive_of_preserves_binary_products E.functor
  letI : E.inverse.Additive := Functor.additive_of_preserves_binary_products E.inverse
  letI : E.symm.functor.Additive := Functor.additive_of_preserves_binary_products E.symm.functor
  letI : E.symm.inverse.Additive := Functor.additive_of_preserves_binary_products E.symm.inverse
  let V := (bundleTensor P h).obj (E.inverse.obj N)
  let v := E.inverse.mapIso (bundleTensorPresentation P h N).symm ≪≫ E.unitIso.symm.app V
  let x := (E.toAdjunction.extEquiv t).comp (Ext.mk₀ v.hom) (add_zero n)
  let b := bundleExtTrace P h x
  let U := SheafOfModules.unit X.ringCatSheaf
  let y := E.symm.toAdjunction.extEquiv (X := U) (Y := E.inverse.obj N) (n := n) b
  exact (structureSheafExtGlobalSections N n) (y.comp (Ext.mk₀ (E.counitIso.app N).hom) (add_zero n))

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
