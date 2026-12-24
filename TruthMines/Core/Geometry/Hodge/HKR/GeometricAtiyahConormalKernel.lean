module

public import TruthMines.Core.Geometry.Hodge.HKR.GeometricAtiyahConormalDescent
public import TruthMines.Core.Geometry.Hodge.HKR.GeometricAtiyahSupport
public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-! # The conormal of the globally defined source jet augmentation
The actual ordinary form sheaf is mapped into jets by descent. Its kernel
comparison can be tested on the genuine ordinary affine basis.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace TruthMines.Core.Geometry.Hodge.Hochschild.Atiyah
open ZariskiHKR
universe u
variable {X S : Scheme.{u}} (f : X ⟶ S)

abbrev sourceUnit (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

def rightReductionApp (V : X.Opens) :
    (rightJets f).val.obj (op V) ⟶ (sourceUnit X).val.obj (op V) := by
  let := jetRightAlgebra f V
  change ModuleCat.of Γ(X,V) (jetsOver f V) ⟶ ModuleCat.of Γ(X,V) Γ(X,V)
  refine ModuleCat.ofHom (X := ModuleCat.of Γ(X,V) (jetsOver f V)) (Y := ModuleCat.of Γ(X,V) Γ(X,V))
    { toFun := fun x => jetReduction f V x
      map_add' := fun x y => map_add (jetReduction f V).hom x y
      map_smul' := ?_ }
  intro a x
  change jetReduction f V ((rightScalars f V a) * x) = a * jetReduction f V x
  rw [map_mul]
  exact congrArg (· * jetReduction f V x) (ConcreteCategory.congr_hom (rightScalars_reduction f V) a)

def rightJetsReduction : rightJets f ⟶ sourceUnit X := by
  refine ⟨{ app := fun U => rightReductionApp f U.unop
            naturality := ?_ }⟩
  intro U V e
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact ConcreteCategory.congr_hom (jetReduction_res f (leOfHom e.unop)) x

private theorem descend_restrict {C D : Type*} [Category C] [Category D]
    (E : C ≌ D) {A : C} {B : D} (g : A ⟶ E.inverse.obj B) :
    E.inverse.map (E.functor.map g ≫ (E.counitIso.app B).hom) = (E.unitIso.app A).inv ≫ g := by
  rw [Functor.map_comp, E.inv_fun_map, Category.assoc, Category.assoc]
  change _ ≫ _ ≫ E.unit.app _ ≫ E.inverse.map (E.counit.app B) = _
  rw [E.unit_inverse_comp]
  exact congrArg (E.unitInv.app A ≫ ·) (Category.comp_id g)

variable [IsSeparated f] [IsAffine S] [Smooth f]

/-- On the canonical affine open the global inclusion is precisely the
linearized difference of lifts composed with the existing chart coordinate
of the ordinary form sheaf. -/
theorem ordinaryConormal_affine (U : X.AffineZariskiSite) :
    (ordinaryConormalToRightJets f).val.app (op U.toOpens) =
      (ordinaryFormsSectionsIso f 1 U).hom ≫ chartOneForm f U ≫ chartConormalInclusion f U := by
  let p := descend_restrict (ordinaryModuleEquiv X) (conormalBasisMap f)
  exact congrArg (fun k => ((SheafOfModules.evaluation (siteRingSheaf X) (op U)).map k)) p

@[reassoc, simp] theorem ordinaryConormal_reduction :
    ordinaryConormalToRightJets f ≫ rightJetsReduction f = 0 := by
  apply (DenseModuleSite.restrictionFullyFaithful
    (J := Scheme.AffineZariskiSite.grothendieckTopology X)
    (Scheme.AffineZariskiSite.toOpensFunctor X) X.ringCatSheaf).map_injective
  apply SheafOfModules.Hom.ext
  ext U x
  change (rightJetsReduction f).val.app (op U.unop.toOpens)
    ((ordinaryConormalToRightJets f).val.app (op U.unop.toOpens) x) = 0
  rw [ordinaryConormal_affine f U.unop]
  let a := (ordinaryFormsSectionsIso f 1 U.unop).hom.hom x
  let b := (chartOneForm f U.unop).hom a
  exact (conormalOnSections f U.unop.toOpens b).2

/-- Global comparison with the kernel of the geometric reduction on X. -/
def ordinaryConormalToKernel :
    ordinaryForms f 1 ⟶ kernel (rightJetsReduction f) :=
  kernel.lift _ (ordinaryConormalToRightJets f) (ordinaryConormal_reduction f)

private theorem isIsoOfAffineComponents {M N : X.Modules} (g : M ⟶ N)
    (h : ∀ U : X.AffineZariskiSite, IsIso (g.val.app (op U.toOpens))) : IsIso g := by
  let E := ordinaryModuleEquiv X
  let h' (U : X.AffineZariskiSiteᵒᵖ) : IsIso ((E.inverse.map g).val.app U) :=
    h U.unop
  let k := PresheafOfModules.isoMk (M₁ := (E.inverse.obj M).val) (M₂ := (E.inverse.obj N).val)
    (fun U => @asIso _ _ _ _ ((E.inverse.map g).val.app U) (h' U))
    (fun {_ _} e => (E.inverse.map g).val.naturality e)
  letI : IsIso ((SheafOfModules.forget (siteRingSheaf X)).map (E.inverse.map g)) :=
    inferInstanceAs (IsIso k.hom)
  have : IsIso (E.inverse.map g) :=
    isIso_of_reflects_iso (E.inverse.map g) (SheafOfModules.forget (siteRingSheaf X))
  exact isIso_of_reflects_iso g E.inverse

abbrev sectionEval (X : Scheme.{u}) (U : X.Opens) :
    X.Modules ⥤ ModuleCat.{u} (X.ringCatSheaf.obj.obj (op U)) :=
  Scheme.Modules.toPresheafOfModules X ⋙ PresheafOfModules.evaluation X.ringCatSheaf.obj (op U)

instance sectionEval_zero (X : Scheme.{u}) (U : X.Opens) :
    (sectionEval X U).PreservesZeroMorphisms where
  map_zero _ _ := rfl

instance sectionEval_limits (X : Scheme.{u}) (U : X.Opens) :
    PreservesFiniteLimits (sectionEval X U) :=
  comp_preservesFiniteLimits (Scheme.Modules.toPresheafOfModules X) _

/-- Kernel sections of a morphism of scheme modules are the kernel of the
actual linear map on sections. This comparison is used on X and on its square. -/
def moduleKernelSections {M N : X.Modules} (g : M ⟶ N) (U : X.Opens) :
    (sectionEval X U).obj (kernel g) ≅
      ModuleCat.of (X.ringCatSheaf.obj.obj (op U)) (((sectionEval X U).map g).hom.ker) :=
  PreservesKernel.iso (sectionEval X U) g ≪≫ ModuleCat.kernelIsoKer ((sectionEval X U).map g)

theorem moduleKernelSections_ι {M N : X.Modules} (g : M ⟶ N) (U : X.Opens) :
    (moduleKernelSections g U).hom ≫
      ModuleCat.ofHom (((sectionEval X U).map g).hom.ker.subtype) =
      (sectionEval X U).map (kernel.ι g) := by
  let Q := sectionEval X U
  change ((PreservesKernel.iso Q g).hom ≫ (ModuleCat.kernelIsoKer (Q.map g)).hom) ≫
    ModuleCat.ofHom (Q.map g).hom.ker.subtype = Q.map (kernel.ι g)
  rw [Category.assoc]
  exact (congrArg ((PreservesKernel.iso Q g).hom ≫ ·)
    (ModuleCat.kernelIsoKer_hom_ker_subtype (Q.map g))).trans
    ((congrArg (· ≫ kernel.ι (Q.map g)) (PreservesKernel.iso_hom Q g)).trans
      (kernelComparison_comp_ι g Q))

abbrev rightJetKernelSectionIso (U : X.Opens) := moduleKernelSections (rightJetsReduction f) U

theorem conormalToKernel_value (V : X.Opens)
    (x : (ordinaryForms f 1).val.obj (op V)) :
    ((rightJetKernelSectionIso f V).hom
      ((ordinaryConormalToKernel f).val.app (op V) x)).1 =
      (ordinaryConormalToRightJets f).val.app (op V) x := by
  let Q := sectionEval X V
  have eqn := moduleKernelSections_ι (rightJetsReduction f) V
  have t : Q.map (ordinaryConormalToKernel f) ≫ (rightJetKernelSectionIso f V).hom ≫
      ModuleCat.ofHom ((rightJetsReduction f).val.app (op V)).hom.ker.subtype =
      Q.map (ordinaryConormalToRightJets f) := by
    exact (congrArg (Q.map (ordinaryConormalToKernel f) ≫ ·) eqn).trans
      ((Q.map_comp _ _).symm.trans (congrArg Q.map (kernel.lift_ι _ _ _)))
  exact ConcreteCategory.congr_hom t x

/-- The genuine conormal module on the source: relative one-forms identify
with the kernel of reduction as sheaves of modules on all ordinary opens.
The only tests on affine opens are justified by the dense-site equivalence. -/
instance ordinaryConormalToKernel_isIso : IsIso (ordinaryConormalToKernel f) := by
  apply isIsoOfAffineComponents
  intro U
  let := siteGroundAlgebra f U
  let := jetRightAlgebra f U.toOpens
  let G := (ordinaryFormsSectionsIso f 1 U).toLinearEquiv
  let D := exteriorPower.oneEquiv (affineSectionRing U) Ω[affineSectionRing U⁄baseGlobalSections S]
  let A := siteConormalIso f U
  let K := (rightJetKernelSectionIso f U.toOpens).toLinearEquiv
  let F := (ordinaryConormalToKernel f).val.app (op U.toOpens)
  have value (x : (ordinaryForms f 1).val.obj (op U.toOpens)) :
      (K (F.hom x)).1 = (A (D (G x))).1 := by
    refine (conormalToKernel_value f U.toOpens x).trans ?_
    exact ConcreteCategory.congr_hom (ordinaryConormal_affine f U) x
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · intro x y h
    apply G.injective
    apply D.injective
    apply A.injective
    apply Subtype.ext
    exact (value x).symm.trans ((congrArg (fun z => (K z).1) h).trans (value y))
  · intro z
    let y := K z
    let y' : RingHom.ker (jetReduction f U.toOpens).hom := ⟨y.1, y.2⟩
    obtain ⟨a, ha⟩ := A.surjective y'
    obtain ⟨b, hb⟩ := D.surjective a
    obtain ⟨x, hx⟩ := G.surjective b
    refine ⟨x, K.injective (Subtype.ext ?_)⟩
    rw [value x, hx, hb, ha]

end TruthMines.Core.Geometry.Hodge.Hochschild.Atiyah
