module

public import TruthMines.Core.AlgebraicGeometry.AffineQuasicoherentComparison
public import TruthMines.Core.CategoryTheory.AffineSectionBaseChange
public import TruthMines.Core.CategoryTheory.CechReindex
public import Mathlib.Algebra.Category.ModuleCat.Descent
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
# Faithfully flat descent of actual quasi-coherent modules on affine schemes
-/

@[expose] public section

noncomputable section

section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TruthMines.Core.AlgebraicGeometry.AffineModuleDescent
namespace TruthMines.Core.AlgebraicGeometry.AffineModuleDescent
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
variable {R S : CommRingCat.{u}} (φ : R ⟶ S)

/-- Restriction of the actual scheme-module adjunction to the native
quasi-coherent full subcategories. -/
def qcPullPushAdjunction : qcPullback φ ⊣ qcPushforward φ :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun M N ↦
        { toFun := fun f ↦ ObjectProperty.homMk
            ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).homEquiv M.obj N.obj f.hom)
          invFun := fun g ↦ ObjectProperty.homMk
            (((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).homEquiv M.obj N.obj).symm g.hom)
          left_inv := fun f ↦ (affineQCProperty S).hom_ext
            (((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).homEquiv M.obj N.obj).symm_apply_apply f.hom)
          right_inv := fun g ↦ (affineQCProperty R).hom_ext
            (((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).homEquiv M.obj N.obj).apply_symm_apply g.hom) }
      homEquiv_naturality_left_symm := by
        intro M' M N f g
        apply (affineQCProperty S).hom_ext
        exact (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).homEquiv_naturality_left_symm f.hom g.hom
      homEquiv_naturality_right := by
        intro M N N' f g
        apply (affineQCProperty R).hom_ext
        exact (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).homEquiv_naturality_right f.hom g.hom }

theorem qcPullback_preservesFiniteLimits (hf : φ.hom.Flat) :
    PreservesFiniteLimits (qcPullback φ) := by
  letI := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
  letI : PreservesFiniteLimits ((tildeEquiv (R := R)).inverse ⋙ ModuleCat.extendScalars φ.hom) := inferInstance
  letI : PreservesFiniteLimits (qcPullback φ ⋙ (tildeEquiv (R := S)).inverse) :=
    preservesFiniteLimits_of_natIso (qcPullbackGammaIso φ).symm
  exact preservesFiniteLimits_of_reflects_of_preserves (qcPullback φ) (tildeEquiv (R := S)).inverse

theorem qcPullback_reflectsIsomorphisms (hf : φ.hom.FaithfullyFlat) :
    (qcPullback φ).ReflectsIsomorphisms := by
  letI := ModuleCat.reflectsIsomorphisms_extendScalars_of_faithfullyFlat hf
  letI : ((tildeEquiv (R := R)).inverse ⋙ ModuleCat.extendScalars φ.hom).ReflectsIsomorphisms := inferInstance
  letI : (qcPullback φ ⋙ (tildeEquiv (R := S)).inverse).ReflectsIsomorphisms :=
    reflectsIsomorphisms_of_iso (qcPullbackGammaIso φ).symm
  exact reflectsIsomorphisms_of_comp (qcPullback φ) (tildeEquiv (R := S)).inverse

/-- The actual affine quasi-coherent pullback by a faithfully flat morphism
is comonadic, using its own direct-image right adjoint. -/
@[instance_reducible]
def qcPullbackComonadic (hf : φ.hom.FaithfullyFlat) :
    ComonadicLeftAdjoint (qcPullback φ) := by
  letI := qcPullback_preservesFiniteLimits φ hf.flat
  letI := qcPullback_reflectsIsomorphisms φ hf
  letI : HasEqualizers (affineQC R) :=
    Adjunction.hasLimitsOfShape_of_equivalence (tildeEquiv (R := R)).inverse
  letI : Comonad.HasEqualizerOfIsCosplitPair (qcPullback φ) := ⟨by intros; infer_instance⟩
  letI : Comonad.PreservesLimitOfIsCosplitPair (qcPullback φ) := ⟨by intros; infer_instance⟩
  exact Comonad.comonadicOfHasPreservesFSplitEqualizersOfReflectsIsomorphisms
    (qcPullPushAdjunction φ)

theorem qcComonadComparisonIsEquivalence (hf : φ.hom.FaithfullyFlat) :
    (Comonad.comparison (qcPullPushAdjunction φ)).IsEquivalence :=
  (qcPullbackComonadic φ hf).eqv

end TruthMines.Core.AlgebraicGeometry.AffineModuleDescent
end


section
namespace TruthMines.Core.AlgebraicGeometry.AffineModuleDescent
open _root_.CategoryTheory
open _root_.CategoryTheory.Bicategory _root_.Opposite _root_.AlgebraicGeometry
universe u
abbrev affineSpecIndex := Scheme.Spec.op.toPseudofunctor
abbrev gammaUnderlying (R : LocallyDiscrete (CommRingCat.{u}ᵒᵖ)ᵒᵖ) :
    (Scheme.Modules.pseudofunctor.obj (affineSpecIndex.obj R)).obj ⥤ Type u :=
  moduleSpecΓFunctor (R := R.as.unop.unop) ⋙ forget (ModuleCat R.as.unop.unop)
end TruthMines.Core.AlgebraicGeometry.AffineModuleDescent
end


section
universe u
open _root_.CategoryTheory
open _root_.CategoryTheory.Bicategory _root_.Opposite _root_.AlgebraicGeometry
open TruthMines.Core.CategoryTheory.RestrictedAdjunction

open TruthMines.Core.AlgebraicGeometry.AffineModuleDescent
namespace TruthMines.Core.AlgebraicGeometry.AffineModuleDescent
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev exactQCPredicate (R : LocallyDiscrete (CommRingCat.{u}ᵒᵖ)ᵒᵖ) :
    ObjectProperty ((Scheme.Modules.pseudofunctor.obj (affineSpecIndex.obj R)).obj) :=
  affineQCProperty R.as.unop.unop

theorem exactQCL {R S : LocallyDiscrete (CommRingCat.{u}ᵒᵖ)ᵒᵖ}
    (f : R ⟶ S) (M : (Scheme.Modules.pseudofunctor.obj (affineSpecIndex.obj R)).obj)
    (h : exactQCPredicate R M) :
    exactQCPredicate S ((Scheme.Modules.pseudofunctor.map (affineSpecIndex.map f)).l.toFunctor.obj M) := by
  letI : M.IsQuasicoherent := h
  exact pullback_isQuasicoherent f.as.unop.unop M

theorem exactQCR {R S : LocallyDiscrete (CommRingCat.{u}ᵒᵖ)ᵒᵖ}
    (f : R ⟶ S) (M : (Scheme.Modules.pseudofunctor.obj (affineSpecIndex.obj S)).obj)
    (h : exactQCPredicate S M) :
    exactQCPredicate R ((Scheme.Modules.pseudofunctor.map (affineSpecIndex.map f)).r.toFunctor.obj M) := by
  letI : M.IsQuasicoherent := h
  exact pushforward_isQuasicoherent f.as.unop.unop M

abbrev exactQCPseudo := restrictedAdjPseudo (affineSpecIndex.{u}.comp Scheme.Modules.pseudofunctor)
  exactQCPredicate @exactQCL @exactQCR


end TruthMines.Core.AlgebraicGeometry.AffineModuleDescent
end


section
universe u
open CategoryTheory AlgebraicGeometry Category
open TruthMines.Core.AlgebraicGeometry.AffineModuleDescent
namespace TruthMines.Core.AlgebraicGeometry.AffineModuleDescent
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev qcΓ (R : CommRingCat.{u}) := (tildeEquiv (R := R)).inverse

variable {R S : CommRingCat.{u}} (φ : R ⟶ S)

/-- The actual right-adjoint section comparison, restricted to the native
quasi-coherent full subcategory. Its underlying section map is identity. -/
def qcGammaRightIso :
    qcPushforward φ ⋙ qcΓ R ≅ qcΓ S ⋙ ModuleCat.restrictScalars φ.hom :=
  NatIso.ofComponents (fun M ↦ (gammaPushforwardIso φ).app M.obj)
    (fun f ↦ (gammaPushforwardIso φ).hom.naturality f.hom)

theorem qcGammaRightIso_hom_apply (M : affineQC S)
    (m : ((qcPushforward φ ⋙ qcΓ R).obj M)) :
    (qcGammaRightIso φ).hom.app M m = m :=
  rfl

/-- The map on global sections given by the genuine adjunction unit. -/
def qcSectionUnit (M : affineQC R) :
    (qcΓ R).obj M ⟶
      (ModuleCat.restrictScalars φ.hom).obj ((qcΓ S).obj ((qcPullback φ).obj M)) :=
  (qcΓ R).map ((qcPullPushAdjunction φ).unit.app M) ≫
    (qcGammaRightIso φ).hom.app ((qcPullback φ).obj M)

/-- The canonical extension-of-scalars comparison of this genuine unit. -/
def qcSectionExtend (M : affineQC R) :
    (ModuleCat.extendScalars φ.hom).obj ((qcΓ R).obj M) ⟶
      (qcΓ S).obj ((qcPullback φ).obj M) :=
  ((ModuleCat.extendRestrictScalarsAdj φ.hom).homEquiv _ _).symm (qcSectionUnit φ M)

def qcSectionHomEquiv (M : affineQC R) (N : affineQC S) :
    ((qcΓ S).obj ((qcPullback φ).obj M) ⟶ (qcΓ S).obj N) ≃
    ((qcΓ R).obj M ⟶ (ModuleCat.restrictScalars φ.hom).obj ((qcΓ S).obj N)) :=
  ((Functor.FullyFaithful.ofFullyFaithful (qcΓ S)).homEquiv.symm.trans
    ((qcPullPushAdjunction φ).homEquiv M N)).trans
      ((Functor.FullyFaithful.ofFullyFaithful (qcΓ R)).homEquiv.trans
        ((Iso.refl _).homCongr ((qcGammaRightIso φ).app N)))

theorem qcSectionHomEquiv_apply (M : affineQC R) (N : affineQC S)
    (g : (qcΓ S).obj ((qcPullback φ).obj M) ⟶ (qcΓ S).obj N) :
    qcSectionHomEquiv φ M N g =
      qcSectionUnit φ M ≫ (ModuleCat.restrictScalars φ.hom).map g := by
  let k := (qcΓ S).preimage g
  change (qcΓ R).map ((qcPullPushAdjunction φ).homEquiv M N k) ≫
    (qcGammaRightIso φ).hom.app N = _
  rw [Adjunction.homEquiv_unit, _root_.CategoryTheory.Functor.map_comp, Category.assoc]
  unfold qcSectionUnit
  rw [Category.assoc]
  have h := (qcGammaRightIso φ).hom.naturality k
  change (qcΓ R).map ((qcPushforward φ).map k) ≫ (qcGammaRightIso φ).hom.app N =
    (qcGammaRightIso φ).hom.app ((qcPullback φ).obj M) ≫
      (ModuleCat.restrictScalars φ.hom).map ((qcΓ S).map k) at h
  have hk : (qcΓ S).map k = g := (qcΓ S).map_preimage g
  erw [hk] at h
  exact congrArg (fun z ↦ (qcΓ R).map ((qcPullPushAdjunction φ).unit.app M) ≫ z) h

theorem qcSectionExtend_homEquiv (M : affineQC R) (N : affineQC S)
    (g : (qcΓ S).obj ((qcPullback φ).obj M) ⟶ (qcΓ S).obj N) :
    (ModuleCat.extendRestrictScalarsAdj φ.hom).homEquiv _ _ (qcSectionExtend φ M ≫ g) =
      qcSectionHomEquiv φ M N g := by
  rw [Adjunction.homEquiv_naturality_right, qcSectionExtend, Equiv.apply_symm_apply,
    qcSectionHomEquiv_apply]

theorem qcSectionExtend_precomp_bijective (M : affineQC R) (N : affineQC S) :
    Function.Bijective (fun g : (qcΓ S).obj ((qcPullback φ).obj M) ⟶ (qcΓ S).obj N ↦
      qcSectionExtend φ M ≫ g) := by
  let e := (qcSectionHomEquiv φ M N).trans
    ((ModuleCat.extendRestrictScalarsAdj φ.hom).homEquiv _ _).symm
  have he (g : (qcΓ S).obj ((qcPullback φ).obj M) ⟶ (qcΓ S).obj N) :
      e g = qcSectionExtend φ M ≫ g := by
    apply ((ModuleCat.extendRestrictScalarsAdj φ.hom).homEquiv _ _).injective
    change _ = _
    rw [show (ModuleCat.extendRestrictScalarsAdj φ.hom).homEquiv _ _ (e g) =
      qcSectionHomEquiv φ M N g from Equiv.apply_symm_apply _ _, qcSectionExtend_homEquiv]
  simpa only [← he] using e.bijective

theorem qcSectionExtend_isIso (M : affineQC R) : IsIso (qcSectionExtend φ M) := by
  apply isIso_of_coyoneda_map_bijective
  intro P
  let N := (tildeEquiv (R := S)).functor.obj P
  let e : P ≅ (qcΓ S).obj N := (tildeEquiv (R := S)).unitIso.app P
  have h := qcSectionExtend_precomp_bijective φ M N
  constructor
  · intro f g hfg
    apply (cancel_mono e.hom).1
    apply h.1
    change _ ≫ _ = _ ≫ _ at hfg
    simpa only [Category.assoc] using congrArg (fun k ↦ k ≫ e.hom) hfg
  · intro f
    obtain ⟨g, hg⟩ := h.2 (f ≫ e.hom)
    refine ⟨g ≫ e.inv, ?_⟩
    change qcSectionExtend φ M ≫ (g ≫ e.inv) = f
    change qcSectionExtend φ M ≫ g = f ≫ e.hom at hg
    erw [← Category.assoc, hg, Category.assoc, e.hom_inv_id, Category.comp_id]

end TruthMines.Core.AlgebraicGeometry.AffineModuleDescent

namespace TruthMines.Core.AlgebraicGeometry.AffineModuleDescent
open CategoryTheory AlgebraicGeometry Category
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {R S : CommRingCat.{u}} (φ : R ⟶ S)

theorem qcSectionExtend_unit (M : affineQC R) :
    (ModuleCat.extendRestrictScalarsAdj φ.hom).unit.app ((qcΓ R).obj M) ≫
      (ModuleCat.restrictScalars φ.hom).map (qcSectionExtend φ M) = qcSectionUnit φ M := by
  erw [← Adjunction.homEquiv_unit, qcSectionExtend, Equiv.apply_symm_apply]

end TruthMines.Core.AlgebraicGeometry.AffineModuleDescent

namespace TruthMines.Core.AlgebraicGeometry.AffineModuleDescent
open CategoryTheory AlgebraicGeometry Category
open scoped TensorProduct ChangeOfRings
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {R S : CommRingCat.{u}} (φ : R ⟶ S)

theorem qcSectionExtend_one (M : affineQC R) (m : (qcΓ R).obj M) :
    qcSectionExtend φ M ((1 : S) ⊗ₜ[R,φ.hom] m) = qcSectionUnit φ M m := by
  have h := congrArg (fun f ↦ f m) (qcSectionExtend_unit φ M)
  erw [ModuleCat.comp_apply, ModuleCat.extendRestrictScalarsAdj_unit_app_apply,
    ModuleCat.restrictScalars.map_apply] at h
  exact h

end TruthMines.Core.AlgebraicGeometry.AffineModuleDescent
end


section
universe u
open CategoryTheory CategoryTheory.Limits Bicategory Opposite AlgebraicGeometry
open scoped TensorProduct ChangeOfRings
open TruthMines.Core.CategoryTheory.DescentComparison
open TruthMines.Core.CategoryTheory.AdjRightSquare
open TruthMines.Core.CategoryTheory.SectionBaseChange
open TruthMines.Core.CategoryTheory.RestrictedAdjunction

namespace TruthMines.Core.AlgebraicGeometry.AffineModuleDescent

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 800000

variable {R S : LocallyDiscrete (CommRingCat.{u}ᵒᵖ)ᵒᵖ} (f : R ⟶ S)

theorem exactQCAdjComparison (hf : f.as.unop.unop.hom.FaithfullyFlat) :
    (Comonad.comparison (CategoryTheory.Adjunction.ofCat ((restrictedAdjPseudo
      (affineSpecIndex.comp Scheme.Modules.pseudofunctor)
      exactQCPredicate @exactQCL @exactQCR).map f).adj)).IsEquivalence := by
  exact qcComonadComparisonIsEquivalence f.as.unop.unop hf


end TruthMines.Core.AlgebraicGeometry.AffineModuleDescent
end


section
universe u
open CategoryTheory CategoryTheory.Limits Bicategory Opposite AlgebraicGeometry
open scoped TensorProduct ChangeOfRings
open TruthMines.Core.CategoryTheory.DescentComparison
open TruthMines.Core.CategoryTheory.SectionBaseChange
open TruthMines.Core.CategoryTheory.RestrictedAdjunction

namespace TruthMines.Core.AlgebraicGeometry.AffineModuleDescent
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 350000

def literalQCExt {R S : RingIndex.{u}} (f : R ⟶ S)
    (M : (exactQCPredicate R).FullSubcategory) :
    (ModuleCat.extendScalars f.as.unop.unop.hom).obj ((qcΓ R.as.unop.unop).obj M) ≅
      (qcΓ S.as.unop.unop).obj ((qcPullback f.as.unop.unop).obj M) :=
  @asIso _ _ _ _ (qcSectionExtend f.as.unop.unop M)
    (qcSectionExtend_isIso f.as.unop.unop M)

theorem literalQCGamma_heq {R S : RingIndex.{u}} (f : R ⟶ S)
    (M : (exactQCPredicate S).FullSubcategory)
    (m : (qcΓ R.as.unop.unop).obj ((qcPushforward f.as.unop.unop).obj M)) :
    HEq ((qcGammaRightIso f.as.unop.unop).hom.app M m) m := by rfl

theorem literalQCExt_one {R S : RingIndex.{u}} (f : R ⟶ S)
    (M : (exactQCPredicate R).FullSubcategory)
    (m : (qcΓ R.as.unop.unop).obj M) :
    HEq ((literalQCExt f M).hom ((1 : S.as.unop.unop) ⊗ₜ[R.as.unop.unop,f.as.unop.unop.hom] m))
      ((qcΓ R.as.unop.unop).map ((qcPullPushAdjunction f.as.unop.unop).unit.app M) m) := by
  exact (heq_of_eq (qcSectionExtend_one f.as.unop.unop M m)).trans (by rfl)

theorem literalQCΓ0 (R : RingIndex.{u}) :
    qcΓ R.as.unop.unop ⋙ forget _ = (exactQCPredicate R).ι ⋙ gammaUnderlying R := rfl

theorem literalComp_heq {R S T : RingIndex.{u}} (f : R ⟶ S) (g : S ⟶ T)
    (M : (Scheme.Modules.pseudofunctor.obj (affineSpecIndex.obj T)).obj)
    (m : (gammaUnderlying R).obj ((Scheme.Modules.pseudofunctor.map (affineSpecIndex.map f) ≫
        Scheme.Modules.pseudofunctor.map (affineSpecIndex.map g)).r.toFunctor.obj M)) :
    HEq ((gammaUnderlying R).map
      ((Scheme.Modules.pseudofunctor.mapComp (affineSpecIndex.map f) (affineSpecIndex.map g)).hom.τr.toNatTrans.app M) m) m := by rfl

theorem literalQCΓ_reflect (R : RingIndex.{u}) : (qcΓ R.as.unop.unop).ReflectsIsomorphisms :=
  inferInstance

theorem actualQC_baseChange : HasInvertibleBaseChange (exactQCPseudo.{u}) := by
  refine restrictedReindex_baseChange_of_sections affineSpecIndex Scheme.Modules.pseudofunctor
    exactQCPredicate @exactQCL @exactQCR
    (fun R ↦ qcΓ R.as.unop.unop) ?_ ?_ ?_ ?_ gammaUnderlying ?_ ?_ ?_
  · exact fun f ↦ qcGammaRightIso f.as.unop.unop
  · exact @literalQCExt
  · exact @literalQCGamma_heq
  · exact @literalQCExt_one
  · exact literalQCΓ0
  · exact @literalComp_heq
  · exact literalQCΓ_reflect

end TruthMines.Core.AlgebraicGeometry.AffineModuleDescent
end


section
universe u
open _root_.CategoryTheory
open _root_.CategoryTheory.Bicategory _root_.Opposite _root_.AlgebraicGeometry
open TruthMines.Core.CategoryTheory.DescentComparison
namespace TruthMines.Core.AlgebraicGeometry.AffineModuleDescent
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 250000

/-- Effective descent for actual quasi-coherent modules along an arbitrary
faithfully flat morphism of affine schemes, with descent over affine spans. -/
theorem faithfullyFlat_affineQCDescent {S A : CommRingCat.{u}ᵒᵖ} (a : A ⟶ S)
    (hf : a.unop.hom.FaithfullyFlat) :
    ((leftF exactQCPseudo).toDescentData (fun (_ : PUnit.{1}) ↦ a)).IsEquivalence := by
  exact (effectiveCechDescent_iff_comonadic (F := exactQCPseudo)
    a actualQC_baseChange).2 (exactQCAdjComparison a.op.toLoc hf)

end TruthMines.Core.AlgebraicGeometry.AffineModuleDescent
end


section
universe u v
open CategoryTheory CategoryTheory.Limits Bicategory Opposite AlgebraicGeometry
open TruthMines.Core.CategoryTheory.DescentComparison
open TruthMines.Core.CategoryTheory.AdjointLift
open TruthMines.Core.CategoryTheory.RestrictedAdjunction
open TruthMines.Core.CategoryTheory.RestrictedPseudofunctor
open TruthMines.Core.CategoryTheory.ReindexCech
namespace TruthMines.Core.AlgebraicGeometry.AffineModuleDescent
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000

theorem spec_preserves_pullback {S X Y T : CommRingCat.{u}ᵒᵖ}
    {a : X ⟶ S} {b : Y ⟶ S} {p : T ⟶ X} {q : T ⟶ Y}
    (h : IsPullback p q a b) :
    IsPullback (Scheme.Spec.map p) (Scheme.Spec.map q) (Scheme.Spec.map a) (Scheme.Spec.map b) :=
  IsPullback.map Scheme.Spec h

theorem exactQC_left :
    leftF (exactQCPseudo.{u}) =
      restrictPseudofunctor (adjReindex Scheme.Spec Scheme.Modules.pseudofunctor)
        exactQCPredicate @exactQCL :=
  liftAdjoints_forget _ _ _

/-- Actual scheme-module descent data whose local object is quasi-coherent,
with compatibility on all test schemes, including nonaffine spans. -/
abbrev affineGeometricDescentProperty {S X : CommRingCat.{u}ᵒᵖ} (a : X ⟶ S) :
    ObjectProperty ((leftF Scheme.Modules.pseudofunctor).DescentData
      (fun (_ : PUnit.{1}) ↦ Scheme.Spec.map a)) :=
  fun D ↦ ∀ i, (D.obj i).IsQuasicoherent

/-- The canonical comparison uses the native scheme pullback, not a
replacement algebraic descent category. -/
def affineGeometricQCComparison {S X : CommRingCat.{u}ᵒᵖ} (a : X ⟶ S) :
    affineQC S.unop ⥤ (affineGeometricDescentProperty a).FullSubcategory :=
  geometricSpanComparison Scheme.Spec Scheme.Modules.pseudofunctor
    exactQCPredicate @exactQCL (f := fun (_ : PUnit.{1}) ↦ a)

/-- Faithfully flat descent of genuine quasi-coherent sheaves for every
affine faithfully flat morphism. See Stacks Project, Tag 023S (single
cover form). The target uses ordinary geometric spans. -/
theorem faithfullyFlat_geometricAffineQCDescent {S X : CommRingCat.{u}ᵒᵖ} (a : X ⟶ S)
    (hf : a.unop.hom.FaithfullyFlat) : (affineGeometricQCComparison a).IsEquivalence := by
  let sq : ∀ (_ _ : PUnit.{1}), ChosenPullback a a := fun _ _ ↦ canonicalPullback a a
  let sq₃ : ∀ i j k : PUnit.{1}, ChosenPullback₃ (sq i j) (sq j k) (sq i k) :=
    fun i j k ↦ canonicalTriple (sq i j) (sq j k) (sq i k)
  have he := faithfullyFlat_affineQCDescent a hf
  rw [exactQC_left] at he
  exact effective_geometricSpanDescent Scheme.Spec Scheme.Modules.pseudofunctor
    exactQCPredicate @exactQCL @spec_preserves_pullback sq sq₃ he

/-- The same effective descent theorem under the equivalent geometric
flatness and surjectivity hypotheses of the cited affine-cover theorem. -/
theorem flatSurjective_geometricAffineQCDescent {R S : CommRingCat.{u}} (φ : R ⟶ S)
    (hflat : Flat (Spec.map φ)) (hsurj : Surjective (Spec.map φ)) :
    (affineGeometricQCComparison φ.op).IsEquivalence :=
  faithfullyFlat_geometricAffineQCDescent φ.op
    ((flat_and_surjective_SpecMap_iff φ).1 ⟨hflat, hsurj⟩)

/-- The effective descent equivalence has the actual geometric comparison
as its forward functor. -/
def faithfullyFlat_geometricAffineQCEquivalence {S X : CommRingCat.{u}ᵒᵖ}
    (a : X ⟶ S) (hf : a.unop.hom.FaithfullyFlat) :
    affineQC S.unop ≌ (affineGeometricDescentProperty a).FullSubcategory := by
  letI := faithfullyFlat_geometricAffineQCDescent a hf
  exact (affineGeometricQCComparison a).asEquivalence

end TruthMines.Core.AlgebraicGeometry.AffineModuleDescent
end

end
