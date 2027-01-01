module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.RingedSitePicard
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.DenseModuleTensor
public import Mathlib.Algebra.Group.TransferInstance

/-!
# The Picard group and the actual sheaf tensor

The native pointwise tensor followed by module sheafification gives the
product frame. Its transition units are the products of the two input
transition units; thus its native H¹ class is their sum. The bijection
with first cohomology identifies the Picard group law with the genuine
sheaf tensor, including the unit and existence of tensor inverses.
This completes Stacks Project Lemma 21.6.1 (040E).
-/

@[expose] public section
open CategoryTheory Limits Opposite Abelian
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.CechExt
universe u v w a
noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
open CategoryTheory Limits Opposite CechExt Abelian
open scoped TensorProduct
open PresheafOfModulesOfCommRing.Monoidal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (S : Sheaf J CommRingCat.{w}) (M N : SheafOfModules.{w} (asRingSheaf S))

private theorem picardTensorPresheaf_map {U V : Cᵒᵖ} (f : U ⟶ V)
    (p : M.val.obj U) (q : N.val.obj U) :
    ((PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := S.obj) M.val N.val)).restrictₛₗ f (p ⊗ₜ[S.obj.obj U] q) =
      (M.val.restrictₛₗ f p) ⊗ₜ[S.obj.obj V] (N.val.restrictₛₗ f q) :=
  tensorObj_map_tmul (R := S.obj) (M₁ := M.val) (M₂ := N.val) f p q

theorem tensorPresheaf_local_generator (U : Cᵒᵖ)
    (p : FrameSection S M U) (q : FrameSection S N U) :
    ∀ V (f : U ⟶ V), Function.Bijective (fun r : S.obj.obj V =>
      r • ((PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := S.obj) M.val N.val)).restrictₛₗ f (p.1 ⊗ₜ[S.obj.obj U] q.1)) := by
  intro V f
  rw [picardTensorPresheaf_map]
  let a := (frameSectionPresheaf S M).map f p
  let b := (frameSectionPresheaf S N).map f q
  let e : S.obj.obj V ≃ₗ[S.obj.obj V] ((PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := S.obj) M.val N.val)).obj V :=
    (TensorProduct.rid (S.obj.obj V) (S.obj.obj V)).symm.trans
      (TensorProduct.congr (frameBasis S M V a) (frameBasis S N V b))
  have he : (fun r : S.obj.obj V =>
      r • (M.val.restrictₛₗ f p.1 ⊗ₜ[S.obj.obj V] N.val.restrictₛₗ f q.1)) = e := by
    funext r
    change r • ((M.val.restrictₛₗ f p.1) ⊗ₜ[S.obj.obj V] (N.val.restrictₛₗ f q.1)) =
      (frameBasis S M V a r) ⊗ₜ[S.obj.obj V] (frameBasis S N V b 1)
    have ha : frameBasis S M V a r = r • M.val.restrictₛₗ f p.1 := rfl
    have hb : frameBasis S N V b 1 = (1 : S.obj.obj V) • N.val.restrictₛₗ f q.1 := rfl
    rw [ha, hb, one_smul, TensorProduct.smul_tmul']
  exact he ▸ e.bijective

variable [HasSheafify J Ab.{w}] [J.WEqualsLocallyBijective Ab.{w}]

def productModuleFrame (U : Cᵒᵖ) (p : FrameSection S M U) (q : FrameSection S N U) :
    FrameSection S (((PresheafOfModules.sheafification (R := asRingSheaf S)
        (𝟙 (asRingSheaf S).obj)).obj (PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := S.obj) M.val N.val))) U :=
  ⟨(((PresheafOfModules.sheafificationAdjunction (R := asRingSheaf S)
        (𝟙 (asRingSheaf S).obj)).unit.app (PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := S.obj) M.val N.val))).app U (p.1 ⊗ₜ[S.obj.obj U] q.1),
    sheafification_preserves_local_generator S ((PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := S.obj) M.val N.val))
      (p.1 ⊗ₜ[S.obj.obj U] q.1) (tensorPresheaf_local_generator S M N U p q)⟩

theorem productModuleFrame_map {U V : Cᵒᵖ} (f : U ⟶ V)
    (p : FrameSection S M U) (q : FrameSection S N U) :
    (frameSectionPresheaf S (((PresheafOfModules.sheafification (R := asRingSheaf S)
        (𝟙 (asRingSheaf S).obj)).obj (PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := S.obj) M.val N.val)))).map f (productModuleFrame S M N U p q) =
      productModuleFrame S M N V ((frameSectionPresheaf S M).map f p)
        ((frameSectionPresheaf S N).map f q) := by
  apply Subtype.ext
  have h := (PresheafOfModules.naturality_apply (((PresheafOfModules.sheafificationAdjunction (R := asRingSheaf S)
        (𝟙 (asRingSheaf S).obj)).unit.app (PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := S.obj) M.val N.val))) f
    (p.1 ⊗ₜ[S.obj.obj U] q.1)).symm
  change (((PresheafOfModules.sheafification (R := asRingSheaf S)
        (𝟙 (asRingSheaf S).obj)).obj (PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := S.obj) M.val N.val))).val.restrictₛₗ f
      ((((PresheafOfModules.sheafificationAdjunction (R := asRingSheaf S)
        (𝟙 (asRingSheaf S).obj)).unit.app (PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := S.obj) M.val N.val))).app U (p.1 ⊗ₜ[S.obj.obj U] q.1)) =
    (((PresheafOfModules.sheafificationAdjunction (R := asRingSheaf S)
        (𝟙 (asRingSheaf S).obj)).unit.app (PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := S.obj) M.val N.val))).app V
      (((PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := S.obj) M.val N.val)).restrictₛₗ f (p.1 ⊗ₜ[S.obj.obj U] q.1)) at h
  rw [picardTensorPresheaf_map] at h
  exact h

theorem productModuleFrame_action (U : Cᵒᵖ) (a b : (unitSheaf S).obj.obj U)
    (p : FrameSection S M U) (q : FrameSection S N U) :
    productModuleFrame S M N U (frameAct S M U a p) (frameAct S N U b q) =
      frameAct S (((PresheafOfModules.sheafification (R := asRingSheaf S)
        (𝟙 (asRingSheaf S).obj)).obj (PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := S.obj) M.val N.val))) U (a+b) (productModuleFrame S M N U p q) := by
  apply Subtype.ext
  change (((PresheafOfModules.sheafificationAdjunction (R := asRingSheaf S)
        (𝟙 (asRingSheaf S).obj)).unit.app (PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := S.obj) M.val N.val))).app U
    (((unitAsUnit S U a : S.obj.obj U) • p.1) ⊗ₜ[S.obj.obj U]
      ((unitAsUnit S U b : S.obj.obj U) • q.1)) =
    ((unitAsUnit S U a : S.obj.obj U) * (unitAsUnit S U b : S.obj.obj U)) •
      (((PresheafOfModules.sheafificationAdjunction (R := asRingSheaf S)
        (𝟙 (asRingSheaf S).obj)).unit.app (PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := S.obj) M.val N.val))).app U (p.1 ⊗ₜ[S.obj.obj U] q.1)
  rw [TensorProduct.smul_tmul_smul]
  exact (((PresheafOfModules.sheafificationAdjunction (R := asRingSheaf S)
        (𝟙 (asRingSheaf S).obj)).unit.app (PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := S.obj) M.val N.val))).app U |>.hom.map_smul _ _

variable (hM : LocallyInhabited (frameSectionPresheaf S M) J)
variable (hN : LocallyInhabited (frameSectionPresheaf S N) J)

include hM hN in
theorem productFrame_locallyInhabited :
    LocallyInhabited (frameSectionPresheaf S (((PresheafOfModules.sheafification (R := asRingSheaf S)
        (𝟙 (asRingSheaf S).obj)).obj (PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := S.obj) M.val N.val)))) J := by
  intro U
  refine J.superset_covering ?_
    (AdditiveSheafTorsor.choicePair_locallyInhabited (frameTorsor S M hM)
      (frameTorsor S N hN) U)
  intro V f hf
  obtain ⟨p,q⟩ := Classical.choice hf
  exact ⟨productModuleFrame S M N (op V) p q⟩

def pairProductFrameMap :
    AdditiveSheafTorsor.choicePair (frameTorsor S M hM) (frameTorsor S N hN) ⟶
      frameSectionPresheaf S (((PresheafOfModules.sheafification (R := asRingSheaf S)
        (𝟙 (asRingSheaf S).obj)).obj (PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := S.obj) M.val N.val))) where
  app U := ↾fun p => productModuleFrame S M N U p.1 p.2
  naturality U V f := by
    ext p
    exact (productModuleFrame_map S M N f p.1 p.2).symm

theorem productFrame_delta (U : Cᵒᵖ)
    (p p' : FrameSection S M U) (q q' : FrameSection S N U) :
    (frameTorsor S (((PresheafOfModules.sheafification (R := asRingSheaf S)
        (𝟙 (asRingSheaf S).obj)).obj (PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := S.obj) M.val N.val)))
      (productFrame_locallyInhabited S M N hM hN)).delta U
      (productModuleFrame S M N U p q) (productModuleFrame S M N U p' q') =
      (frameTorsor S M hM).delta U p p' + (frameTorsor S N hN).delta U q q' := by
  symm
  apply (frameTorsor S (((PresheafOfModules.sheafification (R := asRingSheaf S)
        (𝟙 (asRingSheaf S).obj)).obj (PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := S.obj) M.val N.val)))
    (productFrame_locallyInhabited S M N hM hN)).delta_unique
  let a := (frameTorsor S M hM).delta U p p'
  let b := (frameTorsor S N hN).delta U q q'
  change frameAct S (((PresheafOfModules.sheafification (R := asRingSheaf S)
        (𝟙 (asRingSheaf S).obj)).obj (PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := S.obj) M.val N.val))) U (a+b) (productModuleFrame S M N U p q) = _
  rw [← productModuleFrame_action]
  rw [show frameAct S M U a p = p' from (frameTorsor S M hM).delta_spec U p p',
    show frameAct S N U b q = q' from (frameTorsor S N hN).delta_spec U q q']

variable [HasExt.{a} (Sheaf J Ab.{w})]

theorem lineBundleClass_tensor :
    (lineBundleClass S (((PresheafOfModules.sheafification (R := asRingSheaf S)
        (𝟙 (asRingSheaf S).obj)).obj (PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := S.obj) M.val N.val)))
      (productFrame_locallyInhabited S M N hM hN) : (unitSheaf S).H 1) =
      lineBundleClass S M hM + lineBundleClass S N hN := by
  let T := frameTorsor S M hM
  let T' := frameTorsor S N hN
  let Q := frameTorsor S (((PresheafOfModules.sheafification (R := asRingSheaf S)
        (𝟙 (asRingSheaf S).obj)).obj (PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := S.obj) M.val N.val)))
    (productFrame_locallyInhabited S M N hM hN)
  let P := AdditiveSheafTorsor.choicePair T T'
  let hP := AdditiveSheafTorsor.choicePair_locallyInhabited T T'
  let f := pairProductFrameMap S M N hM hN
  let p1 := AdditiveSheafTorsor.choiceFst T T'
  let p2 := AdditiveSheafTorsor.choiceSnd T T'
  have he : Q.cocycle.refine f = (T.cocycle.refine p1).add (T'.cocycle.refine p2) := by
    apply Cocycle.ext
    funext U p q
    change Q.delta U (productModuleFrame S M N U p.1 p.2)
      (productModuleFrame S M N U q.1 q.2) = T.delta U p.1 q.1 + T'.delta U p.2 q.2
    exact productFrame_delta S M N hM hN U p.1 q.1 p.2 q.2
  have h := cocycleClass_refine Q.carrier.obj J (unitSheaf S) Q.locallyInhabited hP Q.cocycle f
  rw [he, cocycleClass_add, cocycleClass_refine _ _ _ T.locallyInhabited hP,
    cocycleClass_refine _ _ _ T'.locallyInhabited hP] at h
  exact h.symm

end TruthMines.Core.AlgebraicGeometry.EtaleMotives

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
open CategoryTheory Limits Opposite Abelian CechExt
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (S : Sheaf J CommRingCat.{w})
variable [HasSheafify J Ab.{w}] [J.WEqualsLocallyBijective Ab.{w}]
variable [HasExt.{max u v w} (Sheaf J Ab.{w})] [EnoughInjectives (Sheaf J Ab.{w})]

/-- The Picard group structure on the actual quotient of module sheaves. -/
noncomputable def sitePicardAddCommGroup : AddCommGroup (SitePicardClasses S) :=
  (sitePicardEquivH1 S).addCommGroup

/-- The native bundled abelian group of line bundles on the ringed site. -/
noncomputable def sitePicardGroup : Ab.{max u v (w+1)} := by
  letI := sitePicardAddCommGroup S
  exact AddCommGrpCat.of (SitePicardClasses S)

/-- The element of the Picard group represented by a line bundle. -/
def sitePicardGroupMk (M : SiteLineBundle S) : sitePicardGroup S := sitePicardMk S M

/-- The Picard group identifies with ordinary degree-one cohomology of
the units sheaf. Its group law is the actual sheaf tensor, proved below. -/
def sitePicardAddEquivH1 : (sitePicardGroup S : Type _) ≃+ (unitSheaf S).H 1 where
  toEquiv := sitePicardEquivH1 S
  map_add' x y := by
    change sitePicardEquivH1 S ((sitePicardEquivH1 S).symm
      (sitePicardEquivH1 S x + sitePicardEquivH1 S y)) = _
    exact (sitePicardEquivH1 S).apply_symm_apply _

theorem sitePicard_add_mk (M N : SiteLineBundle S) :
    sitePicardGroupMk S M + sitePicardGroupMk S N =
      sitePicardGroupMk S ⟨((PresheafOfModules.sheafification (R := asRingSheaf S)
        (𝟙 (asRingSheaf S).obj)).obj (PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := S.obj) (M.1).val (N.1).val)),
        productFrame_locallyInhabited S M.1 N.1 M.2 N.2⟩ := by
  apply (sitePicardAddEquivH1 S).injective
  rw [map_add]
  exact (lineBundleClass_tensor S M.1 N.1 M.2 N.2).symm

theorem sitePicard_zero : (0 : sitePicardGroup S) =
    sitePicardGroupMk S ⟨SheafOfModules.unit (asRingSheaf S),unitFrame_locallyInhabited S⟩ := by
  apply (sitePicardAddEquivH1 S).injective
  rw [map_zero]
  exact (lineBundleClass_unit S).symm

/-- Every locally free rank-one module is genuinely tensor-invertible. -/
theorem siteLineBundle_tensor_inverse (M : SiteLineBundle S) :
    ∃ N : SiteLineBundle S, Nonempty
      (((PresheafOfModules.sheafification (R := asRingSheaf S)
        (𝟙 (asRingSheaf S).obj)).obj (PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := S.obj) (M.1).val (N.1).val)) ≅ SheafOfModules.unit (asRingSheaf S)) := by
  let invM : sitePicardGroup S := -sitePicardGroupMk S M
  obtain ⟨N,hN⟩ := sitePicardMk_surjective S invM
  have hN' : sitePicardGroupMk S N = -sitePicardGroupMk S M := hN
  refine ⟨N, ?_⟩
  let T : SiteLineBundle S := ⟨((PresheafOfModules.sheafification (R := asRingSheaf S)
      (𝟙 (asRingSheaf S).obj)).obj
        (PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := S.obj) M.1.val N.1.val)),
    productFrame_locallyInhabited S M.1 N.1 M.2 N.2⟩
  let E : SiteLineBundle S := ⟨SheafOfModules.unit (asRingSheaf S),unitFrame_locallyInhabited S⟩
  change (siteLineBundleSetoid S).r T E
  have he : sitePicardGroupMk S T = sitePicardGroupMk S E := by
    exact (sitePicard_add_mk S M N).symm.trans (by rw [hN',add_neg_cancel]; exact sitePicard_zero S)
  exact (sitePicardMk_eq_iff S T E).1 he

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
