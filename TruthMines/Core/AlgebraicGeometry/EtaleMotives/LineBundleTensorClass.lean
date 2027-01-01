module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProEtaleLineBundleH1
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.TensorModuleFrames

/-!
# Tensor additivity of the genuine line-bundle cohomology class

Use simultaneous actual frame charts of both modules. This choice
presheaf is locally inhabited and refines the choices of each factor
and of their actual sheaf tensor product. Their transition-unit
cocycles satisfy the multiplicative tensor formula, which becomes
addition of the native degree-one classes.
-/

@[expose] public section

open CategoryTheory Limits Opposite _root_.AlgebraicGeometry

universe u
noncomputable section
open TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ZariskiHKR.DenseModuleSite

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{u}} (M N : X.Modules)

/-- Simultaneous genuine trivializing choices for two scheme modules. -/
def commonProEtaleFrameChoices : X.ProEtᵒᵖ ⥤ Type (u+1) where
  obj U := (proEtaleFrameChoices M).obj U × (proEtaleFrameChoices N).obj U
  map f := ↾fun p => ((proEtaleFrameChoices M).map f p.1, (proEtaleFrameChoices N).map f p.2)
  map_id U := by
    apply ConcreteCategory.hom_ext
    intro p
    apply Prod.ext
    · exact congrArg (fun f => f p.1) ((proEtaleFrameChoices M).map_id U)
    · exact congrArg (fun f => f p.2) ((proEtaleFrameChoices N).map_id U)
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro p
    apply Prod.ext
    · exact congrArg (fun k => k p.1) ((proEtaleFrameChoices M).map_comp f g)
    · exact congrArg (fun k => k p.2) ((proEtaleFrameChoices N).map_comp f g)

theorem commonProEtaleFrameChoices_locallyInhabited (hM : IsRankOneSchemeModule M)
    (hN : IsRankOneSchemeModule N) :
    CechExt.LocallyInhabited (commonProEtaleFrameChoices M N) (Scheme.ProEt.topology X) := by
  intro U
  have e : CechExt.localChoiceSieve (commonProEtaleFrameChoices M N) U =
      CechExt.localChoiceSieve (proEtaleFrameChoices M) U ⊓ CechExt.localChoiceSieve (proEtaleFrameChoices N) U := by
    ext V f
    change Nonempty ((proEtaleFrameChoices M).obj (op V) × (proEtaleFrameChoices N).obj (op V)) ↔
      Nonempty ((proEtaleFrameChoices M).obj (op V)) ∧ Nonempty ((proEtaleFrameChoices N).obj (op V))
    exact ⟨fun ⟨p,q⟩ => ⟨⟨p⟩,⟨q⟩⟩, fun ⟨⟨p⟩,⟨q⟩⟩ => ⟨(p,q)⟩⟩
  rw [e]
  exact GrothendieckTopology.intersection_covering _
    (proEtaleFrameChoices_locallyInhabited M hM U) (proEtaleFrameChoices_locallyInhabited N hN U)

def commonFrameChoiceFst : commonProEtaleFrameChoices M N ⟶ proEtaleFrameChoices M where
  app _U := ↾Prod.fst
  naturality _U _V _f := rfl

def commonFrameChoiceSnd : commonProEtaleFrameChoices M N ⟶ proEtaleFrameChoices N where
  app _U := ↾Prod.snd
  naturality _U _V _f := rfl

variable {U : X.ProEt}

/-- Two actual choices give a choice of product frame on the
intersection of their charts. -/
def tensorFrameChoice (p : ProEtaleFrameChoice M U) (q : ProEtaleFrameChoice N U) :
    ProEtaleFrameChoice (sheafTensor X.sheaf M N) U :=
  ULift.up ⟨⟨(chartOf p).1 ⊓ (chartOf q).1,
    tensorOpenFrame M N (restrictOpenModuleFrame (chartOf p).2 inf_le_left)
      (restrictOpenModuleFrame (chartOf q).2 inf_le_right)⟩,
    fun x => ⟨p.down.prop x, q.down.prop x⟩⟩

/-- The simultaneous choices refine those of the actual tensor
product sheaf. -/
def commonFrameChoiceTensor :
    commonProEtaleFrameChoices M N ⟶ proEtaleFrameChoices (sheafTensor X.sheaf M N) where
  app U := ↾fun p => tensorFrameChoice M N p.1 p.2
  naturality U V f := by
    apply ConcreteCategory.hom_ext
    intro p
    apply ULift.ext
    apply Subtype.ext
    rfl

/-- The transition unit of the genuine tensor choice is the product
of the transition units of the two actual factors. -/
theorem proEtaleFrameRatio_tensor (p p' : ProEtaleFrameChoice M U) (q q' : ProEtaleFrameChoice N U) :
    proEtaleFrameRatio (tensorFrameChoice M N p q) (tensorFrameChoice M N p' q') =
      proEtaleFrameRatio p p' * proEtaleFrameRatio q q' := by
  let V := (chartOf p).1 ⊓ (chartOf q).1
  let V' := (chartOf p').1 ⊓ (chartOf q').1
  let W := V ⊓ V'
  let ep := restrictOpenModuleFrame (chartOf p).2 (inf_le_left : V ≤ (chartOf p).1)
  let eq := restrictOpenModuleFrame (chartOf q).2 (inf_le_right : V ≤ (chartOf q).1)
  let ep' := restrictOpenModuleFrame (chartOf p').2 (inf_le_left : V' ≤ (chartOf p').1)
  let eq' := restrictOpenModuleFrame (chartOf q').2 (inf_le_right : V' ≤ (chartOf q').1)
  have hp : W ≤ (chartOf p).1 := inf_le_left.trans inf_le_left
  have hq : W ≤ (chartOf q).1 := inf_le_left.trans inf_le_right
  have hp' : W ≤ (chartOf p').1 := inf_le_right.trans inf_le_left
  have hq' : W ≤ (chartOf q').1 := inf_le_right.trans inf_le_right
  have hw : (⊤ : U.left.Opens) ≤ U.hom ⁻¹ᵁ W := by
    dsimp only [W,V,V']
    rw [Scheme.Hom.preimage_inf, Scheme.Hom.preimage_inf, Scheme.Hom.preimage_inf]
    exact le_inf (le_inf (choice_le_preimage p) (choice_le_preimage q))
      (le_inf (choice_le_preimage p') (choice_le_preimage q'))
  let μ := pullFrameUnit U.hom W hw
  have hM : openFrameTransition ep ep' (inf_le_left : W ≤ V) (inf_le_right : W ≤ V') =
      openFrameTransition (chartOf p).2 (chartOf p').2 hp hp' := by
    dsimp only [ep, ep', openFrameTransition]
    rw [openFrameEquiv_restrictFrame, openFrameEquiv_restrictFrame]
  have hN : openFrameTransition eq eq' (inf_le_left : W ≤ V) (inf_le_right : W ≤ V') =
      openFrameTransition (chartOf q).2 (chartOf q').2 hq hq' := by
    dsimp only [eq, eq', openFrameTransition]
    rw [openFrameEquiv_restrictFrame, openFrameEquiv_restrictFrame]
  calc
    _ = μ (openFrameTransition (tensorOpenFrame M N ep eq) (tensorOpenFrame M N ep' eq')
        (inf_le_left : W ≤ V) (inf_le_right : W ≤ V')) := rfl
    _ = μ (openFrameTransition ep ep' inf_le_left inf_le_right *
        openFrameTransition eq eq' inf_le_left inf_le_right) :=
      congrArg μ (tensorOpenFrameTransition_mul ep eq ep' eq' inf_le_left inf_le_right)
    _ = μ (openFrameTransition (chartOf p).2 (chartOf p').2 hp hp' *
        openFrameTransition (chartOf q).2 (chartOf q').2 hq hq') :=
      congrArg μ (congrArg₂ (· * ·) hM hN)
    _ = μ (openFrameTransition (chartOf p).2 (chartOf p').2 hp hp') *
        μ (openFrameTransition (chartOf q).2 (chartOf q').2 hq hq') := map_mul μ _ _
    _ = _ := congrArg₂ (· * ·) (proEtaleFrameRatio_smaller p p' W hp hp' hw)
      (proEtaleFrameRatio_smaller q q' W hq hq' hw)

/-- On simultaneous trivializations, the actual tensor transition
cocycle is the sum of the actual factor cocycles. -/
theorem proEtaleFrameCocycle_tensor :
    (proEtaleFrameCocycle (sheafTensor X.sheaf M N)).refine (commonFrameChoiceTensor M N) =
      ((proEtaleFrameCocycle M).refine (commonFrameChoiceFst M N)).add
        ((proEtaleFrameCocycle N).refine (commonFrameChoiceSnd M N)) := by
  apply CechExt.Cocycle.ext
  funext U p q
  change ULift.up (Additive.ofMul (proEtaleFrameRatio (tensorFrameChoice M N p.1 p.2)
      (tensorFrameChoice M N q.1 q.2))) =
    ULift.up (Additive.ofMul (proEtaleFrameRatio p.1 q.1 * proEtaleFrameRatio p.2 q.2))
  exact congrArg (fun x => ULift.up (Additive.ofMul x)) (proEtaleFrameRatio_tensor M N p.1 q.1 p.2 q.2)

/-- The actual sheaf tensor corresponds to addition of the genuine
multiplicative-group cohomology classes. -/
theorem lineBundleProEtaleClass_tensor_add (hM : IsRankOneSchemeModule M) (hN : IsRankOneSchemeModule N) :
    lineBundleProEtaleClass (sheafTensor X.sheaf M N) (isRankOneSchemeModule_tensor hM hN) =
      lineBundleProEtaleClass M hM + lineBundleProEtaleClass N hN := by
  let J := Scheme.ProEt.topology X
  let B := gmProEtaleSheaf X
  have hC := commonProEtaleFrameChoices_locallyInhabited M N hM hN
  have hT := proEtaleFrameChoices_locallyInhabited (sheafTensor X.sheaf M N)
    (isRankOneSchemeModule_tensor hM hN)
  have eT := CechExt.cocycleClass_refine (proEtaleFrameChoices (sheafTensor X.sheaf M N)) J B
    hT hC (proEtaleFrameCocycle (sheafTensor X.sheaf M N)) (commonFrameChoiceTensor M N)
  have eM := CechExt.cocycleClass_refine (proEtaleFrameChoices M) J B
    (proEtaleFrameChoices_locallyInhabited M hM) hC (proEtaleFrameCocycle M) (commonFrameChoiceFst M N)
  have eN := CechExt.cocycleClass_refine (proEtaleFrameChoices N) J B
    (proEtaleFrameChoices_locallyInhabited N hN) hC (proEtaleFrameCocycle N) (commonFrameChoiceSnd M N)
  rw [proEtaleFrameCocycle_tensor, CechExt.cocycleClass_add, eM, eN] at eT
  exact eT.symm

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
