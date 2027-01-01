module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.RingedSiteFrames
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.LineBundleFrames
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree

/-!
# Picard classes and degree-one cohomology of the units sheaf

Actual locally free rank-one module sheaves are classified up to actual
module isomorphism by the first cohomology of the units sheaf. The proof
identifies a frame with a native slice isomorphism and glues the local
linear maps attached to an equivariant frame-torsor isomorphism.
This is the bijection in Stacks Project Lemma 21.6.1 (tag 040E).
The tensor group law is established in RingedSitePicardTensor.
-/

@[expose] public section
open CategoryTheory Limits Opposite Abelian
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.CechExt
universe u v w a
noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
open CategoryTheory Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (S : Sheaf J CommRingCat.{w})
variable (M N : SheafOfModules.{w} (asRingSheaf S))
variable (hM : LocallyInhabited (frameSectionPresheaf S M) J)
variable (hN : LocallyInhabited (frameSectionPresheaf S N) J)

def frameBasis (U : Cᵒᵖ) (p : FrameSection S M U) :
    S.obj.obj U ≃ₗ[S.obj.obj U] M.val.obj U :=
  LinearEquiv.ofBijective ((LinearMap.id : S.obj.obj U →ₗ[S.obj.obj U] S.obj.obj U).smulRight p.1)
    (IsModuleFrame.bijective_smul S M p.2)

variable (e : AdditiveSheafTorsor.EquivariantIso (frameTorsor S M hM) (frameTorsor S N hN))

def frameMapAt (U : Cᵒᵖ) (p : FrameSection S M U) :
    M.val.obj U ≃ₗ[S.obj.obj U] N.val.obj U :=
  (frameBasis S M U p).symm.trans
    (frameBasis S N U (e.iso.hom.hom.app U p))

theorem frameMapAt_smul_generator (U : Cᵒᵖ) (p : FrameSection S M U) (r : S.obj.obj U) :
    frameMapAt S M N hM hN e U p (r • p.1) =
      r • (show FrameSection S N U from e.iso.hom.hom.app U p).1 := by
  change frameBasis S N U (e.iso.hom.hom.app U p)
      ((frameBasis S M U p).symm (frameBasis S M U p r)) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

theorem frameMapAt_independent (U : Cᵒᵖ) (p q : FrameSection S M U) (x : M.val.obj U) :
    frameMapAt S M N hM hN e U p x = frameMapAt S M N hM hN e U q x := by
  let a := (frameTorsor S M hM).delta U p q
  have hq : (frameTorsor S M hM).act U a p = q := (frameTorsor S M hM).delta_spec U p q
  have hq' : (unitAsUnit S U a : S.obj.obj U) • p.1 = q.1 :=
    congrArg Subtype.val hq
  have hEq := e.equivariant U a p
  rw [hq] at hEq
  have heq' :
      (show FrameSection S N U from e.iso.hom.hom.app U q).1 =
        (unitAsUnit S U a : S.obj.obj U) •
          (show FrameSection S N U from e.iso.hom.hom.app U p).1 :=
    congrArg Subtype.val hEq
  have hgen : frameMapAt S M N hM hN e U p q.1 =
      (show FrameSection S N U from e.iso.hom.hom.app U q).1 := by
    rw [← hq', frameMapAt_smul_generator]
    exact heq'.symm
  obtain ⟨r,hr⟩ := (IsModuleFrame.bijective_smul S M q.2).2 x
  change r • q.1 = x at hr
  rw [← hr, map_smul, hgen, frameMapAt_smul_generator]

theorem frameMapAt_natural {U V : Cᵒᵖ} (f : U ⟶ V) (p : FrameSection S M U)
    (x : M.val.obj U) :
    N.val.restrictₛₗ f (frameMapAt S M N hM hN e U p x) =
      frameMapAt S M N hM hN e V ((frameSectionPresheaf S M).map f p)
        (M.val.restrictₛₗ f x) := by
  obtain ⟨r,hr⟩ := (IsModuleFrame.bijective_smul S M p.2).2 x
  change r • p.1 = x at hr
  have h := congrArg Subtype.val (NatTrans.naturality_apply e.iso.hom.hom f p)
  change (show FrameSection S N V from
      e.iso.hom.hom.app V ((frameSectionPresheaf S M).map f p)).1 =
      N.val.restrictₛₗ f (show FrameSection S N U from e.iso.hom.hom.app U p).1 at h
  rw [← hr, frameMapAt_smul_generator, LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ]
  change S.obj.map f r • N.val.restrictₛₗ f (show FrameSection S N U from e.iso.hom.hom.app U p).1 =
    frameMapAt S M N hM hN e V ((frameSectionPresheaf S M).map f p)
      (S.obj.map f r • (show FrameSection S M V from (frameSectionPresheaf S M).map f p).1)
  rw [frameMapAt_smul_generator, h]

end TruthMines.Core.AlgebraicGeometry.EtaleMotives

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
open CategoryTheory Limits Opposite CechExt
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (S : Sheaf J CommRingCat.{w}) (M N : SheafOfModules.{w} (asRingSheaf S))
variable (hM : LocallyInhabited (frameSectionPresheaf S M) J)
variable (hN : LocallyInhabited (frameSectionPresheaf S N) J)
variable (e : AdditiveSheafTorsor.EquivariantIso (frameTorsor S M hM) (frameTorsor S N hN))

def frameChoice {U V : C} {f : V ⟶ U}
    (hf : localChoiceSieve (frameSectionPresheaf S M) U f) : FrameSection S M (op V) :=
  Classical.choice hf

def frameMapFamily (U : C) (x : M.val.obj (op U)) :
    Presieve.FamilyOfElements (N.val.presheaf ⋙ forget Ab.{w})
      (localChoiceSieve (frameSectionPresheaf S M) U).arrows :=
  fun V f hf => frameMapAt S M N hM hN e (op V) (frameChoice S M hf)
    (M.val.restrictₛₗ f.op x)

theorem frameMapFamily_compatible (U : C) (x : M.val.obj (op U)) :
    (frameMapFamily S M N hM hN e U x).Compatible := by
  intro V₁ V₂ W g₁ g₂ f₁ f₂ hf₁ hf₂ h
  change N.val.restrictₛₗ g₁.op (frameMapAt S M N hM hN e _ (frameChoice S M hf₁)
    (M.val.restrictₛₗ f₁.op x)) =
    N.val.restrictₛₗ g₂.op (frameMapAt S M N hM hN e _ (frameChoice S M hf₂)
    (M.val.restrictₛₗ f₂.op x))
  rw [frameMapAt_natural, frameMapAt_natural]
  have hx : M.val.restrictₛₗ g₁.op (M.val.restrictₛₗ f₁.op x) =
      M.val.restrictₛₗ g₂.op (M.val.restrictₛₗ f₂.op x) := by
    have hh := congrArg (fun k : W ⟶ U => M.val.restrictₛₗ k.op x) h
    simpa only [PresheafOfModules.restrictₛₗ_apply, op_comp, M.val.map_comp_apply] using hh
  rw [hx]
  exact frameMapAt_independent S M N hM hN e _ _ _ _

include hM in
theorem frameMapCoverSheaf (U : C) :
    (localChoiceSieve (frameSectionPresheaf S M) U).arrows.IsSheafFor
      (N.val.presheaf ⋙ forget Ab.{w}) :=
  (isSheaf_iff_isSheaf_of_type _ _).1
    ((sheafCompose J (forget Ab.{w})).obj ((SheafOfModules.toSheaf _).obj N)).property _
      (hM U)

def frameMapGlobal (U : C) (x : M.val.obj (op U)) : N.val.obj (op U) :=
  (frameMapCoverSheaf S M N hM U).amalgamate (frameMapFamily S M N hM hN e U x)
    (frameMapFamily_compatible S M N hM hN e U x)

theorem frameMapGlobal_restrict {U V : C} (f : V ⟶ U) (p : FrameSection S M (op V))
    (x : M.val.obj (op U)) :
    N.val.restrictₛₗ f.op (frameMapGlobal S M N hM hN e U x) =
      frameMapAt S M N hM hN e (op V) p (M.val.restrictₛₗ f.op x) := by
  let hf : localChoiceSieve (frameSectionPresheaf S M) U f := ⟨p⟩
  have h := (frameMapCoverSheaf S M N hM U).valid_glue
    (frameMapFamily_compatible S M N hM hN e U x) f hf
  change N.val.restrictₛₗ f.op (frameMapGlobal S M N hM hN e U x) =
    frameMapAt S M N hM hN e (op V) (frameChoice S M hf)
      (M.val.restrictₛₗ f.op x) at h
  exact h.trans (frameMapAt_independent S M N hM hN e _ _ _ _)

theorem frameMapGlobal_natural {U V : C} (f : V ⟶ U) (x : M.val.obj (op U)) :
    N.val.restrictₛₗ f.op (frameMapGlobal S M N hM hN e U x) =
      frameMapGlobal S M N hM hN e V (M.val.restrictₛₗ f.op x) := by
  apply (frameMapCoverSheaf S M N hM V).isSeparatedFor.ext
  intro W g hg
  let p := frameChoice S M hg
  change N.val.restrictₛₗ g.op (N.val.restrictₛₗ f.op (frameMapGlobal S M N hM hN e U x)) =
    N.val.restrictₛₗ g.op (frameMapGlobal S M N hM hN e V (M.val.restrictₛₗ f.op x))
  have h₁ := frameMapGlobal_restrict S M N hM hN e (g ≫ f) p x
  have h₂ := frameMapGlobal_restrict S M N hM hN e g p (M.val.restrictₛₗ f.op x)
  simp only [PresheafOfModules.restrictₛₗ_apply, op_comp, N.val.map_comp_apply,
    M.val.map_comp_apply] at h₁ h₂ ⊢
  exact h₁.trans h₂.symm

theorem frameMapGlobal_add (U : C) (x y : M.val.obj (op U)) :
    frameMapGlobal S M N hM hN e U (x+y) =
      frameMapGlobal S M N hM hN e U x + frameMapGlobal S M N hM hN e U y := by
  apply (frameMapCoverSheaf S M N hM U).isSeparatedFor.ext
  intro V f hf
  let p := frameChoice S M hf
  change N.val.restrictₛₗ f.op (frameMapGlobal S M N hM hN e U (x+y)) =
    N.val.restrictₛₗ f.op
      (frameMapGlobal S M N hM hN e U x + frameMapGlobal S M N hM hN e U y)
  rw [map_add, frameMapGlobal_restrict S M N hM hN e f p,
    frameMapGlobal_restrict S M N hM hN e f p,
    frameMapGlobal_restrict S M N hM hN e f p, map_add, map_add]

theorem frameMapGlobal_smul (U : C) (r : S.obj.obj (op U)) (x : M.val.obj (op U)) :
    frameMapGlobal S M N hM hN e U (r • x) =
      r • frameMapGlobal S M N hM hN e U x := by
  apply (frameMapCoverSheaf S M N hM U).isSeparatedFor.ext
  intro V f hf
  let p := frameChoice S M hf
  change N.val.restrictₛₗ f.op (frameMapGlobal S M N hM hN e U (r • x)) =
    N.val.restrictₛₗ f.op (r • frameMapGlobal S M N hM hN e U x)
  rw [LinearMap.map_smulₛₗ, frameMapGlobal_restrict S M N hM hN e f p,
    frameMapGlobal_restrict S M N hM hN e f p, LinearMap.map_smulₛₗ]
  exact (frameMapAt S M N hM hN e (op V) p).map_smul _ _

def frameModuleHom : M ⟶ N where
  val :=
    { app := fun U => ModuleCat.ofHom
        { toFun := fun x => frameMapGlobal S M N hM hN e U.unop x
          map_add' := frameMapGlobal_add S M N hM hN e U.unop
          map_smul' := frameMapGlobal_smul S M N hM hN e U.unop }
      naturality f := by
        ext x
        exact (frameMapGlobal_natural S M N hM hN e f.unop x).symm }

theorem frameMapGlobal_on_frame (U : C) (p : FrameSection S M (op U))
    (x : M.val.obj (op U)) :
    frameMapGlobal S M N hM hN e U x = frameMapAt S M N hM hN e _ p x := by
  have h := frameMapGlobal_restrict S M N hM hN e (𝟙 U) p x
  simp only [op_id, PresheafOfModules.restrictₛₗ_apply, M.val.map_id, N.val.map_id] at h
  exact h

theorem frameMapAt_inverse (U : Cᵒᵖ) (p : FrameSection S M U) (x : M.val.obj U) :
    frameMapAt S N M hN hM (AdditiveSheafTorsor.equivariantIsoSymm (unitSheaf S) e)
      U (e.iso.hom.hom.app U p) (frameMapAt S M N hM hN e U p x) = x := by
  obtain ⟨r, hr⟩ := (IsModuleFrame.bijective_smul S M p.2).2 x
  change r • p.1 = x at hr
  rw [← hr, frameMapAt_smul_generator, frameMapAt_smul_generator]
  have hh := congrArg (fun f => f.hom.app U p) e.iso.hom_inv_id
  change e.iso.inv.hom.app U (e.iso.hom.hom.app U p) = p at hh
  exact congrArg (fun q : FrameSection S M U => r • q.1) hh

theorem frameModuleHom_inverse :
    frameModuleHom S M N hM hN e ≫
      frameModuleHom S N M hN hM (AdditiveSheafTorsor.equivariantIsoSymm (unitSheaf S) e) =
        𝟙 M := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  ext x
  change frameMapGlobal S N M hN hM (AdditiveSheafTorsor.equivariantIsoSymm (unitSheaf S) e)
    U.unop (frameMapGlobal S M N hM hN e U.unop x) = x
  apply (frameMapCoverSheaf S M M hM U.unop).isSeparatedFor.ext
  intro V f hf
  let p := frameChoice S M hf
  let q : FrameSection S N (op V) := e.iso.hom.hom.app _ p
  change M.val.restrictₛₗ f.op
    (frameMapGlobal S N M hN hM (AdditiveSheafTorsor.equivariantIsoSymm (unitSheaf S) e)
      U.unop (frameMapGlobal S M N hM hN e U.unop x)) = M.val.restrictₛₗ f.op x
  rw [frameMapGlobal_restrict S N M hN hM _ f q,
    frameMapGlobal_restrict S M N hM hN e f p]
  exact frameMapAt_inverse S M N hM hN e (op V) p _

def frameModuleIso : M ≅ N where
  hom := frameModuleHom S M N hM hN e
  inv := frameModuleHom S N M hN hM (AdditiveSheafTorsor.equivariantIsoSymm (unitSheaf S) e)
  hom_inv_id := frameModuleHom_inverse S M N hM hN e
  inv_hom_id := by
    exact frameModuleHom_inverse S N M hN hM
      (AdditiveSheafTorsor.equivariantIsoSymm (unitSheaf S) e)

end TruthMines.Core.AlgebraicGeometry.EtaleMotives

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
open CategoryTheory Limits Opposite CechExt
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (S : Sheaf J CommRingCat.{w}) (M : SheafOfModules.{w} (asRingSheaf S))
variable (U : C)

abbrev SliceFrame :=
  SheafOfModules.unit ((asRingSheaf S).over U) ≅ M.over U

def frameSectionToIso (p : FrameSection S M (op U)) : SliceFrame S M U :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso <|
    PresheafOfModules.isoMk (fun V =>
      (frameBasis S M (op V.unop.left)
        ((frameSectionPresheaf S M).map V.unop.hom.op p)).toModuleIso) (by
      intro V W f
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro r
      change S.obj.obj (op V.unop.left) at r
      change S.obj.map f.unop.left.op r • M.val.restrictₛₗ W.unop.hom.op p.1 =
        M.val.restrictₛₗ f.unop.left.op (r • M.val.restrictₛₗ V.unop.hom.op p.1)
      rw [LinearMap.map_smulₛₗ]
      congr 1
      have hh := congrArg (fun g : W.unop.left ⟶ U => M.val.restrictₛₗ g.op p.1)
        (Over.w f.unop)
      simpa only [PresheafOfModules.restrictₛₗ_apply, op_comp, M.val.map_comp_apply] using hh.symm)

def sliceFrameBasis (e : SliceFrame S M U) (V : C) (f : V ⟶ U) :
    S.obj.obj (op V) ≃ₗ[S.obj.obj (op V)] M.val.obj (op V) :=
  ((SheafOfModules.evaluation (R := (asRingSheaf S).over U) (op (Over.mk f))).mapIso e).toLinearEquiv

theorem sliceFrameBasis_restrict (e : SliceFrame S M U) {V W : C}
    (f : V ⟶ U) (g : W ⟶ V) (r : S.obj.obj (op V)) :
    M.val.restrictₛₗ g.op (sliceFrameBasis S M U e V f r) =
      sliceFrameBasis S M U e W (g ≫ f) (S.obj.map g.op r) := by
  let k : Over.mk (g ≫ f) ⟶ Over.mk f := Over.homMk g rfl
  exact (PresheafOfModules.naturality_apply e.hom.val k.op r).symm

theorem sliceFrameBasis_apply (e : SliceFrame S M U) (V : C) (f : V ⟶ U)
    (r : S.obj.obj (op V)) :
    sliceFrameBasis S M U e V f r =
      r • M.val.restrictₛₗ f.op (sliceFrameBasis S M U e U (𝟙 U) 1) := by
  have hh := sliceFrameBasis_restrict S M U e (𝟙 U) f 1
  simp only [Category.comp_id, map_one] at hh
  have h := (sliceFrameBasis S M U e V f).map_smul r 1
  rw [smul_eq_mul, mul_one] at h
  rw [h, hh]

def frameSectionOfIso (e : SliceFrame S M U) : FrameSection S M (op U) :=
  ⟨sliceFrameBasis S M U e U (𝟙 U) 1, by
    intro V f
    have hh := (sliceFrameBasis S M U e V.unop f.unop).bijective
    change Function.Bijective (fun r : S.obj.obj V =>
      r • M.val.restrictₛₗ f (sliceFrameBasis S M U e U (𝟙 U) 1))
    have he := funext (sliceFrameBasis_apply S M U e V.unop f.unop)
    exact he ▸ hh⟩

theorem nonempty_sliceFrame_iff :
    Nonempty (SliceFrame S M U) ↔ Nonempty (FrameSection S M (op U)) :=
  ⟨fun ⟨e⟩ => ⟨frameSectionOfIso S M U e⟩, fun ⟨p⟩ => ⟨frameSectionToIso S M U p⟩⟩

end TruthMines.Core.AlgebraicGeometry.EtaleMotives

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
open CategoryTheory Limits Opposite CechExt Abelian
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (S : Sheaf J CommRingCat.{w})
variable {M N : SheafOfModules.{w} (asRingSheaf S)} (e : M ≅ N)

def transportModuleFrame (U : Cᵒᵖ) (p : FrameSection S M U) : FrameSection S N U :=
  ⟨e.hom.val.app U p.1, by
    intro V f
    let ev := ((SheafOfModules.evaluation (R := asRingSheaf S) V).mapIso e).toLinearEquiv
    have h : (fun r : S.obj.obj V => r • N.val.restrictₛₗ f (e.hom.val.app U p.1)) =
        ev ∘ (fun r : S.obj.obj V => r • M.val.restrictₛₗ f p.1) := by
      funext r
      have hh := (PresheafOfModules.naturality_apply e.hom.val f p.1).symm
      change N.val.restrictₛₗ f (e.hom.val.app U p.1) =
        e.hom.val.app V (M.val.restrictₛₗ f p.1) at hh
      rw [hh]
      exact ((e.hom.val.app V).hom.map_smul r _).symm
    rw [h]
    exact ev.bijective.comp (p.2 V f)⟩

theorem transportModuleFrame_map {U V : Cᵒᵖ} (f : U ⟶ V) (p : FrameSection S M U) :
    (frameSectionPresheaf S N).map f (transportModuleFrame S e U p) =
      transportModuleFrame S e V ((frameSectionPresheaf S M).map f p) := by
  apply Subtype.ext
  exact (PresheafOfModules.naturality_apply e.hom.val f p.1).symm

theorem transportModuleFrame_action (U : Cᵒᵖ) (r : (unitSheaf S).obj.obj U)
    (p : FrameSection S M U) :
    transportModuleFrame S e U (frameAct S M U r p) =
      frameAct S N U r (transportModuleFrame S e U p) := by
  apply Subtype.ext
  exact (e.hom.val.app U).hom.map_smul _ _

def transportFrameMap : frameSheaf S M ⟶ frameSheaf S N where
  hom :=
    { app U := ↾transportModuleFrame S e U
      naturality U V f := by
        ext p
        exact (transportModuleFrame_map S e f p).symm }

theorem transportFrameMap_action (U : Cᵒᵖ) (r : (unitSheaf S).obj.obj U)
    (p : FrameSection S M U) :
    (transportFrameMap S e).hom.app U (frameAct S M U r p) =
      frameAct S N U r ((transportFrameMap S e).hom.app U p) :=
  transportModuleFrame_action S e U r p

include e in
theorem locallyInhabited_frame_transport (hM : LocallyInhabited (frameSectionPresheaf S M) J) :
    LocallyInhabited (frameSectionPresheaf S N) J := by
  intro U
  refine J.superset_covering ?_ (hM U)
  intro V f hf
  obtain ⟨p⟩ := hf
  exact ⟨transportModuleFrame S e (op V) p⟩

variable [HasSheafify J Ab.{w}] [J.WEqualsLocallyBijective Ab.{w}]
variable [HasExt.{a} (Sheaf J Ab.{w})]
variable (hM : LocallyInhabited (frameSectionPresheaf S M) J)
variable (hN : LocallyInhabited (frameSectionPresheaf S N) J)

def lineBundleClass (M : SheafOfModules.{w} (asRingSheaf S))
    (h : LocallyInhabited (frameSectionPresheaf S M) J) : (unitSheaf S).H 1 :=
  (frameTorsor S M h).classH

include e in
theorem lineBundleClass_iso :
    lineBundleClass S N hN = (lineBundleClass S M hM : (unitSheaf S).H 1) := by
  have h := AdditiveSheafTorsor.classH_natural (frameTorsor S M hM) (frameTorsor S N hN)
    (𝟙 (unitSheaf S)) (transportFrameMap S e) (transportFrameMap_action S e)
  simpa only [Ext.comp_mk₀_id, lineBundleClass] using h

theorem lineBundleClass_eq_iff :
    (lineBundleClass S M hM : (unitSheaf S).H 1) = lineBundleClass S N hN ↔ Nonempty (M ≅ N) := by
  constructor
  · intro h
    obtain ⟨i⟩ := (AdditiveSheafTorsor.equivariantIso_iff_class
      (frameTorsor S M hM) (frameTorsor S N hN)).2 h
    exact ⟨frameModuleIso S M N hM hN i⟩
  · rintro ⟨i⟩
    exact (lineBundleClass_iso S i hM hN).symm

variable [EnoughInjectives (Sheaf J Ab.{w})]

theorem lineBundleClass_surjective (c : (unitSheaf S).H 1) :
    ∃ M : SheafOfModules.{w} (asRingSheaf S),
      ∃ hM : LocallyInhabited (frameSectionPresheaf S M) J, lineBundleClass S M hM = c := by
  obtain ⟨T,hT⟩ := AdditiveSheafTorsor.classH_surjective (unitSheaf S) c
  refine ⟨associatedModule S T, associatedFrame_locallyInhabited S T, ?_⟩
  have h := AdditiveSheafTorsor.equivariantIso_class T (associatedFrameTorsor S T)
    (associatedFrameIso S T)
  exact h.symm.trans hT

end TruthMines.Core.AlgebraicGeometry.EtaleMotives



namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
open CategoryTheory Limits Opposite Abelian CechExt
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (S : Sheaf J CommRingCat.{w})

def unitModuleFrame (U : Cᵒᵖ) :
    FrameSection S (SheafOfModules.unit (asRingSheaf S)) U :=
  ⟨(1 : S.obj.obj U), by
    intro V f
    change Function.Bijective (fun r : S.obj.obj V => r * S.obj.map f (1 : S.obj.obj U))
    simp only [map_one, mul_one]
    exact Function.bijective_id⟩

theorem unitModuleFrame_map {U V : Cᵒᵖ} (f : U ⟶ V) :
    (frameSectionPresheaf S (SheafOfModules.unit (asRingSheaf S))).map f (unitModuleFrame S U) =
      unitModuleFrame S V := by
  apply Subtype.ext
  change S.obj.map f (1 : S.obj.obj U) = (1 : S.obj.obj V)
  exact (S.obj.map f).hom.map_one

theorem unitFrame_locallyInhabited : LocallyInhabited
    (frameSectionPresheaf S (SheafOfModules.unit (asRingSheaf S))) J := by
  intro U
  refine J.superset_covering ?_ (J.top_mem U)
  intro V f _
  exact ⟨unitModuleFrame S (op V)⟩

variable [HasSheafify J Ab.{w}] [J.WEqualsLocallyBijective Ab.{w}]
variable [HasExt.{a} (Sheaf J Ab.{w})]

theorem lineBundleClass_unit :
    (lineBundleClass S (SheafOfModules.unit (asRingSheaf S))
      (unitFrame_locallyInhabited S) : (unitSheaf S).H 1) = 0 := by
  apply (AdditiveSheafTorsor.classH_eq_zero_iff_section
    (frameTorsor S (SheafOfModules.unit (asRingSheaf S)) (unitFrame_locallyInhabited S))).2
  refine ⟨{ app := fun U => ↾fun _ => unitModuleFrame S U
            naturality := ?_ }⟩
  intro U V f
  ext x
  exact (unitModuleFrame_map S f).symm

/-- Locally free rank-one native sheaves of modules on the ringed site. -/
abbrev SiteLineBundle :=
  {M : SheafOfModules.{w} (asRingSheaf S) // LocallyInhabited (frameSectionPresheaf S M) J}

def siteLineBundleSetoid : Setoid (SiteLineBundle S) where
  r M N := Nonempty (M.1 ≅ N.1)
  iseqv :=
    { refl := fun M => ⟨Iso.refl M.1⟩
      symm := fun ⟨i⟩ => ⟨i.symm⟩
      trans := fun ⟨i⟩ ⟨j⟩ => ⟨i ≪≫ j⟩ }

/-- Isomorphism classes of actual locally free rank-one module sheaves. -/
abbrev SitePicardClasses := Quotient (siteLineBundleSetoid S)

/-- The class of a native rank-one module sheaf. -/
def sitePicardMk (M : SiteLineBundle S) : SitePicardClasses S :=
  Quotient.mk (siteLineBundleSetoid S) M

theorem sitePicardMk_eq_iff (M N : SiteLineBundle S) :
    sitePicardMk S M = sitePicardMk S N ↔ Nonempty (M.1 ≅ N.1) := by
  constructor
  · intro h
    exact Quotient.exact h
  · intro h
    exact Quotient.sound h

theorem sitePicardMk_surjective : Function.Surjective (sitePicardMk S) :=
  fun X => Quotient.exists_rep X

def sitePicardClass : SitePicardClasses S → (unitSheaf S).H 1 :=
  Quotient.lift (fun M => lineBundleClass S M.1 M.2)
    (fun M N ⟨e⟩ => (lineBundleClass_iso S e M.2 N.2).symm)

theorem sitePicardClass_injective : Function.Injective (sitePicardClass S) := by
  intro x y
  obtain ⟨M,rfl⟩ := sitePicardMk_surjective S x
  obtain ⟨N,rfl⟩ := sitePicardMk_surjective S y
  intro h
  exact (sitePicardMk_eq_iff S M N).2 ((lineBundleClass_eq_iff S M.2 N.2).1 h)

variable [EnoughInjectives (Sheaf J Ab.{w})]

theorem sitePicardClass_surjective :
    Function.Surjective (sitePicardClass S : SitePicardClasses S → (unitSheaf S).H 1) := by
  intro c
  obtain ⟨M,hM,h⟩ := lineBundleClass_surjective S c
  exact ⟨sitePicardMk S ⟨M,hM⟩,h⟩

def sitePicardEquivH1 : SitePicardClasses S ≃ (unitSheaf S).H 1 :=
  Equiv.ofBijective (sitePicardClass S)
    ⟨sitePicardClass_injective S,sitePicardClass_surjective S⟩

@[simp] theorem sitePicardEquivH1_mk (M : SiteLineBundle S) :
    sitePicardEquivH1 S (sitePicardMk S M) = (lineBundleClass S M.1 M.2 : (unitSheaf S).H 1) := rfl

end TruthMines.Core.AlgebraicGeometry.EtaleMotives

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
open CategoryTheory Limits Opposite CechExt Abelian _root_.AlgebraicGeometry TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X : Scheme.{u}} (M : X.Modules)

/-- The general local-frame condition is exactly the existing scheme
line-bundle condition, on the genuine Zariski site. -/
theorem locallyInhabited_frame_iff_scheme :
    LocallyInhabited (frameSectionPresheaf X.sheaf M) (Opens.grothendieckTopology X) ↔
      IsRankOneSchemeModule M := by
  constructor
  · intro h x
    obtain ⟨U,f,hU,hx⟩ := (Opens.mem_grothendieckTopology X).1 (h ⊤) x (by trivial)
    exact ⟨U,hx,(nonempty_sliceFrame_iff X.sheaf M U).2 hU⟩
  · intro h U
    apply (Opens.mem_grothendieckTopology X).2
    intro x hx
    obtain ⟨V,hV,hf⟩ := h x
    obtain ⟨p⟩ := (nonempty_sliceFrame_iff X.sheaf M V).1 hf
    exact ⟨V ⊓ U,homOfLE inf_le_right,⟨(frameSectionPresheaf X.sheaf M).map
      (homOfLE inf_le_left).op p⟩,hV,hx⟩

end TruthMines.Core.AlgebraicGeometry.EtaleMotives


namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
open CategoryTheory Limits Opposite CechExt
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (S : Sheaf J CommRingCat.{w}) (M : SheafOfModules.{w} (asRingSheaf S))
variable [∀ U : C, HasWeakSheafify (J.over U) Ab.{w}]
variable [∀ U : C, (J.over U).WEqualsLocallyBijective Ab.{w}]

/-- The actual local-frame condition is equivalent to Mathlib's native
local generator data with an isomorphism from a one-generator free module
on every covering chart. -/
theorem locallyInhabited_frame_iff_native :
    LocallyInhabited (frameSectionPresheaf S M) J ↔
      ∃ q : M.LocalGeneratorsData.{max u w}, q.IsLocallyFreeData ∧
        ∀ i, Nonempty (Unique (q.generators i).I) := by
  constructor
  · intro h
    let I := Σ U : C, FrameSection S M (op U)
    let X : I → C := Sigma.fst
    let e (i : I) : SheafOfModules.free (R := (asRingSheaf S).over i.1) PUnit.{w+1} ≅ M.over i.1 :=
      (coproductUniqueIso (fun _ : PUnit.{w+1} => SheafOfModules.unit ((asRingSheaf S).over i.1))) ≪≫
        frameSectionToIso S M i.1 i.2
    let q : M.LocalGeneratorsData.{max u w} :=
      { I := I
        X := X
        coversTop := fun U => J.superset_covering (fun V f hf => by
          obtain ⟨p⟩ := hf
          exact ⟨⟨V,p⟩,⟨𝟙 V⟩⟩) (h U)
        generators i := (SheafOfModules.free.generatingSections PUnit.{w+1}).ofEpi (e i).hom }
    refine ⟨q,⟨?_⟩,?_⟩
    · intro i
      change IsIso (((SheafOfModules.free.generatingSections PUnit.{w+1}).ofEpi (e i).hom).π)
      rw [SheafOfModules.GeneratingSections.ofEpi_π, SheafOfModules.free.generatingSections_π]
      infer_instance
    · intro i
      change Nonempty (Unique PUnit.{w+1})
      exact ⟨inferInstance⟩
  · rintro ⟨q,hq,hRank⟩ U
    letI : q.IsLocallyFreeData := hq
    refine J.superset_covering ?_ (q.coversTop U)
    intro V f hf
    obtain ⟨i,⟨g⟩⟩ := hf
    letI : Unique (q.generators i).I := Classical.choice (hRank i)
    let e : SliceFrame S M (q.X i) :=
      (coproductUniqueIso (fun _ : (q.generators i).I =>
        SheafOfModules.unit ((asRingSheaf S).over (q.X i)))).symm ≪≫
          asIso (q.generators i).π
    exact ⟨(frameSectionPresheaf S M).map g.op (frameSectionOfIso S M (q.X i) e)⟩

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
