module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProEtaleZariskiTorsors
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.LineBundleTensorClass

/-! # Comparison with genuine line-bundle frame classes
The unit of every pair of frames agrees with the native torsor difference,
and pullback along a choice of open chart identifies its Čech class. -/

@[expose] public section
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry Opposite TopologicalSpace
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.CechExt
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.PicardDescent

variable {X : Scheme.{u}}

theorem openUnitPull_eq (U : X.Opens) (a : Γ(X,U)ˣ) :
    (Additive.toMul ((coeff (op U)).symm (Additive.ofMul a)).down) =
      pullFrameUnit U.ι U (by simp) a := by
  change Units.map ((X.restrictFunctorΓ).inv.app (op U)).hom.toMonoidHom a = _
  unfold pullFrameUnit
  rw [Scheme.Opens.ι_appLE]
  congr 1

theorem coeff_pull_eq (Q : X.ProEt) (U : X.Opens) (h : ∀ x : Q.left, Q.hom x ∈ U)
    (a : Γ(X,U)ˣ) :
    (gmProEtaleSheaf X).obj.map (openFactorPro Q U h).op ((coeff (op U)).symm (Additive.ofMul a)) =
      ULift.up (Additive.ofMul (pullFrameUnit Q.hom U (fun x _ => h x) a)) := by
  let g := (openFactorPro Q U h).left
  change ULift.up (Additive.ofMul (Units.map g.appTop.hom.toMonoidHom
    (Additive.toMul ((coeff (op U)).symm (Additive.ofMul a)).down))) = _
  apply congrArg (fun x => ULift.up (Additive.ofMul x))
  calc
    _ = Units.map g.appTop.hom.toMonoidHom (pullFrameUnit U.ι U (by simp) a) :=
      congrArg _ (openUnitPull_eq U a)
    _ = _ := (pullFrameUnit_comp U.ι g U (by simp) a).trans
      (congrArg (fun m => m a) (pullFrameUnit_congr (MorphismProperty.Over.w (openFactorPro Q U h)) U _ _))

variable (M : X.Modules)
def openFrameSection {U V : X.Opens} (e : OpenModuleFrame M V) (h : U ≤ V) :
    FrameSection X.sheaf M (op U) :=
  (frameSectionPresheaf X.sheaf M).map (homOfLE h).op (frameSectionOfIso X.sheaf M V e)

theorem openFrameSection_val {U V : X.Opens} (e : OpenModuleFrame M V) (h : U ≤ V) :
    (openFrameSection M e h).val = openFrameEquiv e h 1 := by
  change M.val.restrictₛₗ (homOfLE h).op (sliceFrameBasis X.sheaf M V e V (𝟙 V) 1) = _
  change _ = sliceFrameBasis X.sheaf M V e U (homOfLE h) 1
  have E := sliceFrameBasis_restrict X.sheaf M V e (𝟙 V) (homOfLE h) 1
  simpa only [Category.comp_id,map_one] using E

theorem openFrameSection_restrict {U V W : X.Opens} (e : OpenModuleFrame M V)
    (h : U ≤ V) (k : W ≤ U) :
    (frameSectionPresheaf X.sheaf M).map (homOfLE k).op (openFrameSection M e h) =
      openFrameSection M e (k.trans h) := by
  unfold openFrameSection
  rw [← ConcreteCategory.comp_apply,← Functor.map_comp]
  rfl

variable (hM : IsRankOneSchemeModule M)
abbrev FT := frameTorsor X.sheaf M ((locallyInhabited_frame_iff_scheme M).2 hM)
theorem delta_openFrameSection {U V W : X.Opens} (e : OpenModuleFrame M V) (d : OpenModuleFrame M W)
    (h : U ≤ V) (k : U ≤ W) :
    (FT M hM).delta (op U) (openFrameSection M e h) (openFrameSection M d k) =
      Additive.ofMul (openFrameTransition e d h k) := by
  symm
  apply (FT M hM).delta_unique
  apply Subtype.ext
  change (openFrameTransition e d h k : Γ(X,U)) • (openFrameSection M e h).val =
    (openFrameSection M d k).val
  rw [openFrameSection_val,openFrameSection_val]
  exact ((openFrameEquiv e h).map_smul (openFrameTransition e d h k : Γ(X,U)) 1).symm.trans
    (by rw [smul_eq_mul,mul_one]; exact basisTransitionUnit_spec _ _)

variable (T : AdditiveSheafTorsor (Scheme.ProEt.topology X) (gmProEtaleSheaf X))
variable (h : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      Nonempty (T.carrier.obj.obj (op (Scheme.ProEt.mk U.ι))))
variable (e : AdditiveSheafTorsor.EquivariantIso (smallRestrictedTorsor T h) (FT M hM))

def framePoint (U : X.Opensᵒᵖ) (p : FrameSection X.sheaf M U) :
    T.carrier.obj.obj ((opensProEtale X).op.obj U) :=
  fiberEquiv T U (e.iso.inv.hom.app U p)

theorem framePoint_natural {U V : X.Opensᵒᵖ} (f : U ⟶ V) (p : FrameSection X.sheaf M U) :
    T.carrier.obj.map ((opensProEtale X).op.map f) (framePoint M hM T h e U p) =
      framePoint M hM T h e V ((frameSectionPresheaf X.sheaf M).map f p) := by
  unfold framePoint
  exact (fiberEquiv_natural T f (e.iso.inv.hom.app U p)).symm.trans
    (congrArg (fiberEquiv T V) (NatTrans.naturality_apply e.iso.inv.hom f p).symm)

theorem framePoint_delta (U : X.Opensᵒᵖ) (p q : FrameSection X.sheaf M U) :
    T.delta ((opensProEtale X).op.obj U) (framePoint M hM T h e U p) (framePoint M hM T h e U q) =
      (coeff U).symm ((FT M hM).delta U p q) := by
  rw [framePoint,framePoint,← restricted_delta T h]
  congr 1
  apply (FT M hM).delta_unique
  have ep (r : FrameSection X.sheaf M U) :
      e.iso.hom.hom.app U (e.iso.inv.hom.app U r) = r := by
    exact congrArg (fun k : (FT M hM).carrier ⟶ (FT M hM).carrier => k.hom.app U r) e.iso.inv_hom_id
  let b := (smallRestrictedTorsor T h).delta U (e.iso.inv.hom.app U p) (e.iso.inv.hom.app U q)
  calc
    (FT M hM).act U b p = (FT M hM).act U b (e.iso.hom.hom.app U (e.iso.inv.hom.app U p)) :=
      congrArg ((FT M hM).act U b) (ep p).symm
    _ = _ := (e.equivariant U b (e.iso.inv.hom.app U p)).symm
    _ = q := (congrArg (e.iso.hom.hom.app U) ((smallRestrictedTorsor T h).delta_spec U _ _)).trans (ep q)

def choicePoint : proEtaleFrameChoices M ⟶ T.carrier.obj where
  app Q := ↾fun p => T.carrier.obj.map (openFactorPro Q.unop (chartOf p).1 p.down.prop).op
    (framePoint M hM T h e (op (chartOf p).1) (frameSectionOfIso X.sheaf M _ (chartOf p).2))
  naturality Q R f := by
    apply ConcreteCategory.hom_ext
    intro p
    symm
    change T.carrier.obj.map f.unop.op (T.carrier.obj.map (openFactorPro Q.unop (chartOf p).1 p.down.prop).op _) =
      T.carrier.obj.map (openFactorPro R.unop (chartOf p).1 _).op _
    rw [← ConcreteCategory.comp_apply,← Functor.map_comp,← op_comp]
    exact congrArg (fun k : R.unop ⟶ (opensProEtale X).obj (chartOf p).1 =>
      T.carrier.obj.map k.op _) (openArrowUniquePro _ _)

theorem choicePoint_restrict (Q : X.ProEt) (p : ProEtaleFrameChoice M Q) {U : X.Opens}
    (hp : U ≤ (chartOf p).1) (hU : ∀ x : Q.left,Q.hom x ∈ U) :
    (choicePoint M hM T h e).app (op Q) p =
      T.carrier.obj.map (openFactorPro Q U hU).op
        (framePoint M hM T h e (op U) (openFrameSection M (chartOf p).2 hp)) := by
  change T.carrier.obj.map (openFactorPro Q (chartOf p).1 p.down.prop).op _ = _
  rw [openFrameSection,← framePoint_natural]
  change _ = T.carrier.obj.map (openFactorPro Q U hU).op
    (T.carrier.obj.map ((opensProEtale X).map (homOfLE hp)).op _)
  rw [← ConcreteCategory.comp_apply,← Functor.map_comp,← op_comp]
  exact congrArg (fun k : Q ⟶ (opensProEtale X).obj (chartOf p).1 => T.carrier.obj.map k.op _)
    (openArrowUniquePro _ _)

theorem choicePoint_cocycle :
    T.cocycle.refine (choicePoint M hM T h e) = proEtaleFrameCocycle M := by
  apply Cocycle.ext
  funext Q p q
  let U := (chartOf p).1 ⊓ (chartOf q).1
  have hU : ∀ x : Q.unop.left,Q.unop.hom x ∈ U := fun x => ⟨p.down.prop x,q.down.prop x⟩
  change T.delta Q ((choicePoint M hM T h e).app Q p)
    ((choicePoint M hM T h e).app Q q) = ULift.up (Additive.ofMul (proEtaleFrameRatio p q))
  rw [choicePoint_restrict M hM T h e Q.unop p inf_le_left hU,
    choicePoint_restrict M hM T h e Q.unop q inf_le_right hU,← T.delta_map]
  let p₀ := openFrameSection M (chartOf p).2 (show U ≤ (chartOf p).1 from inf_le_left)
  let q₀ := openFrameSection M (chartOf q).2 (show U ≤ (chartOf q).1 from inf_le_right)
  change (gmProEtaleSheaf X).obj.map (openFactorPro Q.unop U hU).op
    (T.delta ((opensProEtale X).op.obj (op U))
      (framePoint M hM T h e (op U) p₀) (framePoint M hM T h e (op U) q₀)) = _
  calc
    _ = (gmProEtaleSheaf X).obj.map (openFactorPro Q.unop U hU).op
        ((coeff (op U)).symm ((FT M hM).delta (op U) p₀ q₀)) :=
      congrArg _ (framePoint_delta M hM T h e (op U) p₀ q₀)
    _ = _ := (congrArg (fun r => (gmProEtaleSheaf X).obj.map (openFactorPro Q.unop U hU).op
        ((coeff (op U)).symm r)) (delta_openFrameSection M hM (chartOf p).2 (chartOf q).2 inf_le_left inf_le_right)).trans
      (coeff_pull_eq Q.unop U hU _)

include h e in
theorem proClass_of_torsor :
    lineBundleProEtaleClass M hM = T.classH := by
  have H := cocycleClass_refine T.carrier.obj (Scheme.ProEt.topology X) (gmProEtaleSheaf X)
    T.locallyInhabited (proEtaleFrameChoices_locallyInhabited M hM)
    T.cocycle (choicePoint M hM T h e)
  rw [choicePoint_cocycle] at H
  exact H


end TruthMines.Core.AlgebraicGeometry.EtaleMotives.PicardDescent
