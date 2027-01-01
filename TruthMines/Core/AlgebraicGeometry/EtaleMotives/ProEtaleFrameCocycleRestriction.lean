module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProEtaleFrameTorsorComparison

/-! # Restricting pro-étale frame coboundaries
A pro-étale coboundary between actual Zariski frame charts restricts
through the ordinary open subschemes to a Zariski coboundary. -/

@[expose] public section
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry Opposite TopologicalSpace
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.CechExt
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.PicardDescent

variable {X : Scheme.{u}} (M : X.Modules) (hM : IsRankOneSchemeModule M)

abbrev ZChartsType (U : X.Opens) := {c : ModuleFrameChart M // U ≤ c.1}

def ZCharts : X.Opensᵒᵖ ⥤ Type u where
  obj U := ZChartsType M U.unop
  map f := ↾fun p => ⟨p.1, f.unop.le.trans p.2⟩
  map_id U := rfl
  map_comp f g := rfl

include hM in
theorem zCharts_locallyInhabited : LocallyInhabited (ZCharts M) (Opens.grothendieckTopology X) := by
  intro U
  apply (Opens.mem_grothendieckTopology X).2
  intro x hx
  obtain ⟨V,hV,⟨e⟩⟩ := hM x
  exact ⟨V ⊓ U,homOfLE inf_le_right,⟨⟨⟨V,e⟩,inf_le_left⟩⟩,hV,hx⟩

def zChartToFrame : ZCharts M ⟶ frameSectionPresheaf X.sheaf M where
  app U := ↾fun p => openFrameSection M p.val.2 p.prop
  naturality U V f := by
    apply ConcreteCategory.hom_ext
    intro p
    exact (openFrameSection_restrict M p.val.2 p.prop f.unop.le).symm

def zChartToPro (U : X.Opensᵒᵖ) (p : (ZCharts M).obj U) :
    (proEtaleFrameChoices M).obj ((opensProEtale X).op.obj U) :=
  ULift.up ⟨p.val,fun x => p.prop x.prop⟩

theorem zChartToPro_natural {U V : X.Opensᵒᵖ} (f : U ⟶ V) (p : (ZCharts M).obj U) :
    zChartToPro M V ((ZCharts M).map f p) =
      (proEtaleFrameChoices M).map ((opensProEtale X).op.map f) (zChartToPro M U p) := by
  apply ULift.ext
  apply Subtype.ext
  rfl

theorem zChart_cocycle (U : X.Opensᵒᵖ) (p q : (ZCharts M).obj U) :
    coeff U ((proEtaleFrameCocycle M).val ((opensProEtale X).op.obj U)
      (zChartToPro M U p) (zChartToPro M U q)) =
      ((FT M hM).cocycle.refine (zChartToFrame M)).val U p q := by
  apply (coeff U).symm.injective
  rw [AddEquiv.symm_apply_apply]
  change ULift.up (Additive.ofMul (proEtaleFrameRatio (zChartToPro M U p) (zChartToPro M U q))) =
      (coeff U).symm ((FT M hM).delta U (openFrameSection M p.val.2 p.prop)
        (openFrameSection M q.val.2 q.prop))
  rw [delta_openFrameSection]
  have hr := proEtaleFrameRatio_smaller (zChartToPro M U p) (zChartToPro M U q) U.unop p.prop q.prop
    (by simp : (⊤ : U.unop.toScheme.Opens) ≤ U.unop.ι ⁻¹ᵁ U.unop)
  change pullFrameUnit U.unop.ι U.unop _ (openFrameTransition p.val.2 q.val.2 p.prop q.prop) =
    proEtaleFrameRatio (zChartToPro M U p) (zChartToPro M U q) at hr
  rw [← hr]
  apply ULift.ext
  exact congrArg Additive.ofMul (openUnitPull_eq U.unop (openFrameTransition p.val.2 q.val.2 p.prop q.prop)).symm

def cochainRestrict (b : proEtaleFrameChoices M ⟶ (gmProEtaleSheaf X).obj ⋙ forget Ab.{u+1}) :
    ZCharts M ⟶ (unitSheaf X.sheaf).obj ⋙ forget Ab.{u} where
  app U := ↾fun p => coeff U (b.app ((opensProEtale X).op.obj U) (zChartToPro M U p))
  naturality U V f := by
    apply ConcreteCategory.hom_ext
    intro p
    change coeff V (b.app ((opensProEtale X).op.obj V) (zChartToPro M V ((ZCharts M).map f p))) =
      (unitSheaf X.sheaf).obj.map f (coeff U (b.app ((opensProEtale X).op.obj U) (zChartToPro M U p)))
    rw [zChartToPro_natural]
    exact (congrArg (coeff V) (NatTrans.naturality_apply b ((opensProEtale X).op.map f) (zChartToPro M U p))).trans
      (coeff_natural f _)

theorem proClass_reflects_zero (hz : lineBundleProEtaleClass M hM = 0) :
    lineBundleClass X.sheaf M ((locallyInhabited_frame_iff_scheme M).2 hM) = 0 := by
  obtain ⟨b,hb⟩ := (cocycleClass_zero_iff_coboundary _ _ _
    (proEtaleFrameChoices_locallyInhabited M hM) (proEtaleFrameCocycle M)).1 hz
  have H : cocycleCoboundary (cochainRestrict M b) = (FT M hM).cocycle.refine (zChartToFrame M) := by
    apply Cocycle.ext
    funext U p q
    have E := congrArg (fun t => t.val ((opensProEtale X).op.obj U)
      (zChartToPro M U p) (zChartToPro M U q)) hb
    have E' := congrArg (coeff U) E
    change coeff U (b.app _ (zChartToPro M U q) - b.app _ (zChartToPro M U p)) =
      coeff U ((proEtaleFrameCocycle M).val _ (zChartToPro M U p) (zChartToPro M U q)) at E'
    rw [map_sub,zChart_cocycle M hM] at E'
    exact E'
  change cocycleClass _ _ _ (FT M hM).locallyInhabited (FT M hM).cocycle = 0
  rw [← cocycleClass_refine _ _ _ (FT M hM).locallyInhabited (zCharts_locallyInhabited M hM) _ (zChartToFrame M),← H]
  exact cocycleClass_coboundary _ _ _ _ _


end TruthMines.Core.AlgebraicGeometry.EtaleMotives.PicardDescent
