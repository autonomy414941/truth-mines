/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.ExceptionalIdealLine
public import TruthMines.Core.AlgebraicGeometry.Blowup.ExceptionalProjectivization
public import TruthMines.Core.AlgebraicGeometry.Blowup.ExceptionalRegular
public import TruthMines.Core.AlgebraicGeometry.Blowup.ReesTwistDiagram
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.ConormalOpen
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ZeroIdealGluing

/-! # The actual exceptional ideal on every affine base chart and on the divisor -/
public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
open TruthMines.Core.AlgebraicGeometry.SchemeModuleSections
namespace TruthMines.Core.AlgebraicGeometry.Blowup
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section
variable {X Z : Scheme.{u}} (j : Z ⟶ X) [QuasiCompact j]

abbrev idealRestriction : SheafOfModules.unit X.ringCatSheaf ⟶
    (Scheme.Modules.pushforward j).obj (SheafOfModules.unit Z.ringCatSheaf) :=
  SheafOfModules.unitToPushforwardObjUnit j.toRingCatSheafHom

private abbrev idealι := kernel.ι (idealRestriction j.ker.subschemeι)

omit [QuasiCompact j] in
private theorem ambientIdealι_sections (U : X.affineOpens) (x : Γ(ambientIdealModule j.ker,U.val)) :
    (Scheme.Modules.Hom.app (X := X) (idealι j) U.val) x = ((idealModuleOnAffine j.ker U).hom x).val :=
  (congr($(idealModuleOnAffine_ι j.ker U).hom x)).symm

private theorem ambientIdealι_onAffine (U : X.affineOpens) :
    Function.Injective ((Scheme.Modules.Hom.app (X := X) (idealι j) U.val)) ∧
      Set.range ((Scheme.Modules.Hom.app (X := X) (idealι j) U.val)) = {x | (Scheme.Modules.Hom.app (X := X) (idealRestriction j) U.val) x = 0} := by
  let e := (idealModuleOnAffine j.ker U).toLinearEquiv
  constructor
  · intro x y h
    apply e.injective
    apply Subtype.ext
    exact (ambientIdealι_sections j U x).symm.trans (h.trans (ambientIdealι_sections j U y))
  · ext x
    constructor
    · rintro ⟨z,rfl⟩
      change (j.app U.val).hom ((Scheme.Modules.Hom.app (X := X) (idealι j) U.val) z) = 0
      rw [ambientIdealι_sections]
      have kerle : j.ker.ideal U ≤ RingHom.ker (j.app U.val).hom :=
        (Scheme.Hom.ker_apply j U).le
      exact kerle (e z).property
    · intro h
      have hm : x ∈ j.ker.ideal U := by
        rw [Scheme.Hom.ker_apply]
        exact h
      let t : j.ker.ideal U := ⟨x,hm⟩
      exact ⟨e.symm t,(ambientIdealι_sections j U _).trans (congrArg Subtype.val (e.apply_symm_apply t))⟩

/-- The ideal sheaf of a quasi-compact scheme morphism is the actual kernel of
its structure-sheaf map, independently of its chosen closed-image presentation. -/
def ambientIdealIsKernel : ambientIdealModule j.ker ≅ kernel (idealRestriction j) :=
  moduleIsoKernelOfBasis (fun U : X.affineOpens ↦ U.val)
    (by rw [show Set.range (fun U : X.affineOpens ↦ U.val) = X.affineOpens by
          ext U; exact ⟨fun ⟨V,e⟩ ↦ e ▸ V.prop,fun h ↦ ⟨⟨U,h⟩,rfl⟩⟩]
        exact X.isBasis_affineOpens)
    (idealι j) (idealRestriction j) (fun U ↦ (ambientIdealι_onAffine j U).1)
    (fun U ↦ (ambientIdealι_onAffine j U).2)

@[reassoc] theorem ambientIdealIsKernel_ι :
    (ambientIdealIsKernel j).hom ≫ kernel.ι (idealRestriction j) =
      kernel.ι (SheafOfModules.unitToPushforwardObjUnit j.ker.subschemeι.toRingCatSheafHom) := by
  unfold ambientIdealIsKernel
  exact moduleIsoKernelOfBasis_ι _ _ _ _ _ _

end

variable {X : Scheme.{u}} (I : X.IdealSheafData)

theorem exceptional_chart_in_blowup_cartesian (U : X.affineOpens) :
    IsPullback (exceptionalEmbedding (I.ideal U)) (exceptionalChartInclusion I U)
      (reesChartIn I U) (divisorInBlowup I) := by
  apply IsPullback.of_right (t := affineSquare I U)
  · rw [←Category.assoc,(exceptional_cartesian (I.ideal U)).w,Category.assoc]
    change IsPullback (exceptionalProjection _ ≫ I.glueDataObjι U) _ _
      (pullback.fst _ _ ≫ projection I)
    rw [pullback.condition]
    exact (projectivizedNormal_chart I U).paste_horiz (closedCenterCartesian I U)
  · exact (exceptionalChartInclusion_toBlowup I U).symm

theorem exceptional_chart_ideal (U : X.affineOpens) :
    (divisorInBlowup I).ker.comap (reesChartIn I U) = (exceptionalEmbedding (I.ideal U)).ker :=
  ker_comap_open_square _ _ _ _ (exceptional_chart_in_blowup_cartesian I U)

/-- The actual ideal sheaf defining the exceptional closed subscheme on an
arbitrary blowup is the positive twist on every affine open of the base. -/
@[expose] def exceptionalIdealOnAffine (U : X.affineOpens) :
    (Scheme.Modules.pullback (reesChartIn I U)).obj (ambientIdealModule (divisorInBlowup I).ker) ≅
      ProjTwist.moduleSheaf (reesPiece (I.ideal U)) 1 :=
  openPulledIdealIso (divisorInBlowup I).ker (reesChartIn I U) ≪≫
  eqToIso (congrArg ambientIdealModule (exceptional_chart_ideal I U)) ≪≫
  ambientIdealIsKernel (exceptionalEmbedding (I.ideal U)) ≪≫ (exceptionalIdealIso (I.ideal U)).symm

variable {R : Type u} [CommRing R] (J : Ideal R)

/-- The actual conormal line of the exceptional divisor is the positive twisting
sheaf on the projectivized normal cone, not its dual. -/
@[expose] def exceptionalConormalTwist :
    (Scheme.Modules.pullback (exceptionalEmbedding J)).obj (ambientIdealModule (exceptionalEmbedding J).ker) ≅
      ProjTwist.moduleSheaf (normalHomogeneous J) 1 :=
  (Scheme.Modules.pullback (exceptionalEmbedding J)).mapIso
    (ambientIdealIsKernel _ ≪≫ (exceptionalIdealIso J).symm) ≪≫ reesTwistOnExceptional J 1

end TruthMines.Core.AlgebraicGeometry.Blowup
