/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity.ExceptionalCompletion
public import TruthMines.Core.AlgebraicGeometry.Blowup.ExceptionalProjectivization

/-! # Completion, boundary and open cone over the original closed centre

The charts are Cartesian over the affine opens of the original centre.
The boundary square is scheme-theoretically Cartesian; the affine open
cone has its original structural morphism to the centre. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry Polynomial
open TruthMines.Core.Geometry.EtaleMotives NormalDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
namespace TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
universe u
variable {R : Type u} [CommRing R] (K : Ideal R)

/-- Projection of a completed conormal projective spectrum to its
degree-zero coefficient ring R/I, with the actual identification of scalars. -/
def completedProjection : completedConeProj K ⟶ Spec (.of (R ⧸ K)) :=
  (projectiveCompletionIso K).inv ≫ exceptionalProjection (center K) ≫
    Spec.map (CommRingCat.ofHom (closedTimeQuotient K).symm.toRingHom)

@[reassoc] private theorem quotient_time_over :
    Spec.map (CommRingCat.ofHom (closedTimeQuotient K).symm.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk K)) =
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (center K))) ≫
      Spec.map (CommRingCat.ofHom (C : R →+* Polynomial R)) := by
  rw [←Spec.map_comp,←Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  apply (closedTimeQuotient K).injective
  change closedTimeQuotient K ((closedTimeQuotient K).symm _) = closedTimeQuotient K _
  rw [RingEquiv.apply_symm_apply]
  change Ideal.Quotient.mk K r = closedTimeQuotient K (Ideal.Quotient.mk _ (C r))
  rw [closedTimeQuotient_mk,eval_C]

variable {X : Scheme.{u}} (I : X.IdealSheafData)
local notation "J" => I.map (infinitySection X)

@[reassoc] theorem exceptional_to_original :
    divisorInBlowup J ≫ toOriginal I = exceptionalToOldCenter I ≫ I.subschemeι := by
  rw [toOriginal,←Category.assoc,exceptionalToOldCenter_over]
  simp only [Category.assoc,infinitySection_over,Category.comp_id]

@[reassoc] theorem coneInExceptional_overCenter :
    coneInExceptional I ≫ exceptionalToOldCenter I = normalConeToCenter I := by
  apply (cancel_mono I.subschemeι).mp
  rw [Category.assoc,←exceptional_to_original,←Category.assoc,coneInExceptional_over,
    Category.assoc,deformation_original,normalConeToCenter_ambient]

@[reassoc] theorem strictExceptional_overCenter :
    strictExceptionalInclusion I ≫ exceptionalToOldCenter I = divisorOverCenter I := by
  apply (cancel_mono I.subschemeι).mp
  rw [Category.assoc,←exceptional_to_original,←Category.assoc,strictExceptionalInclusion_over,
    Category.assoc,strict_original]
  exact pullback.condition

@[reassoc] theorem completedConeChart_toCenter (U : X.affineOpens) :
    completedConeChart I U ≫ exceptionalToOldCenter I = completedProjection (I.ideal U) ≫ I.subschemeCover.f U := by
  apply (cancel_mono I.subschemeι).mp
  have hc : Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.ideal U))) ≫ U.property.fromSpec =
      I.subschemeCover.f U ≫ I.subschemeι :=
    (I.glueDataObjι_ι U).symm.trans (I.subschemeCover_map_subschemeι U).symm
  simp only [Category.assoc,←hc]
  rw [←exceptional_to_original]
  simp only [completedConeChart,completedProjection,toOriginal,Category.assoc,
    exceptionalOnInfinityChart_over_assoc,infinityReesChart_over_assoc,
    quotient_time_over_assoc]
  have hs := congrArg (fun m ↦ (projectiveCompletionIso (I.ideal U)).inv ≫ m ≫
      Spec.map (CommRingCat.ofHom (C : Γ(X,U.val) →+* Polynomial Γ(X,U.val))) ≫ U.property.fromSpec)
    (exceptional_cartesian (center (I.ideal U))).w
  have hq := infinityBaseChart_over_X U
  simp only [infinityBaseChart,ambientTimeChart,Category.assoc] at hq
  rw [hq]
  simpa only [Category.assoc] using hs

theorem completedConeChart_overCenter (U : X.affineOpens) :
    IsPullback (completedProjection (I.ideal U)) (completedConeChart I U) (I.subschemeCover.f U)
      (exceptionalToOldCenter I) := by
  apply IsOpenImmersion.isPullback _ _ _ _ (completedConeChart_toCenter I U)
  apply TopologicalSpace.Opens.ext
  change (exceptionalToOldCenter I) ⁻¹' (Set.range (I.subschemeCover.f U)) =
    Set.range (completedConeChart I U)
  rw [completionChart_range]
  ext y
  have eq := (Set.ext_iff.mp (range_of_pullback_square (closedCenterCartesian I U).flip))
    (exceptionalToOldCenter I y)
  change exceptionalToOldCenter I y ∈ Set.range (I.subschemeCover.f U) ↔
    exceptionalBaseMap I y ∈ U.val
  exact eq.trans (Set.ext_iff.mp (Scheme.Opens.range_ι U.val) _)

/-- The genuine scheme-theoretic boundary square on every completed
projective chart, not just commutativity or equality of point sets. -/
theorem strictBoundary_cartesian (U : X.affineOpens) :
    IsPullback (hyperplaneInclusion (I.ideal U)) (exceptionalChartInclusion I U)
      (completedConeChart I U) (strictExceptionalInclusion I) := by
  apply IsOpenImmersion.isPullback _ _ _ _ (strictBoundary_in_completion I U)
  apply TopologicalSpace.Opens.ext
  change (strictExceptionalInclusion I) ⁻¹' (Set.range (completedConeChart I U)) =
    Set.range (exceptionalChartInclusion I U)
  rw [range_of_pullback_square (completedConeChart_overCenter I U).flip,
    range_of_pullback_square (projectivizedNormal_chart I U).flip]
  change (strictExceptionalInclusion I ≫ exceptionalToOldCenter I) ⁻¹' _ = _
  rw [strictExceptional_overCenter]
  rfl

end TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
end
