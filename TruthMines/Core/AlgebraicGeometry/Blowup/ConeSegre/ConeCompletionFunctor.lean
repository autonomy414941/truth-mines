/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre.CompletedRefinedCone
public import TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre.AffineSegreTransfer
public import TruthMines.Core.AlgebraicGeometry.Blowup.ClosedBaseComparison

/-! # Functoriality of the projective cone comparison with explicitly named centers
Keeping the center transport explicit avoids reducing unrelated global blowup
or Proj constructions when factoring a test through its graph. -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TruthMines.Core.AlgebraicGeometry.EtaleMotives NormalDeformation
namespace TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X Y Z : Scheme.{u}}
abbrev completedCone {T : Scheme.{u}} (I : T.IdealSheafData) := exceptional (I.map (infinitySection T))
abbrev affineExceptionalObject {T : Scheme.{u}} (I : T.IdealSheafData) := exceptional (I.map (axisZero T))
abbrev timeBlowup {T : Scheme.{u}} (I : T.IdealSheafData) := scheme (I.map (axisZero T))
variable (I : X.IdealSheafData) (f : Y ⟶ X) (J : Y.IdealSheafData) (e : J=I.comap f)

def namedCompletionMap : completedCone J ⟶ completedCone I :=
  (eqToIso (congrArg completedCone e)).hom ≫ segreCompletionMap I f

private def namedAffineSegre : affineExceptionalObject J ⟶ affineExceptionalObject I :=
  (eqToIso (congrArg affineExceptionalObject e)).hom ≫ affineSegreMap I f
private def namedTimeBlowup : timeBlowup J ⟶ timeBlowup I :=
  (eqToIso (congrArg timeBlowup e)).hom ≫ affineTimeBlowupMap I f

@[reassoc] private theorem namedTime_over :
    namedTimeBlowup I f J e ≫ projection (I.map (axisZero X)) =
      projection (J.map (axisZero Y)) ≫ affineTimeMap f := by
  subst J
  simp [namedTimeBlowup,affineTimeBlowupMap_projection]
@[reassoc] private theorem namedAffine_inBlowup :
    namedAffineSegre I f J e ≫ divisorInBlowup (I.map (axisZero X)) =
      divisorInBlowup (J.map (axisZero Y)) ≫ namedTimeBlowup I f J e := by
  subst J
  simp [namedAffineSegre,namedTimeBlowup,affineSegreMap_inBlowup]
@[reassoc] private theorem namedAffine_inCompletion :
    (affineExceptionalIso J).hom ≫ namedCompletionMap I f J e =
      namedAffineSegre I f J e ≫ (affineExceptionalIso I).hom := by
  subst J
  simp [namedCompletionMap,namedAffineSegre,segreCompletionMap]

/-- Closed tests give actual closed immersions even without flatness. -/
theorem namedCompletionMap_closed [IsClosedImmersion f] : IsClosedImmersion (namedCompletionMap I f J e) := by
  subst J
  let : IsClosedImmersion (affineTimeMap f) :=
    MorphismProperty.of_isPullback (AffineSpace.isPullback_map (n:=PUnit.{u+1}) f).flip inferInstance
  let B := I.map (axisZero X)
  let := closed_base_comparison B (affineTimeMap f)
  let : IsClosedImmersion (affineTimeBlowupMap I f) := by unfold affineTimeBlowupMap; infer_instance
  let : IsClosedImmersion (affineSegreMap I f) :=
    MorphismProperty.of_isPullback (affineSegreMap_cartesianInBlowup I f) inferInstance
  unfold namedCompletionMap segreCompletionMap
  infer_instance

private theorem namedTime_effective (K : Z.IdealSheafData) (g : Z ⟶ X) (eK : K=I.comap g) :
    IsEffectiveCartierIdeal ((I.map (axisZero X)).comap (projection (K.map (axisZero Z)) ≫ affineTimeMap g)) := by
  subst K
  rw [Scheme.IdealSheafData.comap_comp,axisCenter_baseChange]
  exact exceptional_ideal_effective _

theorem namedCompletionMap_comp (b : Z ⟶ Y) (K : Z.IdealSheafData) (eK : K=J.comap b)
    (g : Z ⟶ X) (eq : b ≫ f=g) (eg : K=I.comap g) :
    namedCompletionMap J b K eK ≫ namedCompletionMap I f J e = namedCompletionMap I g K eg := by
  have eqT : affineTimeMap b ≫ affineTimeMap f=affineTimeMap g := by
    subst g
    simp [affineTimeMap]
  have ht : namedTimeBlowup J b K eK ≫ namedTimeBlowup I f J e = namedTimeBlowup I g K eg := by
    apply (lift_unique _ _ (namedTime_effective I K g eg)).unique
    · rw [Category.assoc,namedTime_over,←Category.assoc,namedTime_over,Category.assoc,eqT]
    · exact namedTime_over I g K eg
  have ha : namedAffineSegre J b K eK ≫ namedAffineSegre I f J e = namedAffineSegre I g K eg := by
    apply (cancel_mono (divisorInBlowup (I.map (axisZero X)))).mp
    rw [Category.assoc,namedAffine_inBlowup,←Category.assoc,namedAffine_inBlowup,Category.assoc,ht,namedAffine_inBlowup]
  apply (cancel_epi (affineExceptionalIso K).hom).mp
  rw [namedAffine_inCompletion_assoc,namedAffine_inCompletion I f J e,←Category.assoc,ha,namedAffine_inCompletion I g K eg]

end TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
end
