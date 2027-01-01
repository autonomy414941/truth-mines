/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre.FiniteConeNaturality
public import TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity.ConeComplementAtInfinity

/-! # The finite part of the normal cone commutes with pullback of centers
The square is Cartesian in the **open-embedding direction**. It does
not assert that a nonflat change of ambient schemes preserves the cone.
On the projective boundary, use functoriality of the strict transform of
the zero-time section to identify the complement. -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TruthMines.Core.AlgebraicGeometry.EtaleMotives NormalDeformation
namespace TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X Y : Scheme.{u}} (I : X.IdealSheafData)
local notation "A" => I.map (axisZero X)

theorem strictAxis_comap : (A).comap (axisZero X) = I := by
  rw [←infinityCenter_chart I,←Scheme.IdealSheafData.comap_comp]
  exact strictCenter_pullback I

theorem strictAxis_effective :
    IsEffectiveCartierIdeal ((A).comap (projection I ≫ axisZero X)) := by
  rw [Scheme.IdealSheafData.comap_comp,strictAxis_comap]
  exact exceptional_ideal_effective I

/-- The genuine strict transform of the base in the affine-time blowup. -/
def strictInAffineTime : scheme I ⟶ scheme A :=
  (lift_unique A _ (strictAxis_effective I)).choose

@[reassoc] theorem strictInAffineTime_over :
    strictInAffineTime I ≫ projection A = projection I ≫ axisZero X :=
  (lift_unique A _ (strictAxis_effective I)).choose_spec.1

@[reassoc] theorem strictInAffineTime_inInfinity :
    strictInAffineTime I ≫ affineBlowupInInfinity I = strictInInfinity I := by
  let p := projection I ≫ infinitySection X
  have hp : IsEffectiveCartierIdeal ((I.map (infinitySection X)).comap p) := by
    dsimp [p]; rw [Scheme.IdealSheafData.comap_comp,strictCenter_pullback]
    exact exceptional_ideal_effective I
  apply (lift_unique _ p hp).unique
  · rw [Category.assoc,affineTimeBlowup_over,←Category.assoc,strictInAffineTime_over,Category.assoc]
    rfl
  · exact strictInInfinity_over I

@[reassoc] theorem strictExceptional_inAffineTime :
    strictExceptionalInclusion I ≫ exceptionalToAffineTimeBlowup I =
      divisorInBlowup I ≫ strictInAffineTime I := by
  apply (cancel_mono (affineBlowupInInfinity I)).mp
  simp only [Category.assoc,exceptionalToAffineTimeBlowup_over,strictInAffineTime_inInfinity,
    strictExceptionalInclusion_over]

variable (f : Y ⟶ X)
local notation "J" => I.comap f

@[reassoc] theorem strictInAffineTime_natural :
    strictInAffineTime J ≫ affineTimeBlowupMap I f =
      baseChangeMap I f ≫ strictInAffineTime I := by
  let p := projection J ≫ f ≫ axisZero X
  have hp : IsEffectiveCartierIdeal ((A).comap p) := by
    dsimp only [p]
    rw [Scheme.IdealSheafData.comap_comp,Scheme.IdealSheafData.comap_comp,strictAxis_comap]
    exact exceptional_ideal_effective J
  apply (lift_unique _ p hp).unique
  · rw [Category.assoc,affineTimeBlowupMap_projection,←Category.assoc,strictInAffineTime_over,Category.assoc,
      axisZero_natural]
  · rw [Category.assoc,strictInAffineTime_over,←Category.assoc,baseChangeMap_projection,Category.assoc]

@[reassoc] theorem completionMap_onBoundary :
    strictExceptionalInclusion J ≫ segreCompletionMap I f =
      exceptionalChange I f ≫ strictExceptionalInclusion I := by
  let : Mono (exceptionalToAffineTimeBlowup I) := mono_of_mono_fac (exceptionalToAffineTimeBlowup_over I)
  apply (cancel_mono (exceptionalToAffineTimeBlowup I)).mp
  rw [Category.assoc,Category.assoc,strictExceptional_inAffineTime]
  unfold segreCompletionMap
  simp only [Category.assoc,affineExceptionalIso,asIso_hom,affineExceptional_inAffineTime,
    affineSegreMap_inBlowup]
  rw [←Category.assoc _ (divisorInBlowup _),
      show (asIso (affineExceptionalChange J)).inv ≫ divisorInBlowup _ = exceptionalToAffineTimeBlowup J
        from inverseAffineExceptional_inBlowup J,
      ←Category.assoc,strictExceptional_inAffineTime,Category.assoc,strictInAffineTime_natural,
      ←exceptionalChange_inBlowup_assoc]

/-- Pulling the finite affine chart back along the actual projective cone
morphism recovers the entire new normal cone, over an arbitrary test. -/
theorem completionMap_onCone_cartesian :
    IsPullback (ChangeAmbient.coneMap f I) (coneInExceptional J)
      (coneInExceptional I) (segreCompletionMap I f) := by
  apply IsOpenImmersion.isPullback _ _ _ _ (completionMap_onCone I f)
  apply TopologicalSpace.Opens.ext
  ext x
  change segreCompletionMap I f x ∈ Set.range (coneInExceptional I) ↔ x ∈ Set.range (coneInExceptional J)
  constructor
  · intro hx; by_contra hy
    rw [coneInExceptional_range] at hy
    obtain ⟨y,ey⟩ := Classical.not_not.mp hy
    have e := square_apply (completionMap_onBoundary I f) y
    rw [coneInExceptional_range] at hx
    exact hx ⟨exceptionalChange I f y,e.symm.trans (congrArg (segreCompletionMap I f) ey)⟩
  · rintro ⟨y,rfl⟩
    exact ⟨ChangeAmbient.coneMap f I y,(square_apply (completionMap_onCone I f) y).symm⟩

end TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
end
