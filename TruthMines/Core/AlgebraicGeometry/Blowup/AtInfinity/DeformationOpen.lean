/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity.DeformationAxis
public import TruthMines.Core.AlgebraicGeometry.Blowup.CoordinateChart
public import TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity.DeformationCover

/-! # Deformation to the normal cone as an actual open of the blowup

The universal morphism from the extended Rees deformation to the blowup
of the zero-time centre is an open immersion. On every affine ambient
chart its image is the standard time-open, not just the complement of
the exceptional divisor. There are no finiteness or smoothness hypotheses. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry
open TruthMines.Core.AlgebraicGeometry.EtaleMotives NormalDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
universe u
variable {X : Scheme.{u}} (I : X.IdealSheafData)
local notation "Zt" => I.map (axisZero X)

@[reassoc]
theorem toZeroTimeBlowup_chart (U : X.affineOpens) :
    (gluing I).cover.f U ≫ toZeroTimeBlowup I = deformationInclusion (I.ideal U) ≫
      coordinateChartMap Zt (ambientTimeChart U) _ (ambientTimeChart_center I U) := by
  have h : IsEffectiveCartierIdeal ((I.map (axisZero X)).comap ((gluing I).cover.f U ≫ relativeTime I)) := by
    rw [Scheme.IdealSheafData.comap_comp]
    exact (inverseCenter_effective I).comap_flat _
  apply (lift_unique _ _ h).unique
  · rw [Category.assoc,toZeroTimeBlowup_over]
  · rw [Category.assoc,coordinateChartMap_over,←Category.assoc,deformationInclusion_projection]
    exact (relativeTime_on_affine I U).symm

/-- Over any scheme, the old deformation family is canonically open in
the blowup at the zero-time centre. The open immersions on the source
overlap correctly because each ambient chart is a full inverse image. -/
instance toZeroTimeBlowup_open : IsOpenImmersion (toZeroTimeBlowup I) := by
  have ho (U : X.affineOpens) : IsOpenImmersion ((gluing I).cover.f U ≫ toZeroTimeBlowup I) := by
    rw [toZeroTimeBlowup_chart]
    infer_instance
  apply IsOpenImmersion.of_openCover_source _ (gluing I).cover _ ho
  intro x y hxy
  have hbase := congrArg (fun z : scheme Zt ↦ (projection Zt ≫ 𝔸(PUnit.{u+1}; X) ↘ X) z) hxy
  change (toZeroTimeBlowup I ≫ projection Zt ≫ 𝔸(PUnit.{u+1}; X) ↘ X) x =
    (toZeroTimeBlowup I ≫ projection Zt ≫ 𝔸(PUnit.{u+1}; X) ↘ X) y at hbase
  rw [←Category.assoc,toZeroTimeBlowup_over,relativeTime_over] at hbase
  obtain ⟨U,x',hx⟩ := (gluing I).cover.exists_eq x
  have H : x ∈ Set.range ((gluing I).cover.f U) := ⟨x',hx⟩
  have H' : y ∈ Set.range ((gluing I).cover.f U) := by
    have hr := range_of_pullback_square (chartIsPullback I U).flip
    have HH : globalToOriginal I x ∈ Set.range U.val.ι := (Set.ext_iff.mp hr x).mp H
    apply (Set.ext_iff.mp hr y).mpr
    change globalToOriginal I y ∈ Set.range U.val.ι
    rwa [←hbase]
  obtain ⟨y',hy⟩ := H'
  rw [←hx,←hy] at hxy ⊢
  let : IsOpenImmersion ((gluing I).cover.f U ≫ toZeroTimeBlowup I) := ho U
  exact congrArg ((gluing I).cover.f U)
    (((gluing I).cover.f U ≫ toZeroTimeBlowup I).isOpenEmbedding.injective hxy)

end TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
end
