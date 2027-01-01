/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity.ExceptionalDeformationFiber
public import TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity.StrictIntersection
public import TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity.StrictComplement

/-! # Comparing both global components on the same blowup chart

The two global comparison morphisms restrict to the distinguished time
chart and the actual Rees quotient respectively, in the *same*
open of the same projective blowup over each affine base. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry Polynomial
open TruthMines.Core.AlgebraicGeometry.EtaleMotives NormalDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
universe u
variable {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens)

abbrev infinityBaseChart :=
  ambientTimeChart U ≫ infinityChart X

theorem infinityBaseChart_center :
    centerOnSpec (I.map (infinitySection X)) (infinityBaseChart U) = center (I.ideal U) := by
  rw [infinityBaseChart,←centerOnSpec_comap,infinityCenter_chart,ambientTimeChart_center]

abbrev infinityReesChart :=
  coordinateChartMap (I.map (infinitySection X)) (infinityBaseChart U) (center (I.ideal U))
    (infinityBaseChart_center I U)

theorem infinityReesChart_square :
    IsPullback (infinityReesChart I U) (blowupProjection (center (I.ideal U)))
      (projection (I.map (infinitySection X))) (infinityBaseChart U) :=
  coordinateChart_square _ _ _ _

@[reassoc] theorem infinityReesChart_over :
    infinityReesChart I U ≫ projection (I.map (infinitySection X)) =
      blowupProjection (center (I.ideal U)) ≫ infinityBaseChart U :=
  coordinateChartMap_over ..

theorem zero_in_infinityBaseChart :
    Spec.map (CommRingCat.ofHom (evalRingHom (0:Γ(X,U.val)))) ≫ infinityBaseChart U =
      U.property.fromSpec ≫ infinitySection X := by
  rw [infinityBaseChart,ambientTimeChart,←axisZero_affine]
  simp only [Category.assoc,Iso.hom_inv_id_assoc,infinitySection,axisZero_natural_assoc]

@[reassoc] theorem deformationInInfinity_chart :
    (gluing I).cover.f U ≫ extendedDeformationInInfinity I =
      deformationInclusion (I.ideal U) ≫ infinityReesChart I U := by
  let J := I.map (infinitySection X)
  let f := (gluing I).cover.f U ≫ extendedDeformationInInfinity I
  have h : IsEffectiveCartierIdeal (J.comap (f ≫ projection J)) := by
    rw [Scheme.IdealSheafData.comap_comp]
    exact (exceptional_ideal_effective J).comap_flat f
  apply (lift_unique J _ h).unique rfl
  change (_ ≫ _) ≫ projection J = ((gluing I).cover.f U ≫ extendedDeformationInInfinity I) ≫ projection J
  rw [Category.assoc,infinityReesChart_over,←Category.assoc,deformationInclusion_projection,
    Category.assoc,extendedDeformationInInfinity_over]
  simpa only [infinityBaseChart,ambientTimeChart,Category.assoc] using
    congrArg (· ≫ infinityChart X) (relativeTime_on_affine I U).symm

@[reassoc] theorem strictInInfinity_chart :
    (relativeReesData I).cover.f U ≫ strictInInfinity I =
      affineStrictInclusion (I.ideal U) ≫ infinityReesChart I U := by
  let J := I.map (infinitySection X)
  let c := (relativeReesData I).cover.f U
  let f := c ≫ strictInInfinity I
  have h : IsEffectiveCartierIdeal (J.comap (f ≫ projection J)) := by
    change IsEffectiveCartierIdeal (J.comap ((c ≫ strictInInfinity I) ≫ projection J))
    rw [Category.assoc,strictInInfinity_over,←Category.assoc,Scheme.IdealSheafData.comap_comp,
      strictCenter_pullback,Scheme.IdealSheafData.comap_comp]
    exact (exceptional_ideal_effective I).comap_flat c
  apply (lift_unique J _ h).unique rfl
  change (_ ≫ _) ≫ projection J = (c ≫ strictInInfinity I) ≫ projection J
  rw [Category.assoc,infinityReesChart_over,←Category.assoc,affineStrictInclusion_over,
    Category.assoc,zero_in_infinityBaseChart,Category.assoc,strictInInfinity_over,
    ←Category.assoc,←Category.assoc]
  exact congrArg (· ≫ infinitySection X) (affineSquare_overSpec I U).w

end TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
end
