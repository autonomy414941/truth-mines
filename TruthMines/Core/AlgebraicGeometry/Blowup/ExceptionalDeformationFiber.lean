/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.InfinityFamily
public import TruthMines.Core.AlgebraicGeometry.Blowup.ExceptionalDivisor

/-! # The normal cone is the exceptional fibre on the deformation open

The restriction is scheme-theoretic. It retains the cone vertex and
all multiplicities, over every base scheme and for every quasi-coherent
ideal, with no finiteness assumption on the deformation morphism. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry
open TruthMines.Core.Geometry.EtaleMotives NormalDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace TruthMines.Core.AlgebraicGeometry.Blowup.TimeChart
universe u
variable {X : Scheme.{u}} (I : X.IdealSheafData)

private theorem affineIdeal_injective (R : CommRingCat.{u}) :
    Function.Injective (affineIdeal (R:=R)) := by
  intro A B h
  apply Scheme.IdealSheafData.ext_of_isAffine
  exact Ideal.comap_injective_of_surjective (Scheme.ΓSpecIso R).inv.hom
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).inv).surjective h

theorem relativeCenter_eq_cone_kernel :
    (I.map (axisZero X)).comap (relativeTime I) = (globalConeInclusion I).ker := by
  let V := (gluing I).cover
  let J := (I.map (axisZero X)).comap (relativeTime I)
  let L := (globalConeInclusion I).ker
  apply idealSheaf_eq_of_comap_cover (fun U : X.affineOpens ↦ (V.f U).opensRange)
      (fun x ↦ ⟨V.idx x,V.covers x⟩) J L
  intro U
  let j := V.f U
  have hj : J.comap j = L.comap j := by
    apply affineIdeal_injective (CommRingCat.of (extendedRees (I.ideal U)))
    rw [show affineIdeal (J.comap j) = centerOnSpec J j from
      Ideal.comap_symm (Scheme.ΓSpecIso (CommRingCat.of (extendedRees (I.ideal U)))).commRingCatIsoToRingEquiv]
    rw [show centerOnSpec J j = _ from inverseCenter_on_chart I U]
    rw [show L.comap j = _ from ker_comap_open_square _ _ _ _ (coneChartCartesian I U)]
    rw [show affineIdeal (coneInclusion (I.ideal U)).ker = _ from ZeroSection.affineIdeal_specMap _]
    change Ideal.span _ = RingHom.ker (specialize (I.ideal U))
    rw [specialize,RingHom.ker_equiv_comp,Ideal.mk_ker]
  change J.comap j.opensRange.ι = L.comap j.opensRange.ι
  rw [← j.isoOpensRange_inv_comp,Scheme.IdealSheafData.comap_comp,Scheme.IdealSheafData.comap_comp,hj]

private theorem transport_projection {J K : X.IdealSheafData} (h : J = K) :
    (eqToIso (congrArg scheme h)).hom ≫ projection K = projection J := by
  subst K
  simp

@[reassoc (attr := simp)]
theorem extendedDeformationInInfinity_over :
    extendedDeformationInInfinity I ≫ projection (I.map (infinitySection X)) =
      relativeTime I ≫ infinityChart X := by
  rw [extendedDeformationInInfinity,Category.assoc,affineBlowupInInfinity,Category.assoc,
    baseChangeMap_projection,← Category.assoc (eqToIso _).hom,transport_projection,
    ← Category.assoc,toZeroTimeBlowup_over]
  exact (infinityCenter_chart I).symm

/-- The inverse image of the actual exceptional divisor on the extended family
is exactly the ideal defining the affine normal cone. -/
theorem exceptional_on_deformation :
    (divisorInBlowup (I.map (infinitySection X))).ker.comap (extendedDeformationInInfinity I) =
      (globalConeInclusion I).ker := by
  rw [divisorInBlowup,Scheme.IdealSheafData.ker_fst_of_isClosedImmersion,
    Scheme.IdealSheafData.ker_subschemeι,←Scheme.IdealSheafData.comap_comp,
    extendedDeformationInInfinity_over,Scheme.IdealSheafData.comap_comp,
    infinityCenter_chart,relativeCenter_eq_cone_kernel]

/-- The normal cone, including the vertex, as a subscheme of the exceptional divisor. -/
def coneInExceptional :
    globalNormalCone I ⟶ exceptional (I.map (infinitySection X)) :=
  IsClosedImmersion.lift (divisorInBlowup (I.map (infinitySection X)))
    (globalConeInclusion I ≫ extendedDeformationInInfinity I) (by
      rw [Scheme.Hom.ker_comp,Scheme.IdealSheafData.le_map_iff_comap_le]
      exact (exceptional_on_deformation I).le)

private theorem coneInExceptional_over :
    coneInExceptional I ≫ divisorInBlowup (I.map (infinitySection X)) =
      globalConeInclusion I ≫ extendedDeformationInInfinity I := by
  unfold coneInExceptional
  apply IsClosedImmersion.lift_fac

/-- Its scheme structure is the entire inverse image of the exceptional
divisor, not a reduced or punctured cone. -/
theorem coneInExceptional_cartesian :
    IsPullback (globalConeInclusion I) (coneInExceptional I) (extendedDeformationInInfinity I)
      (divisorInBlowup (I.map (infinitySection X))) :=
  isPullback_of_isClosedImmersion (globalConeInclusion I) (divisorInBlowup (I.map (infinitySection X)))
    (coneInExceptional I) (extendedDeformationInInfinity I) (coneInExceptional_over I).symm
    (exceptional_on_deformation I)

instance : IsOpenImmersion (coneInExceptional I) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (coneInExceptional_cartesian I) inferInstance

/-- As schemes over the deformation family, restriction of the
exceptional divisor recovers the actual affine normal cone. -/
def exceptionalDeformationIso :
    pullback (extendedDeformationInInfinity I) (divisorInBlowup (I.map (infinitySection X))) ≅
      globalNormalCone I :=
  (coneInExceptional_cartesian I).isoPullback.symm

@[reassoc (attr := simp)]
theorem exceptionalDeformationIso_over :
    (exceptionalDeformationIso I).hom ≫ globalConeInclusion I =
      pullback.fst (extendedDeformationInInfinity I) (divisorInBlowup
        (I.map (infinitySection X))) :=
  (coneInExceptional_cartesian I).isoPullback_inv_fst

end TruthMines.Core.AlgebraicGeometry.Blowup.TimeChart
end
