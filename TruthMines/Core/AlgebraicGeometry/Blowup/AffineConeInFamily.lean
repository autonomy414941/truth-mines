/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.CompletionOverCenter

/-! # The affine dehomogenization agrees with the global normal-cone open

The identification on the open where the compactifying variable is
nonzero uses the actual quotient of the Rees chart by the time
parameter. Its inclusion in the global exceptional divisor commutes
with the pre-existing affine atlas of the normal cone. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry Polynomial
open TruthMines.Core.Geometry.EtaleMotives NormalDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
namespace TruthMines.Core.AlgebraicGeometry.Blowup.TimeChart
universe u
variable {R : Type u} [CommRing R] (I : Ideal R)
local notation "L" => center I
local notation "t" => timeGenerator I
attribute [local instance] completionRing

private theorem vertexChart_specialization (r : standardChart L t) :
    vertexChartEquiv I (exceptionalChartMap L t r) =
      specialize I (timeChartEquiv I (blowupChartEquiv L t r)) := by
  have h : (exceptionalChartQuotient L t).symm (exceptionalChartMap L t r) =
      Ideal.Quotient.mk _ r := by
    apply (exceptionalChartQuotient L t).injective
    rw [RingEquiv.apply_symm_apply]
    rfl
  simp only [vertexChartEquiv, RingEquiv.trans_apply, h]
  rfl

/-- The open dehomogenization of the actual polynomial normal algebra,
as a map into its projective spectrum. -/
def affineConeIntoCompletion : Spec (.of (normalRing I)) ⟶ completedConeProj I :=
  (affineConeOpenIso I).inv ≫ (Proj.basicOpen (completionComponent I) X).ι

instance : IsOpenImmersion (affineConeIntoCompletion I) := by
  unfold affineConeIntoCompletion; infer_instance

theorem affineConeIntoCompletion_range :
    (affineConeIntoCompletion I).opensRange = Proj.basicOpen (completionComponent I) X :=
  (Scheme.Hom.opensRange_comp_of_isIso _ _).trans (Scheme.Opens.opensRange_ι _)

private theorem affineConeIntoCompletion_normal :
    affineConeIntoCompletion I ≫ (projectiveCompletionIso I).inv =
      Spec.map (CommRingCat.ofHom (vertexChartEquiv I).toRingHom) ≫
      Proj.awayι (normalHomogeneous L) (initialFormMap L (parameter L t)) ((initialFormMap L).map_mem (parameter_mem L t)) zero_lt_one := by
  apply (cancel_mono (projectiveCompletionIso I).hom).mp
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  simp only [affineConeIntoCompletion,affineConeOpenIso,Iso.trans_inv,Iso.symm_inv,asIso_hom,
    Category.assoc,morphismRestrict_ι,Scheme.isoOfEq_inv_ι_assoc,Proj.awayι]
  rfl

private theorem exceptional_chart_whisker {S : Type u} [CommRing S] (K : Ideal S) (a : K)
    {T : Scheme.{u}} (f : T ⟶ Spec (.of (normalChart K a))) :
    f ≫ Proj.awayι (normalHomogeneous K) (initialFormMap K (parameter K a))
        ((initialFormMap K).map_mem (parameter_mem K a)) zero_lt_one ≫ exceptionalEmbedding K =
      f ≫ Spec.map (CommRingCat.ofHom (exceptionalChartMap K a)) ≫
        Proj.awayι (reesPiece K) (parameter K a) (parameter_mem K a) zero_lt_one :=
  congrArg (f ≫ ·) (exceptionalEmbedding_chart K a).w.symm

private theorem chart_via_dehomogenization {S : Type u} [CommRing S] (K : Ideal S) (a : K) :
    chartInclusion K a = Spec.map (CommRingCat.ofHom (blowupChartEquiv K a).toRingHom) ≫
      Proj.awayι (reesPiece K) (parameter K a) (parameter_mem K a) zero_lt_one := by
  simp only [chartInclusion,chartIso,Iso.trans_inv,Iso.symm_inv,Proj.awayι,Category.assoc]
  rfl

private theorem vertex_specialization_maps :
    Spec.map (CommRingCat.ofHom (vertexChartEquiv I).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (exceptionalChartMap L t)) =
    coneInclusion I ≫
      (Scheme.Spec.mapIso (timeChartEquiv I).toCommRingCatIso.op).hom ≫
      Spec.map (CommRingCat.ofHom (blowupChartEquiv L t).toRingHom) := by
  unfold coneInclusion
  change _ = Spec.map (@CommRingCat.ofHom (extendedRees I) (normalRing I) inferInstance (Ideal.Quotient.commRing _) (specialize I)) ≫
    Spec.map (@CommRingCat.ofHom (affineAlgebra L t) (extendedRees I) inferInstance inferInstance (timeChartEquiv I).toRingHom) ≫ _
  rw [←Spec.map_comp,←Spec.map_comp,←Spec.map_comp]
  apply congrArg Spec.map
  exact CommRingCat.hom_ext (RingHom.ext (vertexChart_specialization I))

private theorem vertex_to_blowup :
    Spec.map (CommRingCat.ofHom (vertexChartEquiv I).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (exceptionalChartMap L t)) ≫
      Proj.awayι (reesPiece L) (parameter L t) (parameter_mem L t) zero_lt_one =
      coneInclusion I ≫ deformationInclusion I := by
  rw [deformationInclusion,chart_via_dehomogenization L t,← Category.assoc,vertex_specialization_maps,Category.assoc,Category.assoc]

theorem affineConeIntoCompletion_blowup :
    affineConeIntoCompletion I ≫ (projectiveCompletionIso I).inv ≫ exceptionalEmbedding L =
      coneInclusion I ≫ deformationInclusion I := by
  rw [← Category.assoc,affineConeIntoCompletion_normal,Category.assoc,exceptional_chart_whisker L t]
  exact vertex_to_blowup I

variable {X : Scheme.{u}} (𝓘 : X.IdealSheafData)
local instance : Quiver.IsThin (gluing 𝓘).cover.I₀ := inferInstanceAs (Quiver.IsThin X.affineOpens)

@[reassoc] theorem affineConeIntoCompletion_global (U : X.affineOpens) :
    affineConeIntoCompletion (𝓘.ideal U) ≫ completedConeChart 𝓘 U =
      (coneGluing 𝓘).cover.f U ≫ coneInExceptional 𝓘 := by
  apply (cancel_mono (divisorInBlowup (𝓘.map (infinitySection X)))).mp
  simp only [completedConeChart,Category.assoc,exceptionalOnInfinityChart_over,coneInExceptional_over]
  rw [←(coneChartCartesian 𝓘 U).w_assoc,deformationInInfinity_chart]
  simpa only [Category.assoc] using congrArg (· ≫ infinityReesChart 𝓘 U) (affineConeIntoCompletion_blowup (𝓘.ideal U))

/-- The affine normal chart is the inverse image of the actual completed
chart. Its map is the inclusion of the distinguished standard open D₊(S). -/
theorem affineConeIntoCompletion_cartesian (U : X.affineOpens) :
    IsPullback (affineConeIntoCompletion (𝓘.ideal U)) ((coneGluing 𝓘).cover.f U)
      (completedConeChart 𝓘 U) (coneInExceptional 𝓘) := by
  apply IsOpenImmersion.isPullback _ _ _ _ (affineConeIntoCompletion_global 𝓘 U).symm
  apply TopologicalSpace.Opens.ext
  change (coneInExceptional 𝓘) ⁻¹' (Set.range (completedConeChart 𝓘 U)) =
    Set.range ((coneGluing 𝓘).cover.f U)
  ext x
  have h₁ := Set.ext_iff.mp (range_of_pullback_square (completedConeChart_overCenter 𝓘 U).flip)
    (coneInExceptional 𝓘 x)
  have h₂ := Set.ext_iff.mp (range_of_pullback_square (closedCenterCartesian 𝓘 U).flip)
    (exceptionalToOldCenter 𝓘 (coneInExceptional 𝓘 x))
  have h₃ := Set.ext_iff.mp (range_of_pullback_square (coneChartCartesian 𝓘 U).flip) x
  have h₄ := Set.ext_iff.mp (range_of_pullback_square (chartIsPullback 𝓘 U).flip)
    (globalConeInclusion 𝓘 x)
  have hc := congrArg (fun m ↦ m x) (coneInExceptional_overCenter 𝓘)
  have hx := square_apply (normalConeToCenter_ambient 𝓘) x
  have e : 𝓘.subschemeι (exceptionalToOldCenter 𝓘 (coneInExceptional 𝓘 x)) =
      globalToOriginal 𝓘 (globalConeInclusion 𝓘 x) :=
    (congrArg 𝓘.subschemeι hc).trans hx
  exact (h₁.trans h₂).trans (((congrArg (· ∈ Set.range U.val.ι) e).to_iff).trans (h₃.trans h₄).symm)

end TruthMines.Core.AlgebraicGeometry.Blowup.TimeChart
end
