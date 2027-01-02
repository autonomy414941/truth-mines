/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualAxialHolderComplete
public import TruthMines.Results.KerrDeSitterUniqueness.NativePhysicalDensityMorrey
import all TruthMines.Results.KerrDeSitterUniqueness.NativeNearAngularQuarterMoments
import Mathlib.Tactic

/-! # Actual flat corner data for the annular gradient argument

The verified physical density Harnack and Morrey estimates supply
the logarithmic drift moment and the actual positive potential on
a smaller common closed quarter. The signed axial Hölder estimate
uses the already discharged global kinetic cap. The two normal-first
orientations have identical ordinary flat moments by the actual
coordinate permutation. No annular gradient estimate is inferred.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric Function
open scoped ENNReal NNReal ContDiff Topology
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

def cornerFlatFDrift (S:Space)(right north:Bool)(R:ℝ):E₂→ℝ:=
  (physicalDensityQuarterWindow R).indicator
    (fun z=>‖fderiv ℝ (fun y:E₂=>Real.log (cornerPhysicalDensityProfile S right north (y 0,y 1))) z‖)

def cornerFlatFPotential (S:Space)(right north:Bool)(R:ℝ):E₂→ℝ:=
  (physicalDensityQuarterWindow R).indicator
    (fun z=>cornerPhysicalDensityPotential S right north (z 0,z 1))

theorem cornerFlatFDrift_eq (S:Space)(right north:Bool){R:ℝ}{z:E₂}
    (hz:z∈physicalDensityQuarterWindow R):
    cornerFlatFDrift S right north R z=
      ‖fderiv ℝ (fun y:E₂=>Real.log (cornerPhysicalDensityProfile S right north (y 0,y 1))) z‖:=
  indicator_of_mem hz _

theorem cornerFlatFPotential_eq (S:Space)(right north:Bool){R:ℝ}{z:E₂}
    (hz:z∈physicalDensityQuarterWindow R):
    cornerFlatFPotential S right north R z=
      2*S.Λ*Real.exp (2*S.a (cornerPhysicalOrbit S right north (z 0,z 1))):=
  indicator_of_mem hz _

/-- The constants bounding the pointwise values are per field;
only the global flat moments are uniform. -/
structure CornerFlatFSourceBounds (H Q:E₂→ℝ)(NH NQ:ℝ):Prop where
  drift_measurable:Measurable H
  drift_nonneg:∀z,0≤H z
  drift_bounded:∃M≥0,∀z,H z≤M
  drift_moment:flatPotentialMomentFive H≤ENNReal.ofReal NH
  potential_measurable:Measurable Q
  potential_nonneg:∀z,0≤Q z
  potential_bounded:∃M≥0,∀z,Q z≤M
  potential_moment:flatPotentialMomentThreeHalves Q≤ENNReal.ofReal NQ

theorem axisNormalSwapIso_mem_quarter {R:ℝ}{z:E₂}
    (hz:z∈physicalDensityQuarterWindow R):
    axisNormalSwapIso z∈physicalDensityQuarterWindow R:=by
  refine ⟨?_,?_⟩
  · rw [mem_closedBall_zero_iff,axisNormalSwapIso.norm_map]
    exact mem_closedBall_zero_iff.mp hz.1
  · change 0≤z 1 ∧ 0≤z 0
    exact ⟨hz.2.2,hz.2.1⟩

theorem axisNormalSwapIso_mem_closedBall {R:ℝ}{z:E₂}(hz:z∈closedBall 0 R):
    axisNormalSwapIso z∈closedBall 0 R:=by
  rw [mem_closedBall_zero_iff,axisNormalSwapIso.norm_map]
  exact mem_closedBall_zero_iff.mp hz

theorem CornerFlatFSourceBounds.swap {H Q:E₂→ℝ}{NH NQ:ℝ}
    (h:CornerFlatFSourceBounds H Q NH NQ):
    CornerFlatFSourceBounds (H∘axisNormalSwapIso) (Q∘axisNormalSwapIso) NH NQ:=by
  refine ⟨h.drift_measurable.comp axisNormalSwapIso.continuous.measurable,
    fun x=>h.drift_nonneg _,?_,?_,
    h.potential_measurable.comp axisNormalSwapIso.continuous.measurable,
    fun x=>h.potential_nonneg _,?_,?_⟩
  · obtain ⟨M,hM,HM⟩:=h.drift_bounded
    exact ⟨M,hM,fun x=>HM _⟩
  · unfold flatPotentialMomentFive
    have hm:Measurable (fun x=>(ENNReal.ofReal (H x))^(5:ℝ)):=
      h.drift_measurable.ennreal_ofReal.pow_const _
    exact (axisNormalSwapIso.measurePreserving.lintegral_comp hm).trans_le h.drift_moment
  · obtain ⟨M,hM,HM⟩:=h.potential_bounded
    exact ⟨M,hM,fun x=>HM _⟩
  · unfold flatPotentialMomentThreeHalves
    have hm:Measurable (fun x=>(ENNReal.ofReal (Q x))^(3/2:ℝ)):=
      h.potential_measurable.ennreal_ofReal.pow_const _
    exact (axisNormalSwapIso.measurePreserving.lintegral_comp hm).trans_le h.potential_moment

theorem axisNormalSwapIso_fderiv_norm {f:E₂→ℝ}{z:E₂}
    (hf:DifferentiableAt ℝ f (axisNormalSwapIso z)):
    ‖fderiv ℝ (f∘axisNormalSwapIso) z‖=‖fderiv ℝ f (axisNormalSwapIso z)‖:=by
  let A:=fderiv ℝ f (axisNormalSwapIso z)
  let L:=axisNormalSwapIso.toLinearIsometry.toContinuousLinearMap
  have H:HasFDerivAt (f∘axisNormalSwapIso) (A.comp L) z:=hf.hasFDerivAt.comp z L.hasFDerivAt
  rw [H.fderiv]
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    calc
      _≤‖A‖*‖L x‖:=A.le_opNorm _
      _=‖A‖*‖x‖:=by rw [show L x=axisNormalSwapIso x from rfl,axisNormalSwapIso.norm_map]
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    calc
      ‖A x‖=‖(A.comp L) (axisNormalSwapIso.symm x)‖:=by
        rw [ContinuousLinearMap.comp_apply,show L (axisNormalSwapIso.symm x)=x from axisNormalSwapIso.apply_symm_apply x]
      _≤‖A.comp L‖*‖axisNormalSwapIso.symm x‖:=(A.comp L).le_opNorm _
      _=‖A.comp L‖*‖x‖:=by rw [axisNormalSwapIso.symm.norm_map]

theorem cornerFlatFDrift_swap_eq (S:Space)(right north:Bool){R:ℝ}{z:E₂}
    (hz:z∈physicalDensityQuarterWindow R)
    (hp:0<cornerPhysicalDensityProfile S right north ((axisNormalSwapIso z) 0,(axisNormalSwapIso z) 1)):
    cornerFlatFDrift S right north R (axisNormalSwapIso z)=
      ‖fderiv ℝ ((fun y:E₂=>Real.log (cornerPhysicalDensityProfile S right north (y 0,y 1)))∘axisNormalSwapIso) z‖:=by
  rw [cornerFlatFDrift_eq S right north (axisNormalSwapIso_mem_quarter hz)]
  symm
  apply axisNormalSwapIso_fderiv_norm
  have hs:ContDiff ℝ ∞ (fun y:E₂=>cornerPhysicalDensityProfile S right north (y 0,y 1)):=
    (cornerPhysicalDensityProfile_smooth S right north).comp euclideanPlane.contDiff
  exact (hs.contDiffAt.log hp.ne').differentiableAt (by simp)

private theorem quarter_compact (R:ℝ):IsCompact (physicalDensityQuarterWindow R):=
  (isCompact_closedBall _ _).inter_right ((isClosed_le continuous_const
    (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 2)).continuous).inter
    (isClosed_le continuous_const (EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).continuous))

private theorem quarter_mono {R r:ℝ}(hr:r≤R):
    physicalDensityQuarterWindow r⊆physicalDensityQuarterWindow R:=
  fun _ hz=>⟨closedBall_subset_closedBall hr hz.1,hz.2⟩

private theorem bounded_indicator_of_continuousOn {D:Set E₂}(hD:IsCompact D)
    {F:E₂→ℝ}(hc:ContinuousOn F D):
    ∃M≥0,∀z,D.indicator F z≤M:=by
  obtain ⟨M,hM⟩:=hD.exists_bound_of_continuousOn hc
  refine ⟨max M 0,le_max_right _ _,?_⟩
  intro z
  by_cases hz:z∈D
  · rw [indicator_of_mem hz]
    have H:|F z|≤M:=by simpa only [Real.norm_eq_abs] using hM z hz
    exact (le_abs_self _).trans (H.trans (le_max_left _ _))
  · rw [indicator_of_notMem hz];exact le_max_right _ _

/-- All constants are chosen before the fields. The quarter radius
is also small enough for the actual corner and its two sectors. -/
theorem fixedSpin_corner_physical_flat_F_inputs {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2):
    ∃R>0,R≤1/8∧∃NH≥0,∃NQ≥0,∃HQ HV:ℝ≥0,
      ∀(S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
        ∀right north:Bool,
        let q:=fun z:E₂=>cornerPhysicalDensityProfile S right north (z 0,z 1)
        let v:=fun z:E₂=>cornerPhysicalVLog S right north (z 0,z 1)
        let ell:=fun z=>Real.log (q z)-v z
        let H:=cornerFlatFDrift S right north R
        let Q:=cornerFlatFPotential S right north R
        4*R≤S.μ*Real.pi∧0<q 0∧
        (∀z∈physicalDensityQuarterWindow R,0<q z ∧
          q 0/euclideanNewtonHarnackConstant 4≤q z ∧
          q z≤euclideanNewtonHarnackConstant 4*q 0) ∧
        HolderOnWith HQ (3/5:ℝ≥0) (fun z=>Real.log (q z)) (closedBall 0 R)∧
        HolderOnWith HV (3/5:ℝ≥0) v (closedBall 0 R)∧
        HolderOnWith (HQ+HV) (3/5:ℝ≥0) ell (closedBall 0 R)∧
        CornerFlatFSourceBounds H Q NH NQ∧
        CornerFlatFSourceBounds (H∘axisNormalSwapIso) (Q∘axisNormalSwapIso) NH NQ:=by
  obtain ⟨Rg,hRg,NH,hNH,_,Hg⟩:=fixedSpin_corner_physical_logDensity_Morrey (A:=A) hΛ hJ hδ hδπ
  obtain ⟨Rh,hRh,HQ,HV,Hh⟩:=fixedSpin_corner_physical_signed_log_holder (A:=A) hΛ hJ hδ hδπ
  obtain ⟨Rp,hRp,NQ,hNQ,Hp⟩:=fixedSpin_corner_physical_density_harnack (A:=A) hΛ hJ hδ hδπ
  obtain ⟨ε,hε,Hfloor⟩:=fixedSpin_modulus_floor hΛ hJ
  let R:=min (1/8) (min (ε/8) (min (Rg/2) (min Rh Rp)))
  have hR:0<R:=by dsimp[R];positivity
  have hR8:R≤1/8:=min_le_left _ _
  have hRε:R≤ε/8:=(min_le_right _ _).trans (min_le_left _ _)
  have hRr:R≤min (Rg/2) (min Rh Rp):=(min_le_right _ _).trans (min_le_right _ _)
  have hRG:R≤Rg/2:=hRr.trans (min_le_left _ _)
  have hRH:R≤Rh:=hRr.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hRP:R≤Rp:=hRr.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨R,hR,hR8,NH,hNH,NQ,hNQ,HQ,HV,?_⟩
  intro S T hS hT hAl hAr right north q v ell H Q
  have hspin:actualSpin S=J:=(T.komar _ ⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩).trans hT
  have hL:ε≤S.μ*Real.pi:=Hfloor S hS hspin
  have h4R:4*R≤S.μ*Real.pi:=by linarith
  obtain ⟨h0,hcmp,hI,hM,_⟩:=Hg S T hS hT hAl hAr right north
  have hcmpR:∀z∈physicalDensityQuarterWindow R,0<q z∧
      q 0/euclideanNewtonHarnackConstant 4≤q z∧q z≤euclideanNewtonHarnackConstant 4*q 0:=by
    intro z hz
    have hh:=hcmp z (quarter_mono (show R≤Rg by linarith) hz)
    exact ⟨(div_pos h0 (by norm_num [euclideanNewtonHarnackConstant])).trans_le hh.1,hh⟩
  obtain ⟨hl,hv,he⟩:=Hh S T hS hT hAl hAr right north
  refine ⟨h4R,h0,hcmpR,hl.mono (closedBall_subset_closedBall hRH),
    hv.mono (closedBall_subset_closedBall hRH),he.mono (closedBall_subset_closedBall hRH),?_⟩
  let D:=physicalDensityQuarterWindow R
  let g:=fun z=>‖fderiv ℝ (fun y=>Real.log (q y)) z‖
  let P:=fun z:E₂=>cornerPhysicalDensityPotential S right north (z 0,z 1)
  have hD:MeasurableSet D:=physicalDensityQuarterWindow_measurable _
  have hq:ContDiff ℝ ∞ q:=(cornerPhysicalDensityProfile_smooth S right north).comp euclideanPlane.contDiff
  have hg:ContinuousOn g D:=by
    intro z hz
    exact (((hq.contDiffAt.log (hcmpR z hz).1.ne').fderiv_right (m:=0) (by simp)).continuousAt.norm).continuousWithinAt
  have hmH:Measurable H:=(measurable_fderiv ℝ (fun y=>Real.log (q y))).norm.indicator hD
  have hH0:∀x,0≤H x:=fun x=>indicator_nonneg (fun _ _=>norm_nonneg _) x
  have hHm:flatPotentialMomentFive H≤ENNReal.ofReal NH:=by
    change flatPotentialMomentFive (D.indicator g)≤_
    have HI:IntegrableOn (fun z=>g z^5) D:=hI.mono_set (quarter_mono hRG)
    rw [flatPotentialMomentFive_indicator hD (fun _=>norm_nonneg _) HI]
    exact ENNReal.ofReal_le_ofReal ((setIntegral_mono_set hI (Eventually.of_forall fun z=>pow_nonneg (norm_nonneg _) 5)
      (quarter_mono hRG).eventuallySubset).trans hM)
  have hp:ContDiff ℝ ∞ P:=(cornerPhysicalDensityPotential_smooth S right north).comp euclideanPlane.contDiff
  have hp0:∀z,0≤P z:=by intro z;dsimp[P,cornerPhysicalDensityPotential];rw [hS];positivity
  have hmQ:Measurable Q:=hp.continuous.measurable.indicator hD
  have hQ0:∀z,0≤Q z:=fun z=>indicator_nonneg (fun x _=>hp0 x) z
  obtain ⟨_,V,hVm,hV0,hVmo,hVeq,_⟩:=Hp S T hS hT hAl hAr right north
  have hQP:∀z∈D,V z=P z:=by
    intro z hz
    have hB:densityMeridianSection6 z∈ball 0 (4*Rp):=by
      rw [mem_ball_zero_iff,densityMeridianSection6_norm]
      exact (mem_closedBall_zero_iff.mp hz.1).trans_lt (by linarith)
    have HH:=hVeq hB
    change V (doubleRadialFlatProjection 1 1 (densityMeridianSection6 z))=
      cornerPhysicalDensityPotential S right north (radialPoint6 (densityMeridianSection6 z)) at HH
    rwa [densityMeridianSection6_projection z hz.2.1 hz.2.2,densityMeridianSection6_radialPoint,
      abs_of_nonneg hz.2.1,abs_of_nonneg hz.2.2] at HH
  have hQV:∀z,Q z≤V z:=by
    intro z
    change D.indicator P z≤V z
    by_cases hz:z∈D
    · rw [indicator_of_mem hz,hQP z hz]
    · rw [indicator_of_notMem hz];exact hV0 _
  have hQm:flatPotentialMomentThreeHalves Q≤ENNReal.ofReal NQ:=
    (lintegral_mono (fun z=>ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hQV z)) (by norm_num))).trans hVmo
  have HS:CornerFlatFSourceBounds H Q NH NQ:=
    ⟨hmH,hH0,bounded_indicator_of_continuousOn (quarter_compact R) hg,hHm,
      hmQ,hQ0,bounded_indicator_of_continuousOn (quarter_compact R) hp.continuous.continuousOn,hQm⟩
  exact ⟨HS,HS.swap⟩

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
