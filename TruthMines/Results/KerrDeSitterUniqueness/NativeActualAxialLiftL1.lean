/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCenteredRadialWeightedHaar
public import TruthMines.Results.KerrDeSitterUniqueness.NativeAxisHorizonAxialProduct3
import Mathlib.Tactic

/-! # Actual axial logarithm Haar L1 bounds in the physical charts

The Stage-0 reflected weighted axial logarithm moment transfers to
the true three-dimensional open-axis lift and the four-dimensional
double circular corner lift. In particular the additional corner
radius is bounded by the actual centered Euclidean ball radius.
There is no new bound for the axial derivative or density product.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory
open scoped ENNReal Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

private theorem actualAxialLog_measurable (S:Space)(north:Bool)(c:ℝ):
    Measurable (nativeUnitWindowAxialLog S north c):=
  ((regularLogV_smooth S).continuous.comp (nativeOpenAxisChart_smooth S north c).continuous).measurable.add
    (Real.measurable_log.comp (sineRatio_smooth.continuous.comp
      (EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).continuous).measurable)

private theorem actual_axis_v_match (S:Space)(north:Bool)(c:ℝ)(p:OrbitPlane)(hp:|p.1|≤1/4):
    axisPhysicalVLog S north c p=nativeUnitWindowAxialLog S north c (microscopicEuclidean (p.2,p.1)):=by
  have H:axisPhysicalOrbit S north c p=nativeOpenAxisChart S north c (microscopicEuclidean (p.2,p.1)):=by
    rw [axisPhysicalOrbit_coords,nativeOpenAxisChart_coords]
    rfl
  have hs:0<sineRatio p.1:=by rw [←cornerPositiveSineRatio_eq hp];exact cornerPositiveSineRatio_pos _
  unfold axisPhysicalVLog nativeUnitWindowAxialLog regularLogV
  rw [cornerPositiveSineRatio_eq hp,Real.log_mul hs.ne' (vProfile_pos S _).ne',H]
  change Real.log (sineRatio p.1)+Real.log (S.v₀ (nativeOpenAxisChart S north c (microscopicEuclidean (p.2,p.1))))=_
  rw [add_comm]
  rfl

private theorem actual_corner_v_match (S:Space)(right north:Bool)(p:OrbitPlane)(hp:|p.2|≤1/4):
    cornerPhysicalVLog S right north p=
      nativeUnitWindowAxialLog S north (if right then S.μ*Real.pi else 0) (microscopicEuclidean p):=by
  have H:S.v₀ (cornerPhysicalOrbit S right north p)=
      S.v₀ (nativeOpenAxisChart S north (if right then S.μ*Real.pi else 0) (microscopicEuclidean p)):=by
    rw [cornerPhysicalOrbit_coords,nativeOpenAxisChart_coords]
    change S.v₀ (if right then Real.pi-p.1/S.μ else p.1/S.μ,
      if north then p.2 else Real.pi-p.2)=S.v₀ (((if right then S.μ*Real.pi else 0)+p.1)/S.μ,
      if north then p.2 else Real.pi-p.2)
    cases right
    · simp
    · simp only [ite_true]
      have H:(S.μ*Real.pi+p.1)/S.μ=2*Real.pi-(Real.pi-p.1/S.μ):=by
        field_simp [S.μ_pos.ne']
        ring
      rw [H,(S.v₀_reflected _ _).2.1]
  have hs:0<sineRatio p.2:=by rw [←cornerPositiveSineRatio_eq hp];exact cornerPositiveSineRatio_pos _
  unfold cornerPhysicalVLog nativeUnitWindowAxialLog regularLogV
  rw [cornerPositiveSineRatio_eq hp,Real.log_mul hs.ne' (vProfile_pos S _).ne',H]
  change Real.log (sineRatio p.2)+Real.log (S.v₀ (nativeOpenAxisChart S north
    (if right then S.μ*Real.pi else 0) (microscopicEuclidean p)))=_
  rw [add_comm]
  rfl

private theorem actualAxialWeighted_restrict (S:Space)(north:Bool)(c:ℝ)
    {r R M:ℝ}(hrR:r≤R)
    (hI:IntegrableOn (fun z=>z 1*|nativeUnitWindowAxialLog S north c z|) (flatUpperHalfDisk R))
    (hM:(∫z in flatUpperHalfDisk R,z 1*|nativeUnitWindowAxialLog S north c z|)≤M):
    IntegrableOn (fun z=>z 1*|nativeUnitWindowAxialLog S north c z|) (flatUpperHalfDisk r)∧
      (∫z in flatUpperHalfDisk r,z 1*|nativeUnitWindowAxialLog S north c z|)≤M:=by
  have hsub:flatUpperHalfDisk r⊆flatUpperHalfDisk R:=fun _ hz=>⟨ball_subset_ball hrR hz.1,hz.2⟩
  refine ⟨hI.mono_set hsub,(setIntegral_mono_set hI ?_ hsub.eventuallySubset).trans hM⟩
  filter_upwards [ae_restrict_mem (flatUpperHalfDisk_measurable R)] with z hz
  exact mul_nonneg hz.2.le (abs_nonneg _)

private theorem ofReal_weighted_axial_integral (S:Space)(north:Bool)(c r:ℝ)
    (hI:IntegrableOn (fun z=>z 1*|nativeUnitWindowAxialLog S north c z|) (flatUpperHalfDisk r)):
    (∫⁻ z in flatUpperHalfDisk r,ENNReal.ofReal (z 1)*ENNReal.ofReal |nativeUnitWindowAxialLog S north c z|)=
      ENNReal.ofReal (∫z in flatUpperHalfDisk r,z 1*|nativeUnitWindowAxialLog S north c z|):=by
  have h0:∀ᵐ z ∂volume.restrict (flatUpperHalfDisk r),0≤z 1*|nativeUnitWindowAxialLog S north c z|:=by
    filter_upwards [ae_restrict_mem (flatUpperHalfDisk_measurable r)] with z hz
    exact mul_nonneg hz.2.le (abs_nonneg _)
  rw [ofReal_integral_eq_lintegral_ofReal hI h0]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (flatUpperHalfDisk_measurable r)] with z hz
  rw [ENNReal.ofReal_mul hz.2.le]

private theorem actual_axis_lift_abs_bound (S:Space)(north:Bool)(c:ℝ){r M:ℝ}
    (_hr:0<r)(hrcap:r≤1/4)(hM0:0≤M)
    (hi:IntegrableOn (fun z=>z 1*|nativeUnitWindowAxialLog S north c z|) (flatUpperHalfDisk r))
    (hm:(∫z in flatUpperHalfDisk r,z 1*|nativeUnitWindowAxialLog S north c z|)≤M):
    IntegrableOn (fun z=>|lift3 (axisPhysicalVLog S north c) z|) (ball (0:E₃) r)∧
      (∫z in ball (0:E₃) r,|lift3 (axisPhysicalVLog S north c) z|)≤2*Real.pi*M:=by
  let V:=lift3 (axisPhysicalVLog S north c)
  let g:E₂→ℝ≥0∞:=fun z=>ENNReal.ofReal |nativeUnitWindowAxialLog S north c z|
  have hg:Measurable g:=(continuous_abs.measurable.comp (actualAxialLog_measurable S north c)).ennreal_ofReal
  have hVI:IntegrableOn (fun z=>|V z|) (ball (0:E₃) r):=
    ((lift3_smooth (axisPhysicalVLog_smooth S north c) (axisPhysicalVLog_even S north c)).continuous.abs.continuousOn.integrableOn_compact
      (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall
  have hE:(fun z:E₃=>ENNReal.ofReal |V z|)=ᵐ[volume.restrict (ball 0 r)] (fun z=>g (axisHaarFlatPoint z)):=by
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    have hp:|(radialPoint z).1|≤1/4:=by
      have H:|(axisHaarFlatPoint z) 1|≤‖axisHaarFlatPoint z‖:=by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (axisHaarFlatPoint z) (1:Fin 2)
      rw [axisHaarFlatPoint_norm] at H
      exact H.trans ((mem_ball_zero_iff.mp hz).le.trans hrcap)
    unfold V lift3 g axisHaarFlatPoint
    rw [actual_axis_v_match S north c (radialPoint z) hp]
  have H:=axisHaarFlatPoint_weighted_lintegral hg r
  rw [←lintegral_congr_ae hE,←ofReal_integral_eq_lintegral_ofReal hVI (Eventually.of_forall fun _=>abs_nonneg _),
    show (∫⁻ z in flatUpperHalfDisk r,ENNReal.ofReal (z 1)*g z)=
      ENNReal.ofReal (∫z in flatUpperHalfDisk r,z 1*|nativeUnitWindowAxialLog S north c z|)
        from ofReal_weighted_axial_integral S north c r hi] at H
  refine ⟨hVI,(ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) hM0)).mp ?_⟩
  rw [ENNReal.ofReal_mul (by positivity)]
  exact H.trans (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hm))

private theorem actual_corner_lift_abs_bound (S:Space)(right north:Bool){r M:ℝ}
    (hr:0<r)(hrcap:r≤1/4)(hM0:0≤M)
    (hi:IntegrableOn (fun z=>z 1*|nativeUnitWindowAxialLog S north (if right then S.μ*Real.pi else 0) z|)
      (flatUpperHalfDisk r))
    (hm:(∫z in flatUpperHalfDisk r,z 1*|nativeUnitWindowAxialLog S north (if right then S.μ*Real.pi else 0) z|)≤M):
    IntegrableOn (fun z=>|lift22 (cornerPhysicalVLog S right north) z|) (ball (0:E₄) r)∧
      (∫z in ball (0:E₄) r,|lift22 (cornerPhysicalVLog S right north) z|)≤(2*Real.pi)^2*r*M:=by
  let c:=if right then S.μ*Real.pi else 0
  let V:=lift22 (cornerPhysicalVLog S right north)
  let g:E₂→ℝ≥0∞:=fun z=>ENNReal.ofReal |nativeUnitWindowAxialLog S north c z|
  have hg:Measurable g:=(continuous_abs.measurable.comp (actualAxialLog_measurable S north c)).ennreal_ofReal
  have hVI:IntegrableOn (fun z=>|V z|) (ball (0:E₄) r):=
    ((lift22_smooth (cornerPhysicalVLog_smooth S right north) (cornerPhysicalVLog_even S right north)).continuous.abs.continuousOn.integrableOn_compact
      (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall
  have hE:(fun z:E₄=>ENNReal.ofReal |V z|)=ᵐ[volume.restrict (ball 0 r)] (fun z=>g (cornerHaarFlatPoint z)):=by
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    have hp:|(radialPoint22 z).2|≤1/4:=by
      have H:|(cornerHaarFlatPoint z) 1|≤‖cornerHaarFlatPoint z‖:=by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (cornerHaarFlatPoint z) (1:Fin 2)
      rw [cornerHaarFlatPoint_norm] at H
      exact H.trans ((mem_ball_zero_iff.mp hz).le.trans hrcap)
    change ENNReal.ofReal |cornerPhysicalVLog S right north (radialPoint22 z)| =
      ENNReal.ofReal |nativeUnitWindowAxialLog S north c (microscopicEuclidean (radialPoint22 z))|
    rw [actual_corner_v_match S right north (radialPoint22 z) hp]
  have H:=cornerHaarFlatPoint_weighted_lintegral hg hr
  rw [←lintegral_congr_ae hE,←ofReal_integral_eq_lintegral_ofReal hVI (Eventually.of_forall fun _=>abs_nonneg _),
    show (∫⁻ z in flatUpperHalfDisk r,ENNReal.ofReal (z 1)*g z)=
      ENNReal.ofReal (∫z in flatUpperHalfDisk r,z 1*|nativeUnitWindowAxialLog S north c z|)
        from ofReal_weighted_axial_integral S north c r hi] at H
  refine ⟨hVI,(ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) hM0)).mp ?_⟩
  rw [ENNReal.ofReal_mul (by positivity)]
  exact H.trans (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hm))

/-- The genuine actual centered Haar L1 moments at one uniform
radius, also valid for every smaller positive radius. Both
corner flags and every physical open-axis center are included. -/
theorem fixedSpin_unitWindow_axial_lift_l1 {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2):
    ∃R>0,R≤1/4∧∃L3≥0,∃L4≥0,∀(S:Space)(T:GlobalTwist S),
      S.Λ=Λ→T.J=J→S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
      ∀r∈Ioc (0:ℝ) R,
      (∀(north:Bool)(c:ℝ),c∈Icc 0 (S.μ*Real.pi)→
        IntegrableOn (fun z=>|lift3 (axisPhysicalVLog S north c) z|) (ball (0:E₃) r)∧
        (∫z in ball (0:E₃) r,|lift3 (axisPhysicalVLog S north c) z|)≤L3)∧
      (∀(right north:Bool),
        IntegrableOn (fun z=>|lift22 (cornerPhysicalVLog S right north) z|) (ball (0:E₄) r)∧
        (∫z in ball (0:E₄) r,|lift22 (cornerPhysicalVLog S right north) z|)≤L4):=by
  obtain ⟨R,hR,_,M,hM,Np,_,H⟩:=fixedSpin_unitWindow_axis_stage0_moments_with_axialLog (A:=A) hΛ hJ hδ hδπ
  let R₀:=min R (1/4)
  have hR₀:0<R₀:=lt_min hR (by norm_num)
  have hRcap:R₀≤1/4:=min_le_right _ _
  refine ⟨R₀,hR₀,hRcap,2*Real.pi*M,by positivity,(2*Real.pi)^2*R₀*M,by positivity,?_⟩
  intro S T hS hT hAl hAr r hr
  have hrR:r≤R:=hr.2.trans (min_le_left _ _)
  have hrcap:r≤1/4:=hr.2.trans hRcap
  constructor
  · intro north c hc
    obtain ⟨_,_,_,_,hI,hm⟩:=H S T hS hT hAl hAr north c hc
    obtain ⟨hI',hm'⟩:=actualAxialWeighted_restrict S north c hrR hI hm
    exact actual_axis_lift_abs_bound S north c hr.1 hrcap hM hI' hm'
  · intro right north
    let c:=if right then S.μ*Real.pi else 0
    have hc:c∈Icc 0 (S.μ*Real.pi):=by
      cases right <;> simp [c,(mul_pos S.μ_pos Real.pi_pos).le]
    obtain ⟨_,_,_,_,hI,hm⟩:=H S T hS hT hAl hAr north c hc
    obtain ⟨hI',hm'⟩:=actualAxialWeighted_restrict S north c hrR hI hm
    obtain ⟨hJ,hb⟩:=actual_corner_lift_abs_bound S right north hr.1 hrcap hM hI' hm'
    refine ⟨hJ,hb.trans ?_⟩
    gcongr
    exact hr.2

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
