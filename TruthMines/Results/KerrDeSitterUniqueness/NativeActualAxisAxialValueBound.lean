/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualCornerAxialValueBound
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticSignedRegularC1
import Mathlib.Tactic

/-! # Actual open-axis axial value bound with a prescribed margin cap

The same normalized physical source estimate as at the corner uses the
genuine normal-first three-dimensional lift. The open-axis comparison
radius may be chosen after the corner radius.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal ContDiff Laplacian
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem axisPhysicalOrbit_mem_collar (S:Space)(north:Bool)(c:ℝ){δ:ℝ}
    (_hδ:0<δ)(_hδπ:δ<Real.pi){p:OrbitPlane}(hy:0≤p.1)(hy':p.1≤δ)
    (hx:0≤c+p.2)(hx':c+p.2≤S.μ*Real.pi):
    axisPhysicalOrbit S north c p∈relativeAxisCollar north δ:=by
  have H0:0≤(c+p.2)/S.μ:=div_nonneg hx S.μ_pos.le
  have H1:(c+p.2)/S.μ≤Real.pi:=(div_le_iff₀ S.μ_pos).2 (by simpa [mul_comm] using hx')
  rw [axisPhysicalOrbit_coords]
  cases north <;>
    simp only [relativeAxisCollar,orbitRect,relativeAxisCollarLower,relativeAxisCollarUpper,
      Bool.false_eq_true,ite_false,ite_true] <;>
    constructor <;> constructor <;> linarith

theorem fixedSpin_axis_physical_axial_value_bound {Λ J A δ Rcap:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2)(hcap:0<Rcap):
    ∃margin>0,margin≤Rcap∧∃R>0,R≤δ∧∃K≥0,∀(S:Space)(T:GlobalTwist S),
      S.Λ=Λ→T.J=J→S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
      ∀(north:Bool)(c:ℝ),4*margin≤c→c+4*margin≤S.μ*Real.pi→
      ∀z∈physicalDensityHalfWindow 0 (R/2),|axisPhysicalVLog S north c (z 0,z 1)|≤K:=by
  obtain ⟨Rg,hRg,hRgcap,Ng,hNg,HG⟩:=fixedSpin_axis_physical_logDensity_L5_with_radius_cap (A:=A) hΛ hJ hδ hδπ hcap
  obtain ⟨Rh,hRh,hRhcap,M,hM,HH⟩:=fixedSpin_axis_physical_density_harnack_with_radius_cap (A:=A) hΛ hJ hδ hδπ hcap
  obtain ⟨Rl,hRl,hRlcap,L3,hL3,L4,hL4,HL⟩:=fixedSpin_unitWindow_axial_lift_l1 (A:=A) hΛ hJ hδ hδπ
  obtain ⟨β,hβ,HB⟩:=fixedSpin_axialCorrection_collar_bound (A:=A) hΛ hJ hδ hδπ
  obtain ⟨C,hC,hker⟩:=radialSignedFlatProjection_kernel_bounds 0
  obtain ⟨W,hW,hwei⟩:=radialSignedFlatProjection_weightedNewton_first 0
  let H:=euclideanNewtonHarnackConstant 2
  have hH:0<H:=euclideanNewtonHarnackConstant_pos 2
  let Rmax:=min (Rg/2) (min Rh (min Rl δ))
  have hRmax:0<Rmax:=by dsimp[Rmax];positivity
  obtain ⟨R,hR,hRcap,K,hK,Habs⟩:=flatLift_axial_value_bound (p:=1) (i:=0) (a:=H⁻¹) (b:=H)
    (by norm_num) hC.le hW.le hM hNg (inv_pos.mpr hH) hH.le hβ hL3 hRmax
    (radialSignedFlatProjection_measurable 0)
    (fun x=>radialSignedFlatProjection3_nonneg x) hker hwei
  have hRgR:R≤Rg/2:=hRcap.trans (min_le_left _ _)
  have hRhR:R≤Rh:=hRcap.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hRlR:R≤Rl:=hRcap.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδR:R≤δ:=hRcap.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hRquarter:R≤1/4:=hRlR.trans hRlcap
  let margin:=max Rg Rh
  have hmpos:0<margin:=hRg.trans_le (le_max_left _ _)
  have hmcap:margin≤Rcap:=max_le hRgcap hRhcap
  refine ⟨margin,hmpos,hmcap,R,hR,hδR,K,hK,?_⟩
  intro S T hS hT hAl hAr north c hc hc' z hz
  have hcg:4*Rg≤c:=by linarith [le_max_left Rg Rh]
  have hcg':c+4*Rg≤S.μ*Real.pi:=by linarith [le_max_left Rg Rh]
  have hch:4*Rh≤c:=by linarith [le_max_right Rg Rh]
  have hch':c+4*Rh≤S.μ*Real.pi:=by linarith [le_max_right Rg Rh]
  have hc0:c∈Icc 0 (S.μ*Real.pi):=⟨by linarith,by linarith⟩
  let q:=axisPhysicalDensityProfile S north c
  let Q:=axisPhysicalDensityPotential S north c
  let v:=axisPhysicalVLog S north c
  let vp:=axisPhysicalVPlus S T north c
  let qflat:=q∘euclideanPlane
  have qs:=axisPhysicalDensityProfile_smooth S north c
  have qe:=axisPhysicalDensityProfile_even S north c
  have qfs:ContDiff ℝ ∞ qflat:=qs.comp euclideanPlane.contDiff
  obtain ⟨hq0,hcmp,hInt,hMo⟩:=HG S T hS hT hAl hAr north c hcg hcg'
  obtain ⟨hDomain,V,hVm,hV0,hVmo,hVe,hHarnack⟩:=HH S T hS hT hAl hAr north c hch hch'
  let D:=physicalDensityHalfWindow 0 (Rg/2)
  have hpos(y:E₂)(hy:y∈D):0<qflat y:=by
    have hy':y∈physicalDensityHalfWindow 0 Rg:=
      ⟨closedBall_subset_closedBall (by linarith) hy.1,hy.2⟩
    exact (div_pos hq0 hH).trans_le (hcmp y hy').1
  obtain ⟨F,hFm,hF0,hFe,hFmo⟩:=local_logGradient_momentFive qfs
    (physicalDensityHalfWindow_measurable _ _) hpos hNg hInt hMo
  let P:=radialSignedFlatProjection 0
  let qL:=lift3 q
  let vL:=lift3 v
  let vpL:=lift3 vp
  let VL:=fun x:E₃=>Q (radialPoint x)
  let TL:=fun x:E₃=>twistEnergy S T (axisPhysicalOrbit S north c (radialPoint x))
  let l:ℝ:=(qflat 0)⁻¹
  have hl:0<l:=inv_pos.mpr hq0
  let qn:=fun x:E₃=>l*qL x
  let U:=gradient qn
  have hqLs:ContDiff ℝ ∞ qL:=lift3_smooth qs qe
  have hvLs:ContDiff ℝ ∞ vL:=lift3_smooth
    (axisPhysicalVLog_smooth S north c) (axisPhysicalVLog_even S north c)
  have hvpLs:ContDiff ℝ ∞ vpL:=lift3_smooth
    (axisPhysicalVPlus_smooth S T north c) (axisPhysicalVPlus_even S T north c)
  obtain ⟨hp,hps,hpe,hpQ,hpEq⟩:=axisPhysical_upperProduct_lift3 S T north c
  obtain ⟨hm,hms,hme,hmQ,hmEq⟩:=axisPhysical_axialProduct_lift3 S T north c
  let Hplus:=hp∘radialPoint
  let Hminus:=hm∘radialPoint
  let g:=fun x:E₃=>qn x*VL x/2+l*(|Hplus x|+|Hminus x|)
  have hg:Continuous g:=by
    unfold g
    have hqn:Continuous qn:=(contDiff_const.mul hqLs).continuous
    exact ((hqn.mul ((axisPhysicalDensityPotential_smooth S north c).continuous.comp
      radialPoint_continuous)).div_const _).add
        (continuous_const.mul ((hps.continuous.comp radialPoint_continuous).abs.add
          (hms.continuous.comp radialPoint_continuous).abs))
  have hPx(x:E₃):euclideanPlane (P x)=radialPoint x:=by
    change euclideanPlane (radialSignedFlatProjection 0 x)=radialPoint x
    rw [radialSignedFlatProjection3_eq,microscopicEuclidean_plane]
  have hqL(x:E₃):qL x=qflat (P x):=by
    change q (radialPoint x)=q (euclideanPlane (P x))
    rw [hPx x]
  have hcenter:microscopicEuclidean (0,0)=0:=by ext j;fin_cases j <;> rfl
  have hPD(x:E₃)(hx:x∈closedBall (0:E₃) R):P x∈D:=by
    refine ⟨?_,radialSignedFlatProjection3_nonneg x⟩
    rw [hcenter,mem_closedBall,dist_zero_right,radialSignedFlatProjection3_norm]
    have H0:‖x‖≤R:=by simpa only [mem_closedBall,dist_zero_right] using hx
    exact H0.trans hRgR
  have hbig(x:E₃)(hx:x∈closedBall (0:E₃) R):
      densityMeridianSection4 (P x)∈ball (0:E₄) (4*Rh):=by
    rw [mem_ball_zero_iff,densityMeridianSection4_norm,radialSignedFlatProjection3_norm]
    have H0:‖x‖≤R:=by simpa only [mem_closedBall,dist_zero_right] using hx
    linarith
  have hRad(x:E₃):
      radialPoint4 (densityMeridianSection4 (P x))=radialPoint x:=by
    rw [densityMeridianSection4_radialPoint,abs_of_nonneg (radialSignedFlatProjection3_nonneg x)]
    exact hPx x
  have hVeq(x:E₃)(hx:x∈closedBall (0:E₃) R):VL x=V (P x):=by
    have H0:=hVe (hbig x hx)
    change V (radialSignedFlatProjection 1 (densityMeridianSection4 (P x)))=
      Q (radialPoint4 (densityMeridianSection4 (P x))) at H0
    rw [densityMeridianSection4_projection _ (radialSignedFlatProjection3_nonneg x),hRad x] at H0
    exact H0.symm
  have hdom(x:E₃)(hx:x∈closedBall (0:E₃) R):
      (radialPoint x).1≤1/4∧(radialPoint x).2∈Icc (-c) (S.μ*Real.pi-c)∧
      axisPhysicalOrbit S north c (radialPoint x)∈relativeAxisCollar north δ:=by
    have hd:=hDomain (hbig x hx)
    have hA:0<c+(radialPoint x).2:=by
      rw [←hRad x];exact hd.2.1
    have hA':c+(radialPoint x).2<S.μ*Real.pi:=by
      rw [←hRad x];exact hd.2.2
    have hB':(radialPoint x).1≤R:=by
      rw [←hPx x,euclideanPlane_apply]
      exact ((le_abs_self _).trans (microscopic_coordinate_abs_le (P x) 0)).trans (by
        rw [radialSignedFlatProjection3_norm];simpa only [mem_closedBall,dist_zero_right] using hx)
    have hp0:0≤(radialPoint x).1:=norm_nonneg _
    exact ⟨hB'.trans hRquarter,⟨by linarith,by linarith⟩,
      axisPhysicalOrbit_mem_collar S north c hδ (by linarith) hp0 (hB'.trans hδR) hA.le hA'.le⟩
  have hqB(x:E₃)(hx:x∈closedBall (0:E₃) R):H⁻¹≤qn x∧qn x≤H:=by
    have hyD:=hPD x hx
    have hyR:P x∈physicalDensityHalfWindow 0 Rg:=
      ⟨closedBall_subset_closedBall (by linarith) hyD.1,hyD.2⟩
    have H0:=hcmp (P x) hyR
    change qflat 0/H≤qflat (P x)∧qflat (P x)≤H*qflat 0 at H0
    have hqzero:0<qflat 0:=hq0
    dsimp[qn,l]
    rw [hqL x]
    constructor
    · have E:(qflat 0)⁻¹*(qflat 0/H)=H⁻¹:=by field_simp
      rw [←E]
      exact mul_le_mul_of_nonneg_left H0.1 (inv_nonneg.mpr hqzero.le)
    · have E:(qflat 0)⁻¹*(H*qflat 0)=H:=by field_simp
      rw [←E]
      exact mul_le_mul_of_nonneg_left H0.2 (inv_nonneg.mpr hqzero.le)
  have hcor(x:E₃)(hx:x∈closedBall (0:E₃) R):vL x≤vpL x∧vpL x≤vL x+β:=by
    have H0:=hdom x hx
    have Hd:=HB S T hS hT hAl hAr north (axisPhysicalOrbit S north c (radialPoint x)) H0.2.2
    change v (radialPoint x)≤vp (radialPoint x)∧vp (radialPoint x)≤v (radialPoint x)+β
    rw [show vp (radialPoint x)=v (radialPoint x)+nativeAxialCorrection S T north
      (axisPhysicalOrbit S north c (radialPoint x)) from
      axisPhysicalVPlus_correction S T north c (by
        rw [abs_of_nonneg (show 0≤(radialPoint x).1 from norm_nonneg _)];exact H0.1)]
    constructor <;> linarith [Hd.1,Hd.2]
  have h0(x:E₃)(hx:x∈ball (0:E₃) R):0≤qL x∧0≤VL x∧0≤TL x:=by
    have hxC:=ball_subset_closedBall hx
    refine ⟨?_,?_,?_⟩
    · rw [hqL];exact (hpos (P x) (hPD x hxC)).le
    · rw [hVeq x hxC];exact hV0 _
    · unfold TL twistEnergy conformalDot
      simp only [←sq]
      positivity
  have Hprod:=normalized_axial_product_inequalities hl qL vL vpL VL TL Hplus Hminus hqLs hvLs hvpLs
    (ball (0:E₃) R) h0
    (fun x hx=>by
      have H0:=hdom x (ball_subset_closedBall hx)
      exact hpEq x H0.1 H0.2.1)
    (fun x hx=>by
      have H0:=hdom x (ball_subset_closedBall hx)
      exact hmEq x H0.1 H0.2.1)
  have Hcmp(x:E₃)(hx:x∈ball (0:E₃) R):
      ‖U x‖≤H*F (P x)∧
      (0<(P x) 0→g x≤H*V (P x)+2*H*((P x) 0)⁻¹*F (P x)):=by
    have hxC:=ball_subset_closedBall hx
    have hyD:=hPD x hxC
    have hpp:partialDeriv 0 qflat (P x)=orbD 0 q (radialPoint x):=by
      rw [plane_partial (qs.differentiable (by simp) _),hPx x]
    have hc1:(P x) 0=(radialPoint x).1:=congrArg Prod.fst (hPx x)
    have H0:=normalized_meridional_source_comparison (i:=0) hqLs qfs hl (hV0 (P x)) x (P x)
      (hpos (P x) hyD) (hqL x) (hqB x hxC).2 (lift3_fderiv_norm qs qe x)
      (hFe hyD) (show (P x) 0*Hplus x=partialDeriv 0 qflat (P x) by
        rw [hpp,hpQ,hc1];rfl)
      (show (P x) 0*Hminus x=partialDeriv 0 qflat (P x) by rw [hpp,hmQ,hc1];rfl)
    refine ⟨H0.1,?_⟩
    intro h
    dsimp[g,qn]
    rw [hVeq x hxC]
    exact H0.2 h
  have hae:∀ᵐ x:E₃ ∂volume,x∈ball (0:E₃) R→
      g x≤H*V (P x)+2*H*((P x) 0)⁻¹*F (P x):=by
    filter_upwards [radialSignedFlatProjection3_normal_ae_ne_zero] with x hx
    intro hxB
    exact (Hcmp x hxB).2 (lt_of_le_of_ne (radialSignedFlatProjection3_nonneg x) hx.symm)
  have Hval:=Habs V F hVm hFm hV0 hF0 hVmo hFmo 0 qn vL vpL g U
    Hprod.1 hvLs hvpLs Hprod.2.1 hg hqB hcor Hprod.2.2.2.1 Hprod.2.2.2.2
    (fun x hx=>(Hcmp x hx).1) Hprod.2.2.1 hae
    ((HL S T hS hT hAl hAr R ⟨hR,hRlR⟩).1 north c hc0).2
  let w:=staticRegularSection3 z
  have hw:‖w‖=‖z‖:=staticRegularSection3_norm z
  have hwp:radialPoint w=(z 0,z 1):=by rw [staticRegularSection3_radialPoint,abs_of_nonneg hz.2]
  have hwR:w∈closedBall (0:E₃) (R/2):=by
    rw [mem_closedBall,dist_zero_right,hw]
    have hzz:z∈closedBall (0:E₂) (R/2):=by simpa only [hcenter] using hz.1
    simpa only [mem_closedBall,dist_zero_right] using hzz
  have H0:=Hval w hwR
  change |v (radialPoint w)|≤K at H0
  rwa [hwp] at H0

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
