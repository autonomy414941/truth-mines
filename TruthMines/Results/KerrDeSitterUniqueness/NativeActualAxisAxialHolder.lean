/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeFirstRadiusLiftedSmoothPoissonHolder
import all TruthMines.Results.KerrDeSitterUniqueness.NativeActualCornerAxialHolder
import all TruthMines.Results.KerrDeSitterUniqueness.NativeActualAxisAxialValueBound
import all TruthMines.Results.KerrDeSitterUniqueness.NativeNormalizedAxialProduct
import all TruthMines.Results.KerrDeSitterUniqueness.NativeRelativeTwistCollar
public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualAxialHolderSourceCaps
import Mathlib.Tactic

/-! Theorem E on the actual open-axis normal-first chart. The
true first-radius source quotient and all ordinary flat moments use
the prescribed margin cap. A common twist value cap is explicit. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function
open scoped Topology ContDiff ENNReal NNReal Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

theorem fixedSpin_axis_physical_axial_holder_of_twist_cap {Λ J A δ Tcap Rcap:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2)(hTcap:0≤Tcap)(hcap:0<Rcap)
    (hTwist:∀(S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→
      S.horizonAreaLeft≤A→S.horizonAreaRight≤A→∀p∈closedOrbitRect2,twistEnergy S T p≤Tcap):
    ∃margin>0,margin≤Rcap∧∃R>0,∃H:ℝ≥0,∀(S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→
      S.horizonAreaLeft≤A→S.horizonAreaRight≤A→∀(north:Bool)(c:ℝ),
      4*margin≤c→c+4*margin≤S.μ*Real.pi→
      HolderOnWith H (3/5:ℝ≥0) (fun z:E₂=>axisPhysicalVLog S north c (z 0,z 1))
        (physicalDensityHalfWindow 0 R):=by
  obtain ⟨Rg,hRg,hRgcap,Ng,hNg,Hlog,HG⟩:=fixedSpin_axis_physical_logDensity_Morrey_with_radius_cap (A:=A) hΛ hJ hδ hδπ hcap
  obtain ⟨Rh,hRh,hRhcap,M,hM,HH⟩:=fixedSpin_axis_physical_density_harnack_with_radius_cap (A:=A) hΛ hJ hδ hδπ hcap
  obtain ⟨mV,hmV,hmVcap,Rv,hRv,hRvδ,Kv,hKv,HV⟩:=fixedSpin_axis_physical_axial_value_bound (A:=A) hΛ hJ hδ hδπ hcap
  let R:=min (Rg/2) (min Rh (min (Rv/2) (1/4)))
  have hR:0<R:=by dsimp[R];positivity
  have hRgR:R≤Rg/2:=min_le_left _ _
  have hRhR:R≤Rh:=(min_le_right _ _).trans (min_le_left _ _)
  have hRvR:R≤Rv/2:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hR4:R≤1/4:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let margin:=max Rg (max Rh mV)
  have hmargin:0<margin:=hRg.trans_le (le_max_left _ _)
  have hmarginCap:margin≤Rcap:=max_le hRgcap (max_le hRhcap hmVcap)
  let H:=euclideanNewtonHarnackConstant 2
  have hH:0<H:=euclideanNewtonHarnackConstant_pos 2
  let Cg:ℝ:=(2:ℝ)^(3/2:ℝ)*((H/2)^(3/2:ℝ)*M+
    (2*H*Tcap)^(3/2:ℝ)*(volume:Measure E₂).real (ball 0 R))
  let Ck:ℝ:=H^(5:ℝ)*Ng
  let Cf:ℝ:=(Kv*H)^(5:ℝ)*Ng
  obtain ⟨Hw,hHw,HW⟩:=radialSigned3_inverseFirst_smooth_poisson_holder (M:=H*Kv)
    (Ng:=Cg) (Nk:=Ck) (NF:=Cf) hR (by positivity)
    (by dsimp[Cg];positivity) (by dsimp[Ck];positivity) (by dsimp[Cf];positivity)
  let C:ℝ:=H*(Hw+Kv*H*(Hlog:ℝ))
  have hC:0≤C:=by dsimp[C];positivity
  refine ⟨margin,hmargin,hmarginCap,R/32,by positivity,C.toNNReal,?_⟩
  intro S T hS hT hAl hAr north c hc hc'
  have hmg:Rg≤margin:=le_max_left _ _
  have hmh:Rh≤margin:=(le_max_left _ _).trans (le_max_right _ _)
  have hmm:mV≤margin:=(le_max_right _ _).trans (le_max_right _ _)
  have hcg:4*Rg≤c:=by linarith
  have hcg':c+4*Rg≤S.μ*Real.pi:=by linarith
  have hch:4*Rh≤c:=by linarith
  have hch':c+4*Rh≤S.μ*Real.pi:=by linarith
  have hcv:4*mV≤c:=by linarith
  have hcv':c+4*mV≤S.μ*Real.pi:=by linarith
  have hcenter:microscopicEuclidean (0,0)=0:=by ext j;fin_cases j <;> rfl
  let q:=axisPhysicalDensityProfile S north c
  let v:=axisPhysicalVLog S north c
  let Q:=axisPhysicalDensityPotential S north c
  let A₀:=axisPhysicalOrbit S north c
  let qflat:=q∘euclideanPlane
  have qs:=axisPhysicalDensityProfile_smooth S north c
  have qe:=axisPhysicalDensityProfile_even S north c
  have qfs:ContDiff ℝ ∞ qflat:=qs.comp euclideanPlane.contDiff
  obtain ⟨hq0,hcmp,hInt,hMo,hLog⟩:=HG S T hS hT hAl hAr north c hcg hcg'
  obtain ⟨hDomain,V,hVm,hV0,hVmo,hVe,hHarnack⟩:=HH S T hS hT hAl hAr north c hch hch'
  let D:=physicalDensityHalfWindow 0 (Rg/2)
  have hpos(y:E₂)(hy:y∈D):0<qflat y:=by
    have hy':y∈physicalDensityHalfWindow 0 Rg:=
      ⟨closedBall_subset_closedBall (by linarith) hy.1,hy.2⟩
    exact (div_pos hq0 hH).trans_le (hcmp y hy').1
  obtain ⟨G,hGm,hG0,hGe,hGmo⟩:=local_logGradient_momentFive qfs
    (physicalDensityHalfWindow_measurable 0 _) hpos hNg hInt hMo
  have hGF:FlatLpMomentBound G 5 Ng:=FlatLpMomentBound.of_nonnegative_lintegral
    (by norm_num) hNg hGm hG0 hGmo
  have hVF:FlatLpMomentBound V (3/2) M:=FlatLpMomentBound.of_nonnegative_lintegral
    (by norm_num) hM hVm hV0 hVmo
  let P₀:=radialSignedFlatProjection 0
  let qL:=lift3 q
  let vL:=lift3 v
  let VL:=fun x:E₃=>Q (radialPoint x)
  let TL:=fun x:E₃=>twistEnergy S T (A₀ (radialPoint x))
  let l:ℝ:=(qflat 0)⁻¹
  have hl:0<l:=inv_pos.mpr hq0
  let qn:=fun x:E₃=>l*qL x
  let w:=fun x:E₃=>qn x*vL x
  let F:=fun x:E₃=>vL x•gradient qn x
  have hqLs:ContDiff ℝ ∞ qL:=lift3_smooth qs qe
  have hvLs:ContDiff ℝ ∞ vL:=lift3_smooth
    (axisPhysicalVLog_smooth S north c) (axisPhysicalVLog_even S north c)
  have hqns:ContDiff ℝ ∞ qn:=contDiff_const.mul hqLs
  have hws:ContDiff ℝ ∞ w:=hqns.mul hvLs
  have hFs:ContDiff ℝ ∞ F:=hvLs.smul (euclidean_nativeGradient_smooth hqns)
  obtain ⟨h,hs,he,hfac,hEq⟩:=axisPhysical_axialProduct_lift3 S T north c
  let k:=fun x:E₃=> -l*(P₀ x 0)*h (radialPoint x)
  let g:=fun x:E₃=> -qn x*VL x/2-2*qn x*TL x
  let χ:E₂→ℝ:=(ball (0:E₂) R).indicator fun _=>1
  let gbar:=fun y:E₂=>(H/2)*V y+(2*H*Tcap)*χ y
  let kbar:=fun y:E₂=>H*G y
  let Fbar:=fun y:E₂=>(Kv*H)*G y
  have hgbar:FlatLpMomentBound gbar (3/2) Cg:=by
    apply FlatLpMomentBound.add_of_nonnegative (by norm_num)
    · intro y;exact mul_nonneg (by positivity) (hV0 y)
    · intro y;apply mul_nonneg (by positivity)
      unfold χ
      by_cases hy:y∈ball (0:E₂) R <;> simp [hy]
    · exact FlatLpMomentBound.const_mul (by norm_num) (by positivity) hVF
    · exact FlatLpMomentBound.const_mul (by norm_num) (by positivity) (FlatLpMomentBound.ball_indicator (by norm_num))
  have hkbar:FlatLpMomentBound kbar 5 Ck:=FlatLpMomentBound.const_mul (by norm_num) hH.le hGF
  have hFbar:FlatLpMomentBound Fbar 5 Cf:=FlatLpMomentBound.const_mul (by norm_num) (mul_nonneg hKv hH.le) hGF
  have hPx(x:E₃):euclideanPlane (P₀ x)=radialPoint x:=by
    rw [show P₀ x=radialSignedFlatProjection 0 x from rfl,radialSignedFlatProjection3_eq,microscopicEuclidean_plane]
  have hqL(x:E₃):qL x=qflat (P₀ x):=by
    change q (radialPoint x)=q (euclideanPlane (P₀ x))
    rw [hPx]
  have hPD(x:E₃)(hx:x∈closedBall (0:E₃) R):P₀ x∈D:=by
    refine ⟨?_,radialSignedFlatProjection3_nonneg x⟩
    rw [hcenter,mem_closedBall,dist_zero_right,radialSignedFlatProjection3_norm]
    exact (by simpa [mem_closedBall,dist_zero_right] using hx : ‖x‖≤R).trans hRgR
  have hbig(x:E₃)(hx:x∈closedBall (0:E₃) R):
      densityMeridianSection4 (P₀ x)∈ball (0:E₄) (4*Rh):=by
    rw [mem_ball_zero_iff,densityMeridianSection4_norm,radialSignedFlatProjection3_norm]
    have H0:‖x‖≤R:=by simpa only [mem_closedBall,dist_zero_right] using hx
    linarith
  have hRad(x:E₃):
      radialPoint4 (densityMeridianSection4 (P₀ x))=radialPoint x:=by
    rw [densityMeridianSection4_radialPoint,abs_of_nonneg (radialSignedFlatProjection3_nonneg x)]
    exact hPx x
  have hVeq(x:E₃)(hx:x∈closedBall (0:E₃) R):VL x=V (P₀ x):=by
    have H0:=hVe (hbig x hx)
    change V (radialSignedFlatProjection 1 (densityMeridianSection4 (P₀ x)))=
      Q (radialPoint4 (densityMeridianSection4 (P₀ x))) at H0
    rw [densityMeridianSection4_projection _ (radialSignedFlatProjection3_nonneg x),hRad x] at H0
    exact H0.symm
  have hdom(x:E₃)(hx:x∈closedBall (0:E₃) R):
      (radialPoint x).1≤1/4∧(radialPoint x).2∈Icc (-c) (S.μ*Real.pi-c)∧
        A₀ (radialPoint x)∈closedOrbitRect2:=by
    have hd:=hDomain (hbig x hx)
    have hA:0<c+(radialPoint x).2:=by
      rw [←hRad x];exact hd.2.1
    have hA':c+(radialPoint x).2<S.μ*Real.pi:=by
      rw [←hRad x];exact hd.2.2
    have hB':(radialPoint x).1≤R:=by
      rw [←hPx x,euclideanPlane_apply]
      exact ((le_abs_self _).trans (microscopic_coordinate_abs_le (P₀ x) 0)).trans (by
        rw [radialSignedFlatProjection3_norm];simpa only [mem_closedBall,dist_zero_right] using hx)
    have hp0:0≤(radialPoint x).1:=norm_nonneg _
    have hCol:=axisPhysicalOrbit_mem_collar S north c (δ:=1/4) (by norm_num)
      (by linarith [Real.pi_gt_three]) hp0 (hB'.trans hR4) hA.le hA'.le
    exact ⟨hB'.trans hR4,⟨by linarith,by linarith⟩,
      relativeAxisCollar_closed north (by norm_num) (by linarith [Real.pi_gt_three]) hCol⟩
  have hqB(x:E₃)(hx:x∈closedBall (0:E₃) R):H⁻¹≤qn x∧qn x≤H:=by
    have hyD:=hPD x hx
    have hyR:P₀ x∈physicalDensityHalfWindow 0 Rg:=
      ⟨closedBall_subset_closedBall (by linarith) hyD.1,hyD.2⟩
    have H0:=hcmp (P₀ x) hyR
    change qflat 0/H≤qflat (P₀ x)∧qflat (P₀ x)≤H*qflat 0 at H0
    have hqzero:0<qflat 0:=hq0
    dsimp[qn,l]
    rw [hqL x]
    constructor
    · have E:(qflat 0)⁻¹*(qflat 0/H)=H⁻¹:=by field_simp
      rw [←E];exact mul_le_mul_of_nonneg_left H0.1 (inv_nonneg.mpr hqzero.le)
    · have E:(qflat 0)⁻¹*(H*qflat 0)=H:=by field_simp
      rw [←E];exact mul_le_mul_of_nonneg_left H0.2 (inv_nonneg.mpr hqzero.le)
  have hvB(x:E₃)(hx:x∈closedBall (0:E₃) R):|vL x|≤Kv:=by
    have hpv:P₀ x∈physicalDensityHalfWindow 0 (Rv/2):=by
      refine ⟨?_,radialSignedFlatProjection3_nonneg x⟩
      rw [hcenter,mem_closedBall,dist_zero_right,radialSignedFlatProjection3_norm]
      exact (by simpa [mem_closedBall,dist_zero_right] using hx : ‖x‖≤R).trans hRvR
    have H0:=HV S T hS hT hAl hAr north c hcv hcv' (P₀ x) hpv
    change |v (radialPoint x)|≤Kv
    rw [←hPx x,euclideanPlane_apply]
    exact H0
  have hqpos(x:E₃)(hx:x∈closedBall (0:E₃) R):0<qn x:=
    (inv_pos.mpr hH).trans_le (hqB x hx).1
  have hFgrad(x:E₃)(hx:x∈closedBall (0:E₃) R):
      ‖gradient qn x‖≤H*G (P₀ x):=by
    rw [euclidean_normalizedGradient_norm hqLs hl.le,lift3_fderiv_norm qs qe x,
      hGe (hPD x hx)]
    change l*‖fderiv ℝ qflat (P₀ x)‖≤H*‖fderiv ℝ (fun y=>Real.log (qflat y)) (P₀ x)‖
    rw [euclidean_logGradient_norm qfs _ (hpos _ (hPD x hx))]
    calc
      _=(l*qflat (P₀ x))*(‖fderiv ℝ qflat (P₀ x)‖/qflat (P₀ x)):=by
        field_simp [(hpos _ (hPD x hx)).ne']
      _≤H*(‖fderiv ℝ qflat (P₀ x)‖/qflat (P₀ x)):=
        mul_le_mul_of_nonneg_right (by rw [←hqL];exact (hqB x hx).2)
          (div_nonneg (norm_nonneg _) (hpos _ (hPD x hx)).le)
  have hKgrad(x:E₃)(hx:x∈closedBall (0:E₃) R):|k x|≤H*G (P₀ x):=by
    have hc1:(P₀ x) 0=(radialPoint x).1:=congrArg Prod.fst (hPx x)
    have hpp:partialDeriv 0 qflat (P₀ x)=orbD 0 q (radialPoint x):=by
      rw [plane_partial (qs.differentiable (by simp) _),hPx x]
    have hpart:|partialDeriv 0 qflat (P₀ x)|≤‖fderiv ℝ qflat (P₀ x)‖:=by
      rw [←Real.norm_eq_abs,partialDeriv]
      exact ((fderiv ℝ qflat (P₀ x)).le_opNorm (stdBasis 0)).trans_eq (by rw [norm_stdBasis,mul_one])
    change |-l*(P₀ x) 0*h (radialPoint x)|≤_
    rw [mul_assoc,hc1,←hfac,←hpp,abs_mul,abs_neg,abs_of_pos hl]
    have Dg:=hFgrad x hx
    rw [euclidean_normalizedGradient_norm hqLs hl.le,lift3_fderiv_norm qs qe x] at Dg
    exact (mul_le_mul_of_nonneg_left hpart hl.le).trans Dg
  have hgC:Continuous g:=by
    have hTc:Continuous TL:=by
      unfold TL
      rw [show twistEnergy S T=fun p=>(compactnessTwistX S T p)^2+(compactnessTwistY S T p)^2 from
        funext (compactness_twist_energy S T)]
      exact (((compactnessTwistX_smooth S T).continuous.pow 2).add
        ((compactnessTwistY_smooth S T).continuous.pow 2)).comp
        ((axisPhysicalOrbit_smooth S north c).continuous.comp radialPoint_continuous)
    have hVL:Continuous VL:=(axisPhysicalDensityPotential_smooth S north c).continuous.comp radialPoint_continuous
    exact ((hqns.continuous.neg.mul hVL).div_const _).sub ((continuous_const.mul hqns.continuous).mul hTc)
  have hkM:Measurable k:=
    (measurable_const.mul ((EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 2)).continuous.measurable.comp
      (radialSignedFlatProjection_measurable 0))).mul (hs.continuous.measurable.comp radialPoint_continuous.measurable)
  have hradius:∀ᵐ x ∂(volume:Measure E₃),(P₀ x) 0≠0:=radialSignedFlatProjection3_normal_ae_ne_zero
  have hKAE:∀ᵐ x ∂(volume:Measure E₃).restrict (ball 0 R),
      k x/(P₀ x 0)=-l*h (radialPoint x):=by
    filter_upwards [ae_restrict_of_ae hradius] with x hx
    unfold k
    field_simp [hx]
  have hKi:IntegrableOn (fun x=>k x/(P₀ x 0)) (ball 0 R):=by
    have H0:IntegrableOn (fun x=> -l*h (radialPoint x)) (ball (0:E₃) R):=
      ((continuous_const.mul (hs.continuous.comp radialPoint_continuous)).continuousOn.integrableOn_compact
        (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
    exact H0.congr (show (fun x=> -l*h (radialPoint x)) =ᵐ[volume.restrict (ball 0 R)]
      (fun x=>k x/(P₀ x 0)) from Filter.EventuallyEq.symm hKAE)
  have hgI:IntegrableOn g (ball 0 R):=
    (hgC.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hFI:IntegrableOn F (ball 0 R):=
    (hFs.continuous.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hPDE:∀ᵐ x ∂(volume:Measure E₃).restrict (ball 0 (R/2)),
      Δ w x=g x+k x/(P₀ x 0)+coordDiv F x:=by
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_mono (Measure.restrict_mono (ball_subset_ball (by linarith:R/2≤R)) le_rfl) hKAE] with x hx hkx
    have hxC:x∈closedBall (0:E₃) R:=closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hx)
    have hd:=hdom x hxC
    have E:w=l•(fun z=>qL z*vL z):=by funext z;change (l*qL z)*vL z=l*(qL z*vL z);ring
    have eq0:=hEq x hd.1 hd.2.1
    change Δ (fun z=>qL z*vL z) x=conductivityDiv vL qL x-qL x*VL x/2-2*qL x*TL x-h (radialPoint x) at eq0
    rw [E,InnerProductSpace.laplacian_smul _ ((hqLs.mul hvLs).contDiffAt.of_le (by simp)),
      hkx,show coordDiv F x=conductivityDiv vL qn x from coordDiv_scalar_gradient hqns hvLs x]
    change l*Δ (fun z=>qL z*vL z) x=g x+(-l*h (radialPoint x))+conductivityDiv vL (fun z=>l*qL z) x
    rw [eq0,conductivityDiv_normalized_second l hqLs hvLs]
    dsimp[g,qn];ring
  have hGdom:∀ᵐ x ∂(volume:Measure E₃).restrict (ball 0 R),|g x|≤|gbar (P₀ x)|:=by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have hxC:=ball_subset_closedBall hx
    have hVL:0≤VL x:=by rw [hVeq x hxC];exact hV0 _
    have hTL0:0≤TL x:=by unfold TL twistEnergy conformalDot;simp only [←sq];positivity
    have hTL:TL x≤Tcap:=hTwist S T hS hT hAl hAr _ (hdom x hxC).2.2
    have hPball:P₀ x∈ball (0:E₂) R:=by
      rw [mem_ball_zero_iff,radialSignedFlatProjection3_norm];exact mem_ball_zero_iff.mp hx
    have hχ:χ (P₀ x)=1:=indicator_of_mem hPball _
    have ha0:= (hqpos x hxC).le
    have ha1:qn x≤H:=(hqB x hxC).2
    change |-qn x*VL x/2-2*qn x*TL x|≤|(H/2)*V (P₀ x)+(2*H*Tcap)*χ (P₀ x)|
    rw [abs_of_nonpos (by nlinarith [mul_nonneg ha0 hVL,mul_nonneg ha0 hTL0]),
      hχ,mul_one,abs_of_nonneg (add_nonneg (mul_nonneg (by positivity) (hV0 _))
        (by positivity)),←hVeq x hxC]
    have h1:=mul_le_mul_of_nonneg_right ha1 hVL
    have h2:=mul_le_mul ha1 hTL hTL0 hH.le
    linarith
  have hKdom:∀ᵐ x ∂(volume:Measure E₃).restrict (ball 0 R),|k x|≤|kbar (P₀ x)|:=by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact (hKgrad x (ball_subset_closedBall hx)).trans (le_abs_self _)
  have hFdom:∀ᵐ x ∂(volume:Measure E₃).restrict (ball 0 R),‖F x‖≤|Fbar (P₀ x)|:=by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have hxC:=ball_subset_closedBall hx
    change ‖vL x•gradient qn x‖≤|(Kv*H)*G (P₀ x)|
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (mul_nonneg hKv hH.le) (hG0 _))]
    calc
      _≤Kv*(H*G (P₀ x)):=mul_le_mul (hvB x hxC) (hFgrad x hxC) (norm_nonneg _) hKv
      _=(Kv*H)*G (P₀ x):=by ring
  have hWB(x:E₃)(hx:x∈ball 0 (R/2)):|w x|≤H*Kv:=by
    have hxC:x∈closedBall 0 R:=ball_subset_closedBall (ball_subset_ball (by linarith:R/2≤R) hx)
    change |qn x*vL x|≤_
    rw [abs_mul,abs_of_pos (hqpos x hxC)]
    exact mul_le_mul (hqB x hxC).2 (hvB x hxC) (abs_nonneg _) hH.le
  have hHold:=HW 0 w g k F hws.contDiffOn hFs.contDiffOn hWB hgC.measurable hkM hFs.continuous.measurable
    hgI hKi hFI hPDE gbar kbar Fbar hgbar hkbar hFbar hGdom hKdom hFdom
  have hsdata(z:E₂)(hz:z∈physicalDensityHalfWindow 0 (R/32)):
      radialPoint (staticRegularSection3 z)=euclideanPlane z:=by
    rw [staticRegularSection3_radialPoint,abs_of_nonneg hz.2,euclideanPlane_apply]
  have hsec(z:E₂)(hz:z∈physicalDensityHalfWindow 0 (R/32)):
      staticRegularSection3 z∈ball (0:E₃) (R/16):=by
    rw [mem_ball_zero_iff,staticRegularSection3_norm]
    exact (by simpa [hcenter,mem_closedBall,dist_zero_right] using hz.1 : ‖z‖≤R/32).trans_lt (by linarith)
  have hsecC(z:E₂)(hz:z∈physicalDensityHalfWindow 0 (R/32)):
      staticRegularSection3 z∈closedBall (0:E₃) R:=
    closedBall_subset_closedBall (by linarith:R/16≤R) (ball_subset_closedBall (hsec z hz))
  intro x hx y hy
  have Hwd:=hHold (staticRegularSection3 x) (hsec x hx) (staticRegularSection3 y) (hsec y hy)
  rw [←map_sub,staticRegularSection3_norm] at Hwd
  have hxq:qflat x>0:=hpos x ⟨closedBall_subset_closedBall (by linarith) hx.1,hx.2⟩
  have hyq:qflat y>0:=hpos y ⟨closedBall_subset_closedBall (by linarith) hy.1,hy.2⟩
  have hxlog:x∈closedBall (0:E₂) (Rg/16):=closedBall_subset_closedBall (by linarith : R/32≤Rg/16) (by simpa only [hcenter] using hx.1)
  have hylog:y∈closedBall (0:E₂) (Rg/16):=closedBall_subset_closedBall (by linarith : R/32≤Rg/16) (by simpa only [hcenter] using hy.1)
  have Hld:=hLog.dist_le hxlog hylog
  rw [Real.dist_eq,dist_eq_norm] at Hld
  have haq:qn (staticRegularSection3 x)=l*qflat x:=by
    change l*q (radialPoint (staticRegularSection3 x))=_
    rw [hsdata x hx];rfl
  have hbq:qn (staticRegularSection3 y)=l*qflat y:=by
    change l*q (radialPoint (staticRegularSection3 y))=_
    rw [hsdata y hy];rfl
  have hlogeq:Real.log (qn (staticRegularSection3 x))-Real.log (qn (staticRegularSection3 y))=
      Real.log (qflat x)-Real.log (qflat y):=by
    rw [haq,hbq,Real.log_mul hl.ne' hxq.ne',Real.log_mul hl.ne' hyq.ne'];ring
  have Hqd:=positive_sub_le_log_sub (hqpos _ (hsecC x hx)) (hqpos _ (hsecC y hy))
    (hqB _ (hsecC x hx)).2 (hqB _ (hsecC y hy)).2
  rw [hlogeq] at Hqd
  have Hq:=Hqd.trans (mul_le_mul_of_nonneg_left Hld hH.le)
  have Hvd:=product_quotient_pair_bound (v:=vL (staticRegularSection3 x))
    (w:=vL (staticRegularSection3 y)) (b:=qn (staticRegularSection3 y)) hH (hqB _ (hsecC x hx)).1 hKv (hvB _ (hsecC y hy))
  change |v (radialPoint (staticRegularSection3 x))-v (radialPoint (staticRegularSection3 y))|≤_ at Hvd
  rw [hsdata x hx,hsdata y hy,euclideanPlane_apply,euclideanPlane_apply] at Hvd
  have hα:((3/5:ℝ≥0):ℝ)=3/5:=by norm_num
  have Hwd' : |qn (staticRegularSection3 x)*vL (staticRegularSection3 x)-
      qn (staticRegularSection3 y)*vL (staticRegularSection3 y)|≤Hw*‖x-y‖^(3/5:ℝ):=Hwd
  have Hq' : |qn (staticRegularSection3 x) - qn (staticRegularSection3 y)|≤
      H*((Hlog:ℝ)*‖x-y‖^(3/5:ℝ)) := by
    simpa only [hα] using Hq
  have Hreal:|v (x 0,x 1)-v (y 0,y 1)|≤C*‖x-y‖^(3/5:ℝ):=by
    refine Hvd.trans ?_
    calc
      _≤H*(Hw*‖x-y‖^(3/5:ℝ)+Kv*(H*((Hlog:ℝ)*‖x-y‖^(3/5:ℝ)))):=
        mul_le_mul_of_nonneg_left (add_le_add Hwd' (mul_le_mul_of_nonneg_left Hq' hKv)) hH.le
      _=C*‖x-y‖^(3/5:ℝ):=by dsimp[C];ring
  rw [edist_dist,edist_dist,hα,ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by norm_num:(0:ℝ)≤3/5),
    ←ENNReal.ofReal_coe_nnreal,←ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.dist_eq,dist_eq_norm,Real.coe_toNNReal C hC]
  exact Hreal

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
