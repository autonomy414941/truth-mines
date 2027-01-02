/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualAxialHolderSourceCaps
import all TruthMines.Results.KerrDeSitterUniqueness.NativeActualCornerAxialValueBound
import all TruthMines.Results.KerrDeSitterUniqueness.NativeNormalizedAxialProduct
import all TruthMines.Results.KerrDeSitterUniqueness.NativeRelativeTwistCollar
import Mathlib.Tactic

/-! Theorem E on the actual corner chart, conditional only on a
common true twist kinetic-energy value bound. The original density
is normalized at its own corner, and the source terms are literal
ordinary flat moments and actual radial lifts. -/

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

private theorem densityMeridianSection22_point (z:E₂):
    radialPoint22 (densityMeridianSection4 z)=(|z 0|,|z 1|):=by
  have hL:‖radialProj22Left (densityMeridianSection4 z)‖^2=(z 0)^2:=by
    rw [radialProj22Left_norm_sq]
    simp [densityMeridianSection4]
  have hR:‖radialProj22Right (densityMeridianSection4 z)‖^2=(z 1)^2:=by
    rw [radialProj22Right_norm_sq]
    simp [densityMeridianSection4]
  change (‖radialProj22Left (densityMeridianSection4 z)‖,‖radialProj22Right (densityMeridianSection4 z)‖)=_
  apply Prod.ext
  · change ‖radialProj22Left (densityMeridianSection4 z)‖=|z 0|
    nlinarith [norm_nonneg (radialProj22Left (densityMeridianSection4 z)),abs_nonneg (z 0),sq_abs (z 0)]
  · change ‖radialProj22Right (densityMeridianSection4 z)‖=|z 1|
    nlinarith [norm_nonneg (radialProj22Right (densityMeridianSection4 z)),abs_nonneg (z 1),sq_abs (z 1)]

private theorem product_quotient_pair_bound {a b v w H M:ℝ}(hH:0<H)
    (ha:H⁻¹≤a)(_hM:0≤M)(hw:|w|≤M):
    |v-w|≤H*(|a*v-b*w|+M*|a-b|):=by
  have ha0:0<a:=(inv_pos.mpr hH).trans_le ha
  have h: a*|v-w|≤|a*v-b*w|+M*|a-b|:=by
    calc
      _=|a*(v-w)|:=by rw [abs_mul,abs_of_pos ha0]
      _=|(a*v-b*w)+(b-a)*w|:=by congr 1;ring
      _≤|a*v-b*w|+|(b-a)*w|:=abs_add_le _ _
      _≤_:=by rw [abs_mul,abs_sub_comm b a,mul_comm |a-b|];gcongr
  have H':H⁻¹*|v-w|≤|a*v-b*w|+M*|a-b|:=
    (mul_le_mul_of_nonneg_right ha (abs_nonneg _)).trans h
  have :=mul_le_mul_of_nonneg_left H' hH.le
  simpa only [←mul_assoc,mul_inv_cancel₀ hH.ne',one_mul] using this

theorem fixedSpin_corner_physical_axial_holder_of_twist_cap {Λ J A δ Tcap:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2)(hTcap:0≤Tcap)
    (hTwist:∀(S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→
      S.horizonAreaLeft≤A→S.horizonAreaRight≤A→∀p∈closedOrbitRect2,twistEnergy S T p≤Tcap):
    ∃R>0,∃H:ℝ≥0,∀(S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→
      S.horizonAreaLeft≤A→S.horizonAreaRight≤A→∀right north:Bool,
      HolderOnWith H (3/5:ℝ≥0) (fun z:E₂=>cornerPhysicalVLog S right north (z 0,z 1))
        (physicalDensityQuarterWindow R):=by
  obtain ⟨Rg,hRg,Ng,hNg,Hlog,HG⟩:=fixedSpin_corner_physical_logDensity_Morrey (A:=A) hΛ hJ hδ hδπ
  obtain ⟨Rh,hRh,M,hM,HH⟩:=fixedSpin_corner_physical_density_harnack (A:=A) hΛ hJ hδ hδπ
  obtain ⟨Rv,hRv,hRvδ,Kv,hKv,HV⟩:=fixedSpin_corner_physical_axial_value_bound (A:=A) hΛ hJ hδ hδπ
  let R:=min (Rg/2) (min Rh (min (Rv/2) (1/4)))
  have hR:0<R:=by dsimp[R];positivity
  have hRgR:R≤Rg/2:=min_le_left _ _
  have hRhR:R≤Rh:=(min_le_right _ _).trans (min_le_left _ _)
  have hRvR:R≤Rv/2:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hR4:R≤1/4:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let H:=euclideanNewtonHarnackConstant 4
  have hH:0<H:=euclideanNewtonHarnackConstant_pos 4
  let Cg:ℝ:=(2:ℝ)^(3/2:ℝ)*((H/2)^(3/2:ℝ)*M+
    (2*H*Tcap)^(3/2:ℝ)*(volume:Measure E₂).real (ball 0 R))
  let Ck:ℝ:=H^(5:ℝ)*Ng
  let Cf:ℝ:=(Kv*H)^(5:ℝ)*Ng
  obtain ⟨Hw,hHw,HW⟩:=doubleRadial4_smooth_poisson_holder (M:=H*Kv)
    (Ng:=Cg) (Nk:=Ck) (NF:=Cf) hR (by positivity)
    (by dsimp[Cg];positivity) (by dsimp[Ck];positivity) (by dsimp[Cf];positivity)
  let C:ℝ:=H*(Hw+Kv*H*(Hlog:ℝ))
  have hC:0≤C:=by dsimp[C];positivity
  refine ⟨R/32,by positivity,C.toNNReal,?_⟩
  intro S T hS hT hAl hAr right north
  let q:=cornerPhysicalDensityProfile S right north
  let v:=cornerPhysicalVLog S right north
  let Q:=cornerPhysicalDensityPotential S right north
  let A₀:=cornerPhysicalOrbit S right north
  let qflat:=q∘euclideanPlane
  have qs:=cornerPhysicalDensityProfile_smooth S right north
  have qe:=cornerPhysicalDensityProfile_even S right north
  have qfs:ContDiff ℝ ∞ qflat:=qs.comp euclideanPlane.contDiff
  obtain ⟨hq0,hcmp,hInt,hMo,hLog⟩:=HG S T hS hT hAl hAr right north
  obtain ⟨hDomain,V,hVm,hV0,hVmo,hVe,hHarnack⟩:=HH S T hS hT hAl hAr right north
  let D:=physicalDensityQuarterWindow (Rg/2)
  have hpos(y:E₂)(hy:y∈D):0<qflat y:=by
    have hy':y∈physicalDensityQuarterWindow Rg:=
      ⟨closedBall_subset_closedBall (by linarith) hy.1,hy.2⟩
    exact (div_pos hq0 hH).trans_le (hcmp y hy').1
  obtain ⟨G,hGm,hG0,hGe,hGmo⟩:=local_logGradient_momentFive qfs
    (physicalDensityQuarterWindow_measurable _) hpos hNg hInt hMo
  have hGF:FlatLpMomentBound G 5 Ng:=FlatLpMomentBound.of_nonnegative_lintegral
    (by norm_num) hNg hGm hG0 hGmo
  have hVF:FlatLpMomentBound V (3/2) M:=FlatLpMomentBound.of_nonnegative_lintegral
    (by norm_num) hM hVm hV0 hVmo
  let P₀:=doubleRadialFlatProjection 0 0
  let qL:=lift22 q
  let vL:=lift22 v
  let VL:=fun x:E₄=>Q (radialPoint22 x)
  let TL:=fun x:E₄=>twistEnergy S T (A₀ (radialPoint22 x))
  let l:ℝ:=(qflat 0)⁻¹
  have hl:0<l:=inv_pos.mpr hq0
  let qn:=fun x:E₄=>l*qL x
  let w:=fun x:E₄=>qn x*vL x
  let F:=fun x:E₄=>vL x•gradient qn x
  have hqLs:ContDiff ℝ ∞ qL:=lift22_smooth qs qe
  have hvLs:ContDiff ℝ ∞ vL:=lift22_smooth
    (cornerPhysicalVLog_smooth S right north) (cornerPhysicalVLog_even S right north)
  have hqns:ContDiff ℝ ∞ qn:=contDiff_const.mul hqLs
  have hws:ContDiff ℝ ∞ w:=hqns.mul hvLs
  have hFs:ContDiff ℝ ∞ F:=hvLs.smul (euclidean_nativeGradient_smooth hqns)
  obtain ⟨h,hs,he,hfac,hEq⟩:=cornerPhysical_axialProduct_lift22 S T right north
  let k:=fun x:E₄=> -l*(P₀ x 1)*h (radialPoint22 x)
  let g:=fun x:E₄=> -qn x*VL x/2-2*qn x*TL x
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
  have hPx(x:E₄):euclideanPlane (P₀ x)=radialPoint22 x:=by
    rw [show P₀ x=doubleRadialFlatProjection 0 0 x from rfl,doubleRadialFlatProjection22_eq,microscopicEuclidean_plane]
  have hqL(x:E₄):qL x=qflat (P₀ x):=by
    change q (radialPoint22 x)=q (euclideanPlane (P₀ x))
    rw [hPx]
  have hPD(x:E₄)(hx:x∈closedBall (0:E₄) R):P₀ x∈D:=by
    refine ⟨?_,doubleRadialFlatProjection22_nonneg x 0,doubleRadialFlatProjection22_nonneg x 1⟩
    rw [mem_closedBall,dist_zero_right,doubleRadialFlatProjection22_norm]
    exact (by simpa [mem_closedBall,dist_zero_right] using hx : ‖x‖≤R).trans hRgR
  have hbig(x:E₄)(hx:x∈closedBall (0:E₄) R):
      densityMeridianSection6 (P₀ x)∈ball (0:Euclidean 6) (4*Rh):=by
    rw [mem_ball_zero_iff,densityMeridianSection6_norm,doubleRadialFlatProjection22_norm]
    have H0:‖x‖≤R:=by simpa only [mem_closedBall,dist_zero_right] using hx
    linarith
  have hRad(x:E₄):
      radialPoint6 (densityMeridianSection6 (P₀ x))=radialPoint22 x:=by
    rw [densityMeridianSection6_radialPoint,abs_of_nonneg (doubleRadialFlatProjection22_nonneg x 0),
      abs_of_nonneg (doubleRadialFlatProjection22_nonneg x 1)]
    exact hPx x
  have hVeq(x:E₄)(hx:x∈closedBall (0:E₄) R):VL x=V (P₀ x):=by
    have H0:=hVe (hbig x hx)
    change V (doubleRadialFlatProjection 1 1 (densityMeridianSection6 (P₀ x)))=
      Q (radialPoint6 (densityMeridianSection6 (P₀ x))) at H0
    rw [densityMeridianSection6_projection _ (doubleRadialFlatProjection22_nonneg x 0)
      (doubleRadialFlatProjection22_nonneg x 1),hRad x] at H0
    exact H0.symm
  have hdom(x:E₄)(hx:x∈closedBall (0:E₄) R):
      (radialPoint22 x).1≤S.μ*Real.pi∧(radialPoint22 x).2≤1/4∧
        A₀ (radialPoint22 x)∈closedOrbitRect2:=by
    have hd:=hDomain (hbig x hx)
    have hA:(radialPoint22 x).1<S.μ*Real.pi:=by rw [←hRad x];exact hd.1
    have hB':(radialPoint22 x).2≤R:=by
      rw [←hPx x,euclideanPlane_apply]
      exact ((le_abs_self _).trans (microscopic_coordinate_abs_le (P₀ x) 1)).trans (by
        rw [doubleRadialFlatProjection22_norm];simpa only [mem_closedBall,dist_zero_right] using hx)
    have hp0:0≤(radialPoint22 x).1:=norm_nonneg _
    have hp1:0≤(radialPoint22 x).2:=norm_nonneg _
    have hCol:=cornerPhysicalOrbit_mem_collar S right north (δ:=1/4) (by norm_num)
      (by linarith [Real.pi_gt_three]) hp0 hA.le hp1 (hB'.trans hR4)
    refine ⟨hA.le,hB'.trans hR4,?_⟩
    exact relativeAxisCollar_closed north (by norm_num) (by linarith [Real.pi_gt_three]) hCol
  have hqB(x:E₄)(hx:x∈closedBall (0:E₄) R):H⁻¹≤qn x∧qn x≤H:=by
    have hyD:=hPD x hx
    have hyR:P₀ x∈physicalDensityQuarterWindow Rg:=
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
  have hvB(x:E₄)(hx:x∈closedBall (0:E₄) R):|vL x|≤Kv:=by
    have hpv:P₀ x∈physicalDensityQuarterWindow (Rv/2):=by
      refine ⟨?_,doubleRadialFlatProjection22_nonneg x 0,doubleRadialFlatProjection22_nonneg x 1⟩
      rw [mem_closedBall,dist_zero_right,doubleRadialFlatProjection22_norm]
      exact (by simpa [mem_closedBall,dist_zero_right] using hx : ‖x‖≤R).trans hRvR
    have H0:=HV S T hS hT hAl hAr right north (P₀ x) hpv
    change |v (radialPoint22 x)|≤Kv
    rw [←hPx x,euclideanPlane_apply]
    exact H0
  have hqpos(x:E₄)(hx:x∈closedBall (0:E₄) R):0<qn x:=
    (inv_pos.mpr hH).trans_le (hqB x hx).1
  have hFgrad(x:E₄)(hx:x∈closedBall (0:E₄) R):
      ‖gradient qn x‖≤H*G (P₀ x):=by
    rw [euclidean_normalizedGradient_norm hqLs hl.le,lift22_fderiv_norm qs qe x,
      hGe (hPD x hx)]
    change l*‖fderiv ℝ qflat (P₀ x)‖≤H*‖fderiv ℝ (fun y=>Real.log (qflat y)) (P₀ x)‖
    rw [euclidean_logGradient_norm qfs _ (hpos _ (hPD x hx))]
    calc
      _=(l*qflat (P₀ x))*(‖fderiv ℝ qflat (P₀ x)‖/qflat (P₀ x)):=by
        field_simp [(hpos _ (hPD x hx)).ne']
      _≤H*(‖fderiv ℝ qflat (P₀ x)‖/qflat (P₀ x)):=
        mul_le_mul_of_nonneg_right (by rw [←hqL];exact (hqB x hx).2)
          (div_nonneg (norm_nonneg _) (hpos _ (hPD x hx)).le)
  have hKgrad(x:E₄)(hx:x∈closedBall (0:E₄) R):|k x|≤H*G (P₀ x):=by
    have hc1:(P₀ x) 1=(radialPoint22 x).2:=congrArg Prod.snd (hPx x)
    have hpp:partialDeriv 1 qflat (P₀ x)=orbD 1 q (radialPoint22 x):=by
      rw [plane_partial (qs.differentiable (by simp) _),hPx x]
    have hpart:|partialDeriv 1 qflat (P₀ x)|≤‖fderiv ℝ qflat (P₀ x)‖:=by
      rw [←Real.norm_eq_abs,partialDeriv]
      exact ((fderiv ℝ qflat (P₀ x)).le_opNorm (stdBasis 1)).trans_eq (by rw [norm_stdBasis,mul_one])
    change |-l*(P₀ x) 1*h (radialPoint22 x)|≤_
    rw [mul_assoc,hc1,←hfac,←hpp,abs_mul,abs_neg,abs_of_pos hl]
    have Dg:=hFgrad x hx
    rw [euclidean_normalizedGradient_norm hqLs hl.le,lift22_fderiv_norm qs qe x] at Dg
    exact (mul_le_mul_of_nonneg_left hpart hl.le).trans Dg
  have hgC:Continuous g:=by
    have hTc:Continuous TL:=by
      unfold TL
      rw [show twistEnergy S T=fun p=>(compactnessTwistX S T p)^2+(compactnessTwistY S T p)^2 from
        funext (compactness_twist_energy S T)]
      exact (((compactnessTwistX_smooth S T).continuous.pow 2).add
        ((compactnessTwistY_smooth S T).continuous.pow 2)).comp
        ((cornerPhysicalOrbit_smooth S right north).continuous.comp radialPoint22_continuous)
    have hVL:Continuous VL:=(cornerPhysicalDensityPotential_smooth S right north).continuous.comp radialPoint22_continuous
    exact ((hqns.continuous.neg.mul hVL).div_const _).sub ((continuous_const.mul hqns.continuous).mul hTc)
  have hkM:Measurable k:=
    (measurable_const.mul ((EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).continuous.measurable.comp
      (doubleRadialFlatProjection_measurable 0 0))).mul (hs.continuous.measurable.comp radialPoint22_continuous.measurable)
  have hradius:∀ᵐ x ∂(volume:Measure E₄),(P₀ x) 1≠0:=doubleRadialFlatProjection22_normal_ae_ne_zero
  have hKAE:∀ᵐ x ∂(volume:Measure E₄).restrict (ball 0 R),
      k x/(P₀ x 1)=-l*h (radialPoint22 x):=by
    filter_upwards [ae_restrict_of_ae hradius] with x hx
    unfold k
    field_simp [hx]
  have hKi:IntegrableOn (fun x=>k x/(P₀ x 1)) (ball 0 R):=by
    have H0:IntegrableOn (fun x=> -l*h (radialPoint22 x)) (ball (0:E₄) R):=
      ((continuous_const.mul (hs.continuous.comp radialPoint22_continuous)).continuousOn.integrableOn_compact
        (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
    exact H0.congr (show (fun x=> -l*h (radialPoint22 x)) =ᵐ[volume.restrict (ball 0 R)]
      (fun x=>k x/(P₀ x 1)) from Filter.EventuallyEq.symm hKAE)
  have hgI:IntegrableOn g (ball 0 R):=
    (hgC.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hFI:IntegrableOn F (ball 0 R):=
    (hFs.continuous.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hPDE:∀ᵐ x ∂(volume:Measure E₄).restrict (ball 0 (R/2)),
      Δ w x=g x+k x/(P₀ x 1)+coordDiv F x:=by
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_mono (Measure.restrict_mono (ball_subset_ball (by linarith:R/2≤R)) le_rfl) hKAE] with x hx hkx
    have hxC:x∈closedBall (0:E₄) R:=closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hx)
    have hd:=hdom x hxC
    have E:w=l•(fun z=>qL z*vL z):=by funext z;change (l*qL z)*vL z=l*(qL z*vL z);ring
    have eq0:=hEq x hd.1 hd.2.1
    change Δ (fun z=>qL z*vL z) x=conductivityDiv vL qL x-qL x*VL x/2-2*qL x*TL x-h (radialPoint22 x) at eq0
    rw [E,InnerProductSpace.laplacian_smul _ ((hqLs.mul hvLs).contDiffAt.of_le (by simp)),
      hkx,show coordDiv F x=conductivityDiv vL qn x from coordDiv_scalar_gradient hqns hvLs x]
    change l*Δ (fun z=>qL z*vL z) x=g x+(-l*h (radialPoint22 x))+conductivityDiv vL (fun z=>l*qL z) x
    rw [eq0,conductivityDiv_normalized_second l hqLs hvLs]
    dsimp[g,qn];ring
  have hGdom:∀ᵐ x ∂(volume:Measure E₄).restrict (ball 0 R),|g x|≤|gbar (P₀ x)|:=by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have hxC:=ball_subset_closedBall hx
    have hVL:0≤VL x:=by rw [hVeq x hxC];exact hV0 _
    have hTL0:0≤TL x:=by unfold TL twistEnergy conformalDot;simp only [←sq];positivity
    have hTL:TL x≤Tcap:=hTwist S T hS hT hAl hAr _ (hdom x hxC).2.2
    have hPball:P₀ x∈ball (0:E₂) R:=by
      rw [mem_ball_zero_iff,doubleRadialFlatProjection22_norm];exact mem_ball_zero_iff.mp hx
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
  have hKdom:∀ᵐ x ∂(volume:Measure E₄).restrict (ball 0 R),|k x|≤|kbar (P₀ x)|:=by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact (hKgrad x (ball_subset_closedBall hx)).trans (le_abs_self _)
  have hFdom:∀ᵐ x ∂(volume:Measure E₄).restrict (ball 0 R),‖F x‖≤|Fbar (P₀ x)|:=by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have hxC:=ball_subset_closedBall hx
    change ‖vL x•gradient qn x‖≤|(Kv*H)*G (P₀ x)|
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (mul_nonneg hKv hH.le) (hG0 _))]
    calc
      _≤Kv*(H*G (P₀ x)):=mul_le_mul (hvB x hxC) (hFgrad x hxC) (norm_nonneg _) hKv
      _=(Kv*H)*G (P₀ x):=by ring
  have hWB(x:E₄)(hx:x∈ball 0 (R/2)):|w x|≤H*Kv:=by
    have hxC:x∈closedBall 0 R:=ball_subset_closedBall (ball_subset_ball (by linarith:R/2≤R) hx)
    change |qn x*vL x|≤_
    rw [abs_mul,abs_of_pos (hqpos x hxC)]
    exact mul_le_mul (hqB x hxC).2 (hvB x hxC) (abs_nonneg _) hH.le
  have hHold:=HW 0 w g k F hws.contDiffOn hFs.contDiffOn hWB hgC.measurable hkM hFs.continuous.measurable
    hgI hKi hFI hPDE gbar kbar Fbar hgbar hkbar hFbar hGdom hKdom hFdom
  have hsdata(z:E₂)(hz:z∈physicalDensityQuarterWindow (R/32)):
      radialPoint22 (densityMeridianSection4 z)=euclideanPlane z:=by
    rw [densityMeridianSection22_point,abs_of_nonneg hz.2.1,abs_of_nonneg hz.2.2,euclideanPlane_apply]
  have hsec(z:E₂)(hz:z∈physicalDensityQuarterWindow (R/32)):
      densityMeridianSection4 z∈ball (0:E₄) (R/16):=by
    rw [mem_ball_zero_iff,densityMeridianSection4_norm]
    exact (by simpa [mem_closedBall,dist_zero_right] using hz.1 : ‖z‖≤R/32).trans_lt (by linarith)
  have hsecC(z:E₂)(hz:z∈physicalDensityQuarterWindow (R/32)):
      densityMeridianSection4 z∈closedBall (0:E₄) R:=
    closedBall_subset_closedBall (by linarith:R/16≤R) (ball_subset_closedBall (hsec z hz))
  intro x hx y hy
  have Hwd:=hHold (densityMeridianSection4 x) (hsec x hx) (densityMeridianSection4 y) (hsec y hy)
  rw [←map_sub,densityMeridianSection4_norm] at Hwd
  have hxq:qflat x>0:=hpos x ⟨closedBall_subset_closedBall (by linarith) hx.1,hx.2⟩
  have hyq:qflat y>0:=hpos y ⟨closedBall_subset_closedBall (by linarith) hy.1,hy.2⟩
  have hxlog:x∈closedBall (0:E₂) (Rg/16):=closedBall_subset_closedBall (by linarith) hx.1
  have hylog:y∈closedBall (0:E₂) (Rg/16):=closedBall_subset_closedBall (by linarith) hy.1
  have Hld:=hLog.dist_le hxlog hylog
  rw [Real.dist_eq,dist_eq_norm] at Hld
  have haq:qn (densityMeridianSection4 x)=l*qflat x:=by
    change l*q (radialPoint22 (densityMeridianSection4 x))=_
    rw [hsdata x hx];rfl
  have hbq:qn (densityMeridianSection4 y)=l*qflat y:=by
    change l*q (radialPoint22 (densityMeridianSection4 y))=_
    rw [hsdata y hy];rfl
  have hlogeq:Real.log (qn (densityMeridianSection4 x))-Real.log (qn (densityMeridianSection4 y))=
      Real.log (qflat x)-Real.log (qflat y):=by
    rw [haq,hbq,Real.log_mul hl.ne' hxq.ne',Real.log_mul hl.ne' hyq.ne'];ring
  have Hqd:=positive_sub_le_log_sub (hqpos _ (hsecC x hx)) (hqpos _ (hsecC y hy))
    (hqB _ (hsecC x hx)).2 (hqB _ (hsecC y hy)).2
  rw [hlogeq] at Hqd
  have Hq:=Hqd.trans (mul_le_mul_of_nonneg_left Hld hH.le)
  have Hvd:=product_quotient_pair_bound (v:=vL (densityMeridianSection4 x))
    (w:=vL (densityMeridianSection4 y)) (b:=qn (densityMeridianSection4 y)) hH (hqB _ (hsecC x hx)).1 hKv (hvB _ (hsecC y hy))
  change |v (radialPoint22 (densityMeridianSection4 x))-v (radialPoint22 (densityMeridianSection4 y))|≤_ at Hvd
  rw [hsdata x hx,hsdata y hy,euclideanPlane_apply,euclideanPlane_apply] at Hvd
  have hα:((3/5:ℝ≥0):ℝ)=3/5:=by norm_num
  have Hwd' : |qn (densityMeridianSection4 x)*vL (densityMeridianSection4 x)-
      qn (densityMeridianSection4 y)*vL (densityMeridianSection4 y)|≤Hw*‖x-y‖^(3/5:ℝ):=Hwd
  have Hq' : |qn (densityMeridianSection4 x) - qn (densityMeridianSection4 y)|≤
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
