/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeAxialNormalizedSourceComparison
public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualAxialLiftL1
public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualRadialAxialUpperProduct
public import TruthMines.Results.KerrDeSitterUniqueness.NativeFlatLiftGradientGeometry
public import TruthMines.Results.KerrDeSitterUniqueness.NativePhysicalDensityGradientL5
import Mathlib.Tactic

/-! # Actual corner axial value bound from the local unweighted moments

The normalized density, potential witness, gradient extension, signed
product equations, bounded correction and lifted Haar L1 moment are
all the verified physical fields, on a common smaller radius.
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

private theorem corner22_meridian_section (z:E₂)(h0:0≤z 0)(h1:0≤z 1):
    ∃w:E₄,‖w‖=‖z‖∧radialPoint22 w=(z 0,z 1):=by
  let w:E₄:=WithLp.toLp 2 ![z 0,0,z 1,0]
  have hN:‖w‖^2=‖z‖^2:=by
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Fin.sum_univ_four,Fin.sum_univ_two]
    simp [w,Real.norm_eq_abs,sq_abs]
  have hL:‖radialProj22Left w‖^2=(z 0)^2:=by
    rw [radialProj22Left_norm_sq]
    simp [w]
  have hR:‖radialProj22Right w‖^2=(z 1)^2:=by
    rw [radialProj22Right_norm_sq]
    simp [w]
  refine ⟨w,by nlinarith [norm_nonneg w,norm_nonneg z],?_⟩
  apply Prod.ext
  · change ‖radialProj22Left w‖=z 0
    nlinarith [norm_nonneg (radialProj22Left w)]
  · change ‖radialProj22Right w‖=z 1
    nlinarith [norm_nonneg (radialProj22Right w)]

private theorem cornerPhysicalOrbit_mem_collar (S:Space)(right north:Bool){δ:ℝ}
    (_hδ:0<δ)(_hδπ:δ<Real.pi){p:OrbitPlane}(hx:0≤p.1)(hx':p.1≤S.μ*Real.pi)
    (hy:0≤p.2)(hy':p.2≤δ):
    cornerPhysicalOrbit S right north p∈relativeAxisCollar north δ:=by
  have H0:0≤p.1/S.μ:=div_nonneg hx S.μ_pos.le
  have H1:p.1/S.μ≤Real.pi:=(div_le_iff₀ S.μ_pos).2 (by simpa [mul_comm] using hx')
  rw [cornerPhysicalOrbit_coords]
  cases right <;> cases north <;>
    simp only [relativeAxisCollar,orbitRect,relativeAxisCollarLower,relativeAxisCollarUpper,
      Bool.false_eq_true,ite_false,ite_true] <;>
    constructor <;> constructor <;> linarith

theorem fixedSpin_corner_physical_axial_value_bound {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2):
    ∃R>0,R≤δ∧∃K≥0,∀(S:Space)(T:GlobalTwist S),
      S.Λ=Λ→T.J=J→S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
      ∀right north:Bool,∀z∈physicalDensityQuarterWindow (R/2),
      |cornerPhysicalVLog S right north (z 0,z 1)|≤K:=by
  obtain ⟨Rg,hRg,Ng,hNg,HG⟩:=fixedSpin_corner_physical_logDensity_L5 (A:=A) hΛ hJ hδ hδπ
  obtain ⟨Rh,hRh,M,hM,HH⟩:=fixedSpin_corner_physical_density_harnack (A:=A) hΛ hJ hδ hδπ
  obtain ⟨Rl,hRl,hRlcap,L3,hL3,L4,hL4,HL⟩:=fixedSpin_unitWindow_axial_lift_l1 (A:=A) hΛ hJ hδ hδπ
  obtain ⟨β,hβ,HB⟩:=fixedSpin_axialCorrection_collar_bound (A:=A) hΛ hJ hδ hδπ
  obtain ⟨C,hC,hker⟩:=doubleRadialFlatProjection_kernel_bounds 0 0
  obtain ⟨W,hW,hwei⟩:=doubleRadialFlatProjection_weightedNewton_second 0 0
  let H:=euclideanNewtonHarnackConstant 4
  have hH:0<H:=euclideanNewtonHarnackConstant_pos 4
  let Rmax:=min (Rg/2) (min Rh (min Rl δ))
  have hRmax:0<Rmax:=by dsimp[Rmax];positivity
  obtain ⟨R,hR,hRcap,K,hK,Habs⟩:=flatLift_axial_value_bound (p:=2) (i:=1) (a:=H⁻¹) (b:=H)
    (by norm_num) hC.le hW.le hM hNg (inv_pos.mpr hH) hH.le hβ hL4 hRmax
    (doubleRadialFlatProjection_measurable 0 0)
    (fun x=>doubleRadialFlatProjection22_nonneg x 1) hker hwei
  have hRgR:R≤Rg/2:=hRcap.trans (min_le_left _ _)
  have hRhR:R≤Rh:=hRcap.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hRlR:R≤Rl:=hRcap.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδR:R≤δ:=hRcap.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hRquarter:R≤1/4:=hRlR.trans hRlcap
  refine ⟨R,hR,hδR,K,hK,?_⟩
  intro S T hS hT hAl hAr right north z hz
  let q:=cornerPhysicalDensityProfile S right north
  let Q:=cornerPhysicalDensityPotential S right north
  let v:=cornerPhysicalVLog S right north
  let vp:=cornerPhysicalVPlus S T right north
  let qflat:=q∘euclideanPlane
  have qs:=cornerPhysicalDensityProfile_smooth S right north
  have qe:=cornerPhysicalDensityProfile_even S right north
  have qfs:ContDiff ℝ ∞ qflat:=qs.comp euclideanPlane.contDiff
  obtain ⟨hq0,hcmp,hInt,hMo⟩:=HG S T hS hT hAl hAr right north
  obtain ⟨hDomain,V,hVm,hV0,hVmo,hVe,hHarnack⟩:=HH S T hS hT hAl hAr right north
  let D:=physicalDensityQuarterWindow (Rg/2)
  have hpos(y:E₂)(hy:y∈D):0<qflat y:=by
    have hy':y∈physicalDensityQuarterWindow Rg:=
      ⟨closedBall_subset_closedBall (by linarith) hy.1,hy.2⟩
    exact (div_pos hq0 hH).trans_le (hcmp y hy').1
  obtain ⟨F,hFm,hF0,hFe,hFmo⟩:=local_logGradient_momentFive qfs
    (physicalDensityQuarterWindow_measurable _) hpos hNg hInt hMo
  let P:=doubleRadialFlatProjection 0 0
  let qL:=lift22 q
  let vL:=lift22 v
  let vpL:=lift22 vp
  let VL:=fun x:E₄=>Q (radialPoint22 x)
  let TL:=fun x:E₄=>twistEnergy S T (cornerPhysicalOrbit S right north (radialPoint22 x))
  let l:ℝ:=(qflat 0)⁻¹
  have hl:0<l:=inv_pos.mpr hq0
  let qn:=fun x:E₄=>l*qL x
  let U:=gradient qn
  have hqLs:ContDiff ℝ ∞ qL:=lift22_smooth qs qe
  have hvLs:ContDiff ℝ ∞ vL:=lift22_smooth
    (cornerPhysicalVLog_smooth S right north) (cornerPhysicalVLog_even S right north)
  have hvpLs:ContDiff ℝ ∞ vpL:=lift22_smooth
    (cornerPhysicalVPlus_smooth S T right north) (cornerPhysicalVPlus_even S T right north)
  obtain ⟨hp,hps,hpe,hpQ,hpEq⟩:=cornerPhysical_upperProduct_lift22 S T right north
  obtain ⟨hm,hms,hme,hmQ,hmEq⟩:=cornerPhysical_axialProduct_lift22 S T right north
  let Hplus:=hp∘radialPoint22
  let Hminus:=hm∘radialPoint22
  let g:=fun x:E₄=>qn x*VL x/2+l*(|Hplus x|+|Hminus x|)
  have hg:Continuous g:=by
    unfold g
    have hqn:Continuous qn:=(contDiff_const.mul hqLs).continuous
    exact ((hqn.mul ((cornerPhysicalDensityPotential_smooth S right north).continuous.comp
      radialPoint22_continuous)).div_const _).add
        (continuous_const.mul ((hps.continuous.comp radialPoint22_continuous).abs.add
          (hms.continuous.comp radialPoint22_continuous).abs))
  have hPx(x:E₄):euclideanPlane (P x)=radialPoint22 x:=by
    change euclideanPlane (doubleRadialFlatProjection 0 0 x)=radialPoint22 x
    rw [doubleRadialFlatProjection22_eq,microscopicEuclidean_plane]
  have hqL(x:E₄):qL x=qflat (P x):=by
    change q (radialPoint22 x)=q (euclideanPlane (P x))
    rw [hPx x]
  have hPD(x:E₄)(hx:x∈closedBall (0:E₄) R):P x∈D:=by
    refine ⟨?_,doubleRadialFlatProjection22_nonneg x 0,doubleRadialFlatProjection22_nonneg x 1⟩
    rw [mem_closedBall,dist_zero_right,doubleRadialFlatProjection22_norm]
    have H0:‖x‖≤R:=by simpa only [mem_closedBall,dist_zero_right] using hx
    exact H0.trans hRgR
  have hbig(x:E₄)(hx:x∈closedBall (0:E₄) R):
      densityMeridianSection6 (P x)∈ball (0:Euclidean 6) (4*Rh):=by
    rw [mem_ball_zero_iff,densityMeridianSection6_norm,doubleRadialFlatProjection22_norm]
    have H0:‖x‖≤R:=by simpa only [mem_closedBall,dist_zero_right] using hx
    linarith
  have hRad(x:E₄):
      radialPoint6 (densityMeridianSection6 (P x))=radialPoint22 x:=by
    rw [densityMeridianSection6_radialPoint,abs_of_nonneg (doubleRadialFlatProjection22_nonneg x 0),
      abs_of_nonneg (doubleRadialFlatProjection22_nonneg x 1)]
    exact hPx x
  have hVeq(x:E₄)(hx:x∈closedBall (0:E₄) R):VL x=V (P x):=by
    have H0:=hVe (hbig x hx)
    change V (doubleRadialFlatProjection 1 1 (densityMeridianSection6 (P x)))=
      Q (radialPoint6 (densityMeridianSection6 (P x))) at H0
    rw [densityMeridianSection6_projection _ (doubleRadialFlatProjection22_nonneg x 0)
      (doubleRadialFlatProjection22_nonneg x 1),hRad x] at H0
    exact H0.symm
  have hdom(x:E₄)(hx:x∈closedBall (0:E₄) R):
      (radialPoint22 x).1≤S.μ*Real.pi∧(radialPoint22 x).2≤1/4∧
      cornerPhysicalOrbit S right north (radialPoint22 x)∈relativeAxisCollar north δ:=by
    have hd:=hDomain (hbig x hx)
    have hA:(radialPoint22 x).1<S.μ*Real.pi:=by
      rw [←hRad x];exact hd.1
    have hB':(radialPoint22 x).2≤R:=by
      rw [←hPx x,euclideanPlane_apply]
      exact ((le_abs_self _).trans (microscopic_coordinate_abs_le (P x) 1)).trans (by
        rw [doubleRadialFlatProjection22_norm];simpa only [mem_closedBall,dist_zero_right] using hx)
    have hp0:0≤(radialPoint22 x).1:=norm_nonneg _
    have hp1:0≤(radialPoint22 x).2:=norm_nonneg _
    exact ⟨hA.le,hB'.trans hRquarter,
      cornerPhysicalOrbit_mem_collar S right north hδ (by linarith) hp0 hA.le hp1 (hB'.trans hδR)⟩
  have hqB(x:E₄)(hx:x∈closedBall (0:E₄) R):H⁻¹≤qn x∧qn x≤H:=by
    have hyD:=hPD x hx
    have hyR:P x∈physicalDensityQuarterWindow Rg:=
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
  have hcor(x:E₄)(hx:x∈closedBall (0:E₄) R):vL x≤vpL x∧vpL x≤vL x+β:=by
    have H0:=hdom x hx
    have Hd:=HB S T hS hT hAl hAr north (cornerPhysicalOrbit S right north (radialPoint22 x)) H0.2.2
    change v (radialPoint22 x)≤vp (radialPoint22 x)∧vp (radialPoint22 x)≤v (radialPoint22 x)+β
    rw [show vp (radialPoint22 x)=v (radialPoint22 x)+nativeAxialCorrection S T north
      (cornerPhysicalOrbit S right north (radialPoint22 x)) from
      cornerPhysicalVPlus_correction S T right north (by
        rw [abs_of_nonneg (show 0≤(radialPoint22 x).2 from norm_nonneg _)];exact H0.2.1)]
    constructor <;> linarith [Hd.1,Hd.2]
  have h0(x:E₄)(hx:x∈ball (0:E₄) R):0≤qL x∧0≤VL x∧0≤TL x:=by
    have hxC:=ball_subset_closedBall hx
    refine ⟨?_,?_,?_⟩
    · rw [hqL];exact (hpos (P x) (hPD x hxC)).le
    · rw [hVeq x hxC];exact hV0 _
    · unfold TL twistEnergy conformalDot
      simp only [←sq]
      positivity
  have Hprod:=normalized_axial_product_inequalities hl qL vL vpL VL TL Hplus Hminus hqLs hvLs hvpLs
    (ball (0:E₄) R) h0
    (fun x hx=>by
      have H0:=hdom x (ball_subset_closedBall hx)
      exact hpEq x H0.1 H0.2.1)
    (fun x hx=>by
      have H0:=hdom x (ball_subset_closedBall hx)
      exact hmEq x H0.1 H0.2.1)
  have Hcmp(x:E₄)(hx:x∈ball (0:E₄) R):
      ‖U x‖≤H*F (P x)∧
      (0<(P x) 1→g x≤H*V (P x)+2*H*((P x) 1)⁻¹*F (P x)):=by
    have hxC:=ball_subset_closedBall hx
    have hyD:=hPD x hxC
    have hpp:partialDeriv 1 qflat (P x)=orbD 1 q (radialPoint22 x):=by
      rw [plane_partial (qs.differentiable (by simp) _),hPx x]
    have hc1:(P x) 1=(radialPoint22 x).2:=congrArg Prod.snd (hPx x)
    have H0:=normalized_meridional_source_comparison (i:=1) hqLs qfs hl (hV0 (P x)) x (P x)
      (hpos (P x) hyD) (hqL x) (hqB x hxC).2 (lift22_fderiv_norm qs qe x)
      (hFe hyD) (show (P x) 1*Hplus x=partialDeriv 1 qflat (P x) by
        rw [hpp,hpQ,hc1];rfl)
      (show (P x) 1*Hminus x=partialDeriv 1 qflat (P x) by rw [hpp,hmQ,hc1];rfl)
    refine ⟨H0.1,?_⟩
    intro h
    dsimp[g,qn]
    rw [hVeq x hxC]
    exact H0.2 h
  have hae:∀ᵐ x:E₄ ∂volume,x∈ball (0:E₄) R→
      g x≤H*V (P x)+2*H*((P x) 1)⁻¹*F (P x):=by
    filter_upwards [doubleRadialFlatProjection22_normal_ae_ne_zero] with x hx
    intro hxB
    exact (Hcmp x hxB).2 (lt_of_le_of_ne (doubleRadialFlatProjection22_nonneg x 1) hx.symm)
  have Hval:=Habs V F hVm hFm hV0 hF0 hVmo hFmo 0 qn vL vpL g U
    Hprod.1 hvLs hvpLs Hprod.2.1 hg hqB hcor Hprod.2.2.2.1 Hprod.2.2.2.2
    (fun x hx=>(Hcmp x hx).1) Hprod.2.2.1 hae
    ((HL S T hS hT hAl hAr R ⟨hR,hRlR⟩).2 right north).2
  obtain ⟨w,hw,hwp⟩:=corner22_meridian_section z hz.2.1 hz.2.2
  have hwR:w∈closedBall (0:E₄) (R/2):=by
    rw [mem_closedBall,dist_zero_right,hw]
    simpa only [mem_closedBall,dist_zero_right] using hz.1
  have H0:=Hval w hwR
  change |v (radialPoint22 w)|≤K at H0
  rwa [hwp] at H0

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
