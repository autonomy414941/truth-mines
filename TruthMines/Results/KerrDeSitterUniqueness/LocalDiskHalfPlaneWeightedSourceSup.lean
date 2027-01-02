/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskHalfPlaneSourcePairings
public import TruthMines.Results.KerrDeSitterUniqueness.NativeMicroscopicStripSelection
import all TruthMines.Results.KerrDeSitterUniqueness.LocalDiskHalfPlaneCutoffIdentity
import Mathlib.Tactic

/-! # Local half-disk sup bound by unweighted Green cancellation

Actual bounded diameter data, weighted L1 field mass, and the
ordinary L4, L2 and L3/2 source moments imply a uniform bound
in the smaller collar. The inverse-height source is canceled by
the true Dirichlet Green kernel. No global or weighted elliptic
estimate is assumed.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff ENNReal Interval
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

private theorem flatBoundaryGreen_eq_weight {z:Plane}(hz:0<z 1)(t:ℝ):
    flatBoundaryGreen z t=microscopicCentreWeight (z 1) t (z 0)/Real.pi:=by
  unfold flatBoundaryGreen regularBoundaryGreen microscopicCentreWeight microscopicWeight
  simp only [zero_pow (by decide:2≠0),add_zero]
  have H:0<(t-z 0)^2+(z 1)^2:=by positivity
  have J:0<1+((z 0-t)/z 1)^2:=by positivity
  field_simp [hz.ne',H.ne',J.ne',Real.pi_ne_zero]
  ring

theorem flatBoundaryGreen_nonneg {z:Plane}(hz:0<z 1)(t:ℝ):
    0≤flatBoundaryGreen z t:=by
  rw [flatBoundaryGreen_eq_weight hz]
  exact div_nonneg (microscopicCentreWeight_nonneg hz _ _) Real.pi_pos.le

theorem flatBoundaryGreen_continuous {z:Plane}(hz:0<z 1):
    Continuous (flatBoundaryGreen z):=by
  rw [show flatBoundaryGreen z=(fun t=>microscopicCentreWeight (z 1) t (z 0)/Real.pi) from
    funext (flatBoundaryGreen_eq_weight hz)]
  exact ((microscopicCentreWeight_continuous (z 1)).comp (continuous_id.prodMk continuous_const)).div_const _

theorem flatBoundaryGreen_mass_le_one {R:ℝ}(hR:0<R){z:Plane}(hz:0<z 1):
    (∫t in Icc (-R) R,flatBoundaryGreen z t)≤1:=by
  simp_rw [flatBoundaryGreen_eq_weight hz]
  rw [integral_div]
  apply (div_le_one Real.pi_pos).mpr
  exact microscopicCentreWeight_integral_le hz (by linarith) (z 0)

private theorem halfPlaneWindow_boundary_bound {R B:ℝ}(hR:0<R)(hB:0≤B)
    {u:Plane→ℝ}(hu:Continuous u)
    (hb:∀t∈Icc (-R) R,|u (microscopicEuclidean (t,0))|≤B)
    {z:Plane}(hz:0<z 1):
    |∫t in -R..R,halfPlaneWindowCutoff R (microscopicEuclidean (t,0))*
          u (microscopicEuclidean (t,0))*flatBoundaryGreen z t|≤B:=by
  let f:ℝ→ℝ:=fun t=>halfPlaneWindowCutoff R (microscopicEuclidean (t,0))*
      u (microscopicEuclidean (t,0))*flatBoundaryGreen z t
  let p:=flatBoundaryGreen z
  let D:=Icc (-R) R
  have hline:Continuous (fun t:ℝ=>microscopicEuclidean (t,0)):=
    microscopicEuclidean_smooth.continuous.comp (continuous_id.prodMk continuous_const)
  have hf:Continuous f:=(((halfPlaneWindowCutoff_smooth R).continuous.comp hline).mul
    (hu.comp hline)).mul (flatBoundaryGreen_continuous hz)
  have hi:IntegrableOn f D:=hf.continuousOn.integrableOn_compact isCompact_Icc
  have hp:IntegrableOn p D:=(flatBoundaryGreen_continuous hz).continuousOn.integrableOn_compact isCompact_Icc
  change |∫t in -R..R,f t|≤B
  rw [intervalIntegral.integral_of_le (by linarith:-R≤R),←integral_Icc_eq_integral_Ioc]
  calc
    _≤∫t in D,|f t|:=by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ:=volume.restrict D) f
    _≤∫t in D,B*p t:=by
      apply setIntegral_mono_on hi.abs (hp.const_mul _) measurableSet_Icc
      intro t ht
      obtain ⟨h0,h1⟩:=halfPlaneWindowCutoff_range R (microscopicEuclidean (t,0))
      unfold f p
      rw [abs_mul,abs_mul,abs_of_nonneg h0,abs_of_nonneg (flatBoundaryGreen_nonneg hz t)]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans (by simpa using hb t ht))
        (flatBoundaryGreen_nonneg hz t)
    _=B*(∫t in D,p t):=integral_const_mul _ _
    _≤B*1:=mul_le_mul_of_nonneg_left (flatBoundaryGreen_mass_le_one hR hz) hB
    _=B:=mul_one _

private theorem window_source_bound {R N4 N2 N15:ℝ}(hR:0<R)
    (_h4:0≤N4)(_h2:0≤N2)(_h15:0≤N15)
    {u:Plane→ℝ}(hu:ContDiff ℝ ∞ u)
    (F H K:Plane→ℝ)
    (hF:MemLp F (ENNReal.ofReal 4) (volume.restrict (flatUpperHalfDisk R)))
    (hH:MemLp H (ENNReal.ofReal 2) (volume.restrict (flatUpperHalfDisk R)))
    (hK:MemLp K (ENNReal.ofReal (3/2)) (volume.restrict (flatUpperHalfDisk R)))
    (hFm:(∫y in flatUpperHalfDisk R,|F y|^(4:ℝ))≤N4)
    (hHm:(∫y in flatUpperHalfDisk R,|H y|^(2:ℝ))≤N2)
    (hKm:(∫y in flatUpperHalfDisk R,|K y|^(3/2:ℝ))≤N15)
    (he:∀y∈flatUpperHalfDisk R,Laplacian.laplacian u y=F y/y 1+H y+K y)
    {z:Plane}(hz:z∈flatUpperHalfDisk R):
    |∫y in flatUpperHalfDisk R,halfPlaneWindowCutoff R y*flatHalfPlaneGreen z y*Laplacian.laplacian u y|≤
      (halfPlaneHeightMoment R (4/3))^(1/(4/3):ℝ)*N4^(1/4:ℝ)+
      (halfPlaneLogMoment R 2)^(1/2:ℝ)*N2^(1/2:ℝ)+
      (halfPlaneLogMoment R 3)^(1/3:ℝ)*N15^(1/(3/2):ℝ):=by
  let D:=flatUpperHalfDisk R
  let χ:=halfPlaneWindowCutoff R
  let G:=flatHalfPlaneGreen z
  let g:=flatHalfPlaneHeightKernel z
  have hm:MeasurableSet D:=flatUpperHalfDisk_measurable R
  have hp4:(4:ℝ).HolderConjugate (4/3):=Real.holderConjugate_iff.mpr (by norm_num)
  have hp2:(2:ℝ).HolderConjugate 2:=Real.holderConjugate_iff.mpr (by norm_num)
  have hp15:(3/2:ℝ).HolderConjugate 3:=Real.holderConjugate_iff.mpr (by norm_num)
  obtain ⟨iF,bF⟩:=flatHalfPlaneHeight_holder hR hp4 (by norm_num) hz hF
  obtain ⟨iH,bH⟩:=flatHalfPlaneGreen_holder hR hp2 hz hH
  obtain ⟨iK,bK⟩:=flatHalfPlaneGreen_holder hR hp15 hz hK
  let A:Plane→ℝ:=fun y=>g y*|F y|
  let B:Plane→ℝ:=fun y=>G y*|H y|
  let C:Plane→ℝ:=fun y=>G y*|K y|
  have hiA:IntegrableOn A D:=iF
  have hiB:IntegrableOn B D:=iH
  have hiC:IntegrableOn C D:=iK
  let U:Plane→ℝ:=fun y=>χ y*G y*Laplacian.laplacian u y
  have hiU:IntegrableOn U D:=by
    have hi:=flatHalfPlaneGreen_mul_continuous_integrableOn hR hz
      ((halfPlaneWindowCutoff_smooth R).continuous.mul (laplacian_continuous hu))
    refine hi.congr ?_
    filter_upwards with y
    change G y*(χ y*Laplacian.laplacian u y)=_
    unfold U
    ring
  have hb(y:Plane)(hy:y∈D):|U y|≤A y+B y+C y:=by
    obtain ⟨h0,h1⟩:=halfPlaneWindowCutoff_range R y
    have hG:0≤G y:=(flatHalfPlaneGreen_height_bound hz.2.le hy.2.le).1
    unfold U
    rw [abs_mul,abs_mul,abs_of_nonneg h0,abs_of_nonneg hG,he y hy]
    calc
      _≤G y*|F y/y 1+H y+K y|:=
        mul_le_mul_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_right h1 hG) (abs_nonneg _)
      _≤G y*(|F y/y 1|+|H y|+|K y|):=
        mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)) hG
      _=A y+B y+C y:=by
        unfold A B C g flatHalfPlaneHeightKernel
        rw [abs_div,abs_of_pos (show 0<y 1 from hy.2)]
        ring
  have hiAB:IntegrableOn (fun y=>A y+B y) D:=hiA.add hiB
  have hA:(∫y in D,A y)≤(halfPlaneHeightMoment R (4/3))^(1/(4/3):ℝ)*N4^(1/4:ℝ):=
    bF.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (integral_nonneg fun y=>Real.rpow_nonneg (abs_nonneg _) _) hFm (by norm_num))
      (Real.rpow_nonneg (halfPlaneHeightMoment_nonneg hR (by norm_num) (by norm_num)) _))
  have hB':(∫y in D,B y)≤(halfPlaneLogMoment R 2)^(1/2:ℝ)*N2^(1/2:ℝ):=
    bH.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (integral_nonneg fun y=>Real.rpow_nonneg (abs_nonneg _) _) hHm (by norm_num))
      (Real.rpow_nonneg (halfPlaneLogMoment_nonneg hR (by norm_num)) _))
  have hC:(∫y in D,C y)≤(halfPlaneLogMoment R 3)^(1/3:ℝ)*N15^(1/(3/2):ℝ):=
    bK.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (integral_nonneg fun y=>Real.rpow_nonneg (abs_nonneg _) _) hKm (by norm_num))
      (Real.rpow_nonneg (halfPlaneLogMoment_nonneg hR (by norm_num)) _))
  change |∫y in D,U y|≤_
  calc
    _≤∫y in D,|U y|:=by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ:=volume.restrict D) U
    _≤∫y in D,A y+B y+C y:=setIntegral_mono_on hiU.abs (hiAB.add hiC) hm hb
    _=(∫y in D,A y)+(∫y in D,B y)+(∫y in D,C y):=by
      rw [integral_add hiAB hiC,integral_add hiA hiB]
    _≤_:=add_le_add (add_le_add hA hB') hC

/-- The actual local bound needed in the two-dimensional collar.
Only the stated unweighted source moments and weighted field mass
enter its constant. All data are on a fixed local disk. -/
theorem halfDisk_weighted_source_sup {R B M N4 N2 N15:ℝ}
    (hR:0<R)(hB:0≤B)(hM:0≤M)(h4:0≤N4)(h2:0≤N2)(h15:0≤N15):
    ∃C≥0,∀(u F H K:Plane→ℝ),
      ContDiffOn ℝ ∞ u (ball 0 (2*R)) →
      (∀t∈Icc (-R) R,|u (microscopicEuclidean (t,0))|≤B) →
      (∫y in flatUpperHalfDisk R,y 1*|u y|)≤M →
      MemLp F (ENNReal.ofReal 4) (volume.restrict (flatUpperHalfDisk R)) →
      MemLp H (ENNReal.ofReal 2) (volume.restrict (flatUpperHalfDisk R)) →
      MemLp K (ENNReal.ofReal (3/2)) (volume.restrict (flatUpperHalfDisk R)) →
      (∫y in flatUpperHalfDisk R,|F y|^(4:ℝ))≤N4 →
      (∫y in flatUpperHalfDisk R,|H y|^(2:ℝ))≤N2 →
      (∫y in flatUpperHalfDisk R,|K y|^(3/2:ℝ))≤N15 →
      (∀y∈flatUpperHalfDisk R,Laplacian.laplacian u y=F y/y 1+H y+K y) →
      ∀z∈ball 0 (R/8),0≤z 1→|u z|≤C:=by
  obtain ⟨A,hA,hComm⟩:=halfPlaneWindowCommutator_bound hR
  let P:ℝ:=(halfPlaneHeightMoment R (4/3))^(1/(4/3):ℝ)*N4^(1/4:ℝ)+
    (halfPlaneLogMoment R 2)^(1/2:ℝ)*N2^(1/2:ℝ)+
    (halfPlaneLogMoment R 3)^(1/3:ℝ)*N15^(1/(3/2):ℝ)
  have hP:0≤P:=by
    unfold P
    have h1:=halfPlaneHeightMoment_nonneg hR (q:=4/3) (by norm_num) (by norm_num)
    have h2':=halfPlaneLogMoment_nonneg hR (q:=2) (by norm_num)
    have h3':=halfPlaneLogMoment_nonneg hR (q:=3) (by norm_num)
    positivity
  refine ⟨B+P+A*M,by positivity,?_⟩
  intro u F H K hu hb hm hF hH hK hFm hHm hKm he z hz hz0
  obtain ⟨v,hv,hvu,hvl⟩:=exists_smooth_disk_extension hR (show R<2*R by linarith) hu
  have hzR:z∈closedBall 0 R:=mem_closedBall.mpr ((mem_ball.mp hz).le.trans (by linarith))
  rw [←hvu hzR]
  have hvb(t:ℝ)(ht:t∈Icc (-R) R):|v (microscopicEuclidean (t,0))|≤B:=by
    have hn:‖microscopicEuclidean (t,0)‖=|t|:=by
      apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
      rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,sq_abs]
      change t^2+(0:ℝ)^2=t^2
      ring
    have hh:microscopicEuclidean (t,0)∈closedBall (0:Plane) R:=by
      rw [mem_closedBall,dist_zero_right,hn]
      exact abs_le.mpr ht
    rw [hvu hh]
    exact hb t ht
  have hvm:(∫y in flatUpperHalfDisk R,y 1*|v y|)≤M:=by
    convert hm using 1
    apply setIntegral_congr_fun (flatUpperHalfDisk_measurable R)
    intro y hy
    change y 1*|v y|=y 1*|u y|
    rw [hvu (ball_subset_closedBall hy.1)]
  have hve(y:Plane)(hy:y∈flatUpperHalfDisk R):
      Laplacian.laplacian v y=F y/y 1+H y+K y:=by rw [hvl hy.1,he y hy]
  by_cases hzpos:0<z 1
  · have hzD:z∈flatUpperHalfDisk (R/8):=⟨hz,hzpos⟩
    have hzD':z∈flatUpperHalfDisk R:=⟨mem_ball.mpr ((mem_ball.mp hz).trans (by linarith)),hzpos⟩
    have hs:=window_source_bound hR h4 h2 h15 hv F H K hF hH hK hFm hHm hKm hve hzD'
    have ht:=halfPlaneWindow_boundary_bound hR hB hv.continuous hvb hzpos
    let D:=flatUpperHalfDisk R
    let c:=halfPlaneWindowCommutator R z
    have hc:Continuous c:=by
      obtain ⟨hGL,hGD⟩:=windowCutoff_higher_smooth_product hR hzD
      unfold c halfPlaneWindowCommutator
      exact hGL.add (continuous_const.mul ((hGD 0).2.continuous.add (hGD 1).2.continuous))
    have hi:IntegrableOn (fun y=>v y*c y) D:=
      ((hv.continuous.mul hc).continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
        (fun _ hy=>ball_subset_closedBall hy.1)
    have hwi:IntegrableOn (fun y=>y 1*|v y|) D:=
      (((PiLp.continuous_apply 2 _ (1:Fin 2)).mul hv.continuous.abs).continuousOn.integrableOn_compact
        (isCompact_closedBall _ _)).mono_set (fun _ hy=>ball_subset_closedBall hy.1)
    have hbC:|∫y in D,v y*c y|≤A*M:=by
      calc
        _≤∫y in D,|v y*c y|:=by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (μ:=volume.restrict D) (fun y=>v y*c y)
        _≤∫y in D,A*(y 1*|v y|):=by
          apply setIntegral_mono_on hi.abs (hwi.const_mul _) (flatUpperHalfDisk_measurable R)
          intro y hy
          rw [abs_mul]
          exact (mul_le_mul_of_nonneg_left (hComm z hzD y hy) (abs_nonneg _)).trans_eq (by ring)
        _=A*(∫y in D,y 1*|v y|):=integral_const_mul _ _
        _≤_:=mul_le_mul_of_nonneg_left hvm hA
    have Hrep:=halfPlaneWindowCutoff_identity hR hv hzD
    let X:ℝ:=(∫t in -R..R,halfPlaneWindowCutoff R (microscopicEuclidean (t,0))*v (microscopicEuclidean (t,0))*flatBoundaryGreen z t)
    let Y:ℝ:=(∫y in D,halfPlaneWindowCutoff R y*flatHalfPlaneGreen z y*Laplacian.laplacian v y)
    let Z:ℝ:=(∫y in D,v y*c y)
    have hXY:|X-Y|≤B+P:=by
      have J:=abs_sub_le X 0 Y
      simp only [sub_zero,zero_sub,abs_neg] at J
      exact J.trans (add_le_add ht hs)
    rw [Hrep]
    change |X-Y+Z|≤_
    exact (abs_add_le _ _).trans (add_le_add hXY hbC)
  · have hz1:z 1=0:=le_antisymm (le_of_not_gt hzpos) hz0
    have heq:microscopicEuclidean (z 0,0)=z:=by ext i;fin_cases i <;> simp [microscopicEuclidean,hz1]
    have H:|z 0|≤R:=by
      have H':|z 0|≤‖z‖:=by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z (0:Fin 2)
      exact H'.trans ((mem_ball_zero_iff.mp hz).le.trans (by linarith))
    rw [←heq]
    exact (hvb _ (abs_le.mp H)).trans (by nlinarith [hP,mul_nonneg hA hM] : B≤B+P+A*M)

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
