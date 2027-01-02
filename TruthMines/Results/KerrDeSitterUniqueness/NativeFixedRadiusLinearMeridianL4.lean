/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeAnnularSplitGradient
import all TruthMines.Results.KerrDeSitterUniqueness.NativeAnnularProjectedNewtonSplit
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticSignedRegularC1
import Mathlib.Tactic

/-! # Fixed-radius linear source absorption near an ordinary axis

There is no reciprocal coordinate in the source premise. A genuine
compact Newton source removes the prescribed scalar forcing. The
remaining linear equation is handled by the already proved
one-equation absorption, on actual fixed smaller balls. The
meridional section gives an ordinary flat fourth gradient moment.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric Function
open scoped ENNReal ContDiff Topology Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
open TruthMines.Results.KerrDeSitterUniqueness.NewtonFundamental
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift

namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

/-- The local fixed-radius linear split, with only explicit local
flat source moments and a local oscillation input. -/
theorem projected_fixed_radius_linear_gradient_bound {p:ℕ}(hp:0<p)
    {projection:Euclidean (p+2)→Euclidean 2}(hproj:Measurable projection)
    (hDist:∀x y,dist (projection x) (projection y)≤dist x y)
    {C M N B O Rcap:ℝ}(hC:0≤C)(hM:0≤M)(hN:0≤N)(hB:0≤B)(hO:0≤O)(hRcap:0<Rcap)
    (hker:HasFlatLiftKernelBounds projection p C):
    ∃R∈Ioc (0:ℝ) Rcap,R≤1/16 ∧ ∃A≥0,∃K≥0,∀(c:Euclidean (p+2)),
      let D:=ball (projection c) (4*R)
      ∀(V h:Euclidean 2→ℝ),Measurable V→Measurable h→
      (∀z,0≤V z)→(∀z,0≤h z)→
      (∃J≥0,∀z∈D,V z≤J)→
      ((∫⁻ z in D,ENNReal.ofReal (V z)^(3/2:ℝ))≤ENNReal.ofReal M)→
      ((∫⁻ z in D,ENNReal.ofReal (h z)^(5:ℝ))≤ENNReal.ofReal N)→
      ∀(u g:Euclidean (p+2)→ℝ),
      ContDiffOn ℝ ∞ u (ball c (4*R))→ContDiffOn ℝ ∞ g (ball c (4*R))→
      (∀x∈ball c (4*R),∀y∈ball c (4*R),|u x-u y|≤O)→
      (∀x∈ball c (4*R),|g x|≤V (projection x)+B)→
      (∀x∈ball c (4*R),|Δ u x-g x|≤h (projection x)*‖fderiv ℝ u x‖)→
      ∃G:Euclidean 2→ℝ,Measurable G ∧ (∀z,0≤G z) ∧
        flatPotentialMomentFive G≤ENNReal.ofReal K ∧
        ∀x∈ball c R,‖fderiv ℝ u x‖≤A+G (projection x):=by
  let R:=min Rcap (1/16)
  have hR:0<R:=lt_min hRcap (by norm_num)
  have hRcap':R≤Rcap:=min_le_left _ _
  have hR16:R≤1/16:=min_le_right _ _
  let r:=16*R
  let ρ:=4*R
  have hr:0<r:=by dsimp[r];positivity
  have hr1:r≤1:=by dsimp[r];linarith
  have hρ:0<ρ:=by dsimp[ρ];positivity
  have hρ1:ρ≤1:=by dsimp[ρ];linarith
  have hr4:r/4=4*R:=by dsimp[r];ring
  have hr8:r/8=2*R:=by dsimp[r];ring
  have hρ4:ρ/4=R:=by dsimp[ρ];ring
  let M':=(2:ℝ)^(3/2:ℝ)*(M+B^(3/2:ℝ)*Real.pi)
  have hM':0≤M':=by dsimp[M'];positivity
  obtain ⟨W,hW,L,hL,hMaj⟩:=flatNewton_majorants hr hM'
  have hS:0<euclideanSurfaceMass (p+2):=euclideanSurfaceMass_pos (by omega)
  let a:=valueConstant (p+2)*C
  let b:=(euclideanSurfaceMass (p+2))⁻¹*C
  have ha:0≤a:=mul_nonneg (abs_nonneg _) hC
  have hb:0≤b:=by dsimp[b];positivity
  let N':=max N (b^5*L)
  have hN':0≤N':=hN.trans (le_max_left _ _)
  let O':=(O+2*a*W)/ρ^(3/5:ℝ)
  have hO':0≤O':=by dsimp[O'];positivity
  obtain ⟨J,hJ,hAbs⟩:=euclidean_annular_split_gradient_bound hproj hC hN'
    (show 0≤(0:ℝ) by norm_num) hO'
    (fun x s F hF=>(hker x s F hF).2)
  refine ⟨R,⟨hR,hRcap'⟩,hR16,J*ρ^(-(2/5):ℝ),by positivity,b^5*L,by positivity,?_⟩
  intro c D V h hV hh hV0 hh0 hCap hMloc hNloc u g hu hg hOsc hsource hPDE
  let Vc:=D.indicator (fun z=>2*max (V z) B)
  let H:=D.indicator h
  have hVc:Measurable Vc:=(measurable_const.mul (hV.max measurable_const)).indicator measurableSet_ball
  have hH:Measurable H:=hh.indicator measurableSet_ball
  have hVc0:∀z,0≤Vc z:=fun z=>indicator_nonneg (fun y _=>mul_nonneg (by norm_num)
    ((hV0 y).trans (le_max_left _ _))) z
  have hH0:∀z,0≤H z:=fun z=>indicator_nonneg (fun y _=>hh0 y) z
  have hVb:∃K≥0,∀z,Vc z≤K:=by
    obtain ⟨K,hK,hCap⟩:=hCap
    refine ⟨2*max K B,by positivity,fun z=>?_⟩
    by_cases hz:z∈D
    · rw [show Vc z=2*max (V z) B from indicator_of_mem hz _]
      exact mul_le_mul_of_nonneg_left (max_le_max_right B (hCap z hz)) (by norm_num)
    · rw [show Vc z=0 from indicator_of_notMem hz _];positivity
  have hV3:flatPotentialMomentThreeHalves Vc≤ENNReal.ofReal M':=by
    have H0:=local_threeHalves_majorant hr hr1 hM hB (projection c) V hV hV0
      (by simpa only [hr4] using hMloc)
    simpa only [hr4] using H0
  have hH5:flatPotentialMomentFive H≤ENNReal.ofReal N:=by
    have H0:=local_five_indicator (c:=projection c) (r:=r) h (by simpa only [hr4] using hNloc)
    simpa only [hr4] using H0
  have hDmap:∀x∈ball c (4*R),projection x∈D:=fun x hx=>
    mem_ball.mpr ((hDist x c).trans_lt (mem_ball.mp hx))
  have hgComp:∀x∈ball c (r/4),|g x|≤Vc (projection x):=by
    intro x hx
    rw [hr4] at hx
    have hd:=hDmap x hx
    rw [show Vc (projection x)=2*max (V (projection x)) B from indicator_of_mem hd _]
    have H₁:=le_max_left (V (projection x)) B
    have H₂:=le_max_right (V (projection x)) B
    exact (hsource x hx).trans (by linarith only [H₁,H₂])
  obtain ⟨gExt,hExt,he,hfs,hfc,hfEq,hSupp,hfv⟩:=
    annularNewtonSource_properties hr c g (by rwa [hr4]) Vc hVc0 hgComp
  let χ:ContDiffBump c:=⟨r/8,3*r/16,by positivity,by linarith⟩
  let f:=fun x=>χ x*gExt x
  obtain ⟨hlog,hGm,hG0,hGConv,hG5⟩:=hMaj Vc hVc hVc0 hVb hV3
  have Hnew:=projected_annular_smooth_newton_bounds hp hr hproj hC hker Vc hVc hVc0 c f hfs hfc hSupp hfv
  let w₀:=euclideanConvolution f (gamma (p+2))
  let G:=fun z=>b*flatNewtonInverseMajorant r Vc z
  have hG:Measurable G:=hGm.const_mul b
  have hGpos:∀z,0≤G z:=fun z=>mul_nonneg hb (hG0 z)
  have hGM:flatPotentialMomentFive G≤ENNReal.ofReal (b^5*L):=flatPotentialMomentFive_scale hGm hb hL hG5
  have hw₀:ContDiff ℝ ∞ w₀:=Hnew.1
  have hΔ0:∀x∈ball c (2*R),Δ w₀ x=g x:=by
    intro x hx
    rw [←hr8] at hx
    exact (Hnew.2.1 x).trans (hfEq x hx)
  have h0B:∀x∈ball c (2*R),|w₀ x|≤a*W:=by
    intro x hx
    rw [←hr8] at hx
    have E:ENNReal.ofReal |w₀ x|≤ENNReal.ofReal a*ENNReal.ofReal W:=
      (Hnew.2.2.1 x hx).trans (mul_le_mul_of_nonneg_left (hlog _) bot_le)
    rw [←ENNReal.ofReal_mul ha] at E
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ha hW)).1 E
  have hD0:∀x∈ball c (2*R),‖fderiv ℝ w₀ x‖≤G (projection x):=by
    intro x hx
    rw [←hr8] at hx
    have E:=Hnew.2.2.2 x hx
    rw [hGConv,←ENNReal.ofReal_mul hb] at E
    exact (ENNReal.ofReal_le_ofReal_iff (hGpos _)).1 E
  let w₁:=u-w₀
  have hw₁:ContDiffOn ℝ ∞ w₁ (ball c (4*R)):=hu.sub hw₀.contDiffOn
  have hSub:ball c (2*R)⊆ball c (4*R):=ball_subset_ball (by linarith)
  have hDsum:∀z∈ball c (2*R),‖fderiv ℝ u z‖≤
      ‖fderiv ℝ w₁ z‖+‖fderiv ℝ w₀ z‖:=by
    intro z hz
    have E:fderiv ℝ w₁ z=fderiv ℝ u z-fderiv ℝ w₀ z:=fderiv_sub
      ((hu.contDiffAt (isOpen_ball.mem_nhds (hSub hz))).differentiableAt (by simp))
      (hw₀.differentiable (by simp) z)
    rw [E]
    exact norm_le_norm_sub_add _ _
  have hPDE1:∀z∈ball c (2*R),|Δ w₁ z|≤H (projection z)*
      (‖fderiv ℝ w₁ z‖+‖fderiv ℝ w₀ z‖):=by
    intro z hz
    have E:Δ w₁ z=Δ u z-g z:=by
      rw [show w₁=u-w₀ from rfl,
        (hu.contDiffAt (isOpen_ball.mem_nhds (hSub hz))).of_le (by simp) |>.laplacian_sub
          (hw₀.contDiffAt.of_le (by simp)),hΔ0 z hz]
    rw [E,show H (projection z)=h (projection z) from indicator_of_mem (hDmap z (hSub hz)) _]
    exact (hPDE z (hSub hz)).trans (mul_le_mul_of_nonneg_left (hDsum z hz) (hh0 _))
  have hosc1:∀x∈ball c (2*R),∀y∈ball c (2*R),|w₁ x-w₁ y|≤O+2*a*W:=by
    intro x hx y hy
    change |(u x-w₀ x)-(u y-w₀ y)|≤_
    have E:(u x-w₀ x)-(u y-w₀ y)=(u x-u y)-(w₀ x-w₀ y):=by ring
    rw [E]
    exact (abs_sub _ _).trans (by
      have H0:=hOsc x (hSub hx) y (hSub hy)
      have H1:|w₀ x-w₀ y|≤2*a*W:=(abs_sub _ _).trans (by linarith [h0B x hx,h0B y hy])
      linarith only [H0,H1])
  have hOeq:O'*ρ^(3/5:ℝ)=O+2*a*W:=by
    dsimp[O'];exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos hρ _).ne'
  refine ⟨G,hG,hGpos,hGM,?_⟩
  intro x hx
  have hBall:ball x (ρ/4)⊆ball c (2*R):=by
    intro y hy
    rw [hρ4] at hy
    exact mem_ball.mpr (by linarith [dist_triangle y x c,mem_ball.mp hy,mem_ball.mp hx])
  have Hx:=hAbs ρ hρ hρ1 x w₁ w₀ H G (hw₁.mono (hBall.trans hSub))
    (fun y hy z hz=>by rw [hOeq];exact hosc1 y (hBall hy) z (hBall hz))
    hH hG hH0 hGpos (hH5.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
    (hGM.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _)))
    (fun y hy=>hD0 y (hBall hy))
    (fun y hy=>by simpa only [zero_div,zero_add] using hPDE1 y (hBall hy))
  have hx2:x∈ball c (2*R):=ball_subset_ball (by linarith) hx
  exact (hDsum x hx2).trans (add_le_add Hx (hD0 x hx2))

/-- A true flat fourth moment on a measurable meridian, using the
actual projected gradient majorant. -/
theorem projected_section_gradient_fourth_moment {n:ℕ}
    {projection:Euclidean n→Euclidean 2} {R A N:ℝ}(hR:0<R)(hR1:R≤1)
    (hA:0≤A)(hN:0≤N)(c:Euclidean n)(u:Euclidean n→ℝ)
    (hu:ContDiffOn ℝ ∞ u (ball c R))(G:Euclidean 2→ℝ)(hG:Measurable G)(hG0:∀z,0≤G z)
    (hGM:flatPotentialMomentFive G≤ENNReal.ofReal N)
    (hGrad:∀x∈ball c R,‖fderiv ℝ u x‖≤A+G (projection x))
    (s:Euclidean 2→L[ℝ]Euclidean n)(hs:‖s‖≤1)
    (K:Set (Euclidean 2))(hKm:MeasurableSet K)(hK:K⊆ball (projection c) R)
    (hMap:MapsTo s K (ball c R))(hSec:∀z∈K,projection (s z)=z):
    IntegrableOn (fun z=>‖fderiv ℝ (u∘s) z‖^4) K ∧
    (∫ z in K,‖fderiv ℝ (u∘s) z‖^4)≤16*((A^4+1)*Real.pi+N):=by
  let v:=u∘s
  let U:=s ⁻¹' ball c R
  have hU:IsOpen U:=isOpen_ball.preimage s.continuous
  have hvc:ContDiffOn ℝ ∞ v U:=hu.comp s.contDiff.contDiffOn (fun _ h=>h)
  have hcont:ContinuousOn (fun z=>‖fderiv ℝ v z‖^4) K:=
    ((hvc.continuousOn_fderiv_of_isOpen hU (by simp)).norm.pow 4).mono hMap
  have hnorm:∀z∈K,‖fderiv ℝ v z‖≤A+G z:=by
    intro z hz
    have E:fderiv ℝ v z=(fderiv ℝ u (s z)).comp s:=by
      change fderiv ℝ (u∘s) z=_
      rw [fderiv_comp z ((hu.contDiffAt (isOpen_ball.mem_nhds (hMap hz))).differentiableAt (by simp))
        s.differentiableAt,s.fderiv]
    rw [E]
    have H:=hGrad (s z) (hMap hz)
    rw [hSec z hz] at H
    exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) hs)).trans H
  have hpoint:∀z∈K,‖fderiv ℝ v z‖^4≤16*(A^4+1+G z^5):=by
    intro z hz
    have E:‖fderiv ℝ v z‖^4≤(A+G z)^4:=pow_le_pow_left₀ (norm_nonneg _) (hnorm z hz) _
    have E1:(A+G z)^4≤16*(A^4+G z^4):=by
      rcases le_total A (G z) with H|H
      · have J:0≤A+G z:=add_nonneg hA (hG0 z)
        have H0:=pow_le_pow_left₀ J (show A+G z≤2*G z by linarith) 4
        nlinarith only [H0,pow_nonneg hA 4]
      · have J:0≤A+G z:=add_nonneg hA (hG0 z)
        have H0:=pow_le_pow_left₀ J (show A+G z≤2*A by linarith) 4
        nlinarith only [H0,pow_nonneg (hG0 z) 4]
    have E2:G z^4≤1+G z^5:=by
      by_cases H:G z≤1
      · have P:=pow_le_pow_left₀ (hG0 z) H 4
        norm_num at P
        linarith only [P,pow_nonneg (hG0 z) 5]
      · have P: G z^4*1≤G z^4*G z:=
          mul_le_mul_of_nonneg_left (le_of_not_ge H) (pow_nonneg (hG0 z) _)
        rw [mul_one,←pow_succ] at P
        norm_num at P
        linarith
    linarith only [E,E1,E2]
  have hVol:(volume:Measure (Euclidean 2)) K≤ENNReal.ofReal Real.pi:=by
    refine (measure_mono hK).trans ?_
    rw [InnerProductSpace.volume_ball_of_dim_even (k:=1)
      (show Module.finrank ℝ (Euclidean 2)=2*1 by simp)]
    simp only [Nat.factorial_one,Nat.cast_one,div_one,pow_one]
    rw [show Module.finrank ℝ (Euclidean 2)=2 by simp,←ENNReal.ofReal_pow hR.le,
      ←ENNReal.ofReal_mul (sq_nonneg R)]
    apply ENNReal.ofReal_le_ofReal
    have E:R^2≤1:=by nlinarith [mul_nonneg hR.le (sub_nonneg.mpr hR1)]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right E Real.pi_pos.le
  have hG5:Measurable (fun z=>ENNReal.ofReal (G z^5)):=(hG.pow_const _).ennreal_ofReal
  have hG5M:(∫⁻ z in K,ENNReal.ofReal (G z^5))≤ENNReal.ofReal N:=by
    refine (setLIntegral_le_lintegral _ _).trans ?_
    unfold flatPotentialMomentFive at hGM
    simp_rw [ENNReal.ofReal_pow (hG0 _)]
    simpa only [ENNReal.rpow_ofNat] using hGM
  let T:=16*((A^4+1)*Real.pi+N)
  have hT:0≤T:=by dsimp[T];positivity
  have hLi:(∫⁻ z in K,ENNReal.ofReal (‖fderiv ℝ v z‖^4))≤ENNReal.ofReal T:=by
    have E:(∫⁻ z in K,ENNReal.ofReal (‖fderiv ℝ v z‖^4))≤
      ∫⁻ z in K,ENNReal.ofReal (16*(A^4+1+G z^5)):=by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hKm] with z hz
      exact ENNReal.ofReal_le_ofReal (hpoint z hz)
    refine E.trans ?_
    have hAP:0≤A^4+1:=by positivity
    simp_rw [ENNReal.ofReal_mul (by norm_num : 0≤(16:ℝ)),ENNReal.ofReal_add hAP (pow_nonneg (hG0 _) _)]
    have hMeas:Measurable (fun z=>ENNReal.ofReal (A^4+1)+ENNReal.ofReal (G z^5)):=measurable_const.add hG5
    rw [lintegral_const_mul _ hMeas,lintegral_add_left
      (measurable_const:Measurable (fun _:Euclidean 2=>ENNReal.ofReal (A^4+1))),
      lintegral_const,Measure.restrict_apply_univ]
    have V:(ENNReal.ofReal (A^4+1))*(volume:Measure (Euclidean 2)) K≤
      ENNReal.ofReal ((A^4+1)*Real.pi):=by
      rw [ENNReal.ofReal_mul hAP]
      exact mul_le_mul_of_nonneg_left hVol bot_le
    refine (mul_le_mul_of_nonneg_left (add_le_add V hG5M) bot_le).trans_eq ?_
    rw [←ENNReal.ofReal_add (mul_nonneg hAP Real.pi_pos.le) hN,
      ←ENNReal.ofReal_mul (by norm_num : 0≤(16:ℝ))]
  have hInt:IntegrableOn (fun z=>‖fderiv ℝ v z‖^4) K:=
    ⟨hcont.aestronglyMeasurable hKm,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun _=>pow_nonneg (norm_nonneg _) _))).2
        (hLi.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hInt,?_⟩
  rw [←ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall
    (fun _=>pow_nonneg (norm_nonneg _) _))] at hLi
  exact (ENNReal.ofReal_le_ofReal_iff hT).1 hLi

/-- Actual normal-first E3 meridian on the ordinary axis. Only the
fixed local scalar forcing, linear drift, and oscillation premises
are used; no physical equation or uniform caps are discharged here. -/
theorem ordinaryAxis_fixed_radius_linear_meridian_fourth_bound
    {M N B O Rcap:ℝ}(hM:0≤M)(hN:0≤N)(hB:0≤B)(hO:0≤O)(hRcap:0<Rcap):
    ∃R∈Ioc (0:ℝ) Rcap, R≤1/16 ∧ ∃K≥0,
      let P:=radialSignedFlatProjection 0
      let D:=ball (0:Euclidean 2) (4*R)
      let D₀:=ball (0:Euclidean 2) R∩{z|0≤z 0}
      ∀(V h:Euclidean 2→ℝ),Measurable V→Measurable h→
      (∀z,0≤V z)→(∀z,0≤h z)→(∃J≥0,∀z∈D,V z≤J)→
      ((∫⁻ z in D,ENNReal.ofReal (V z)^(3/2:ℝ))≤ENNReal.ofReal M)→
      ((∫⁻ z in D,ENNReal.ofReal (h z)^(5:ℝ))≤ENNReal.ofReal N)→
      ∀(u g:E₃→ℝ),ContDiffOn ℝ ∞ u (ball 0 (4*R))→ContDiffOn ℝ ∞ g (ball 0 (4*R))→
      (∀x∈ball 0 (4*R),∀y∈ball 0 (4*R),|u x-u y|≤O)→
      (∀x∈ball 0 (4*R),|g x|≤V (P x)+B)→
      (∀x∈ball 0 (4*R),|Δ u x-g x|≤h (P x)*‖fderiv ℝ u x‖)→
      IntegrableOn (fun z=>‖fderiv ℝ (u∘staticRegularSection3) z‖^4) D₀ ∧
        (∫ z in D₀,‖fderiv ℝ (u∘staticRegularSection3) z‖^4)≤K:=by
  obtain ⟨C,hC,hker⟩:=radialSignedFlatProjection_kernel_bounds 0
  let P:=radialSignedFlatProjection 0
  have hP0:radialSignedFlatProjection 0 (0:E₃)=0:=norm_eq_zero.mp (by rw [radialSignedFlatProjection3_norm,norm_zero])
  obtain ⟨R,hR,hR16,A,hA,L,hL,H⟩:=projected_fixed_radius_linear_gradient_bound
    (p:=1) (by norm_num) (radialSignedFlatProjection_measurable 0)
    (radialSignedFlatProjection_dist_le 0) hC.le hM hN hB hO hRcap hker
  refine ⟨R,hR,hR16,16*((A^4+1)*Real.pi+L),by positivity,?_⟩
  intro P' D D₀ V h hV hh hV0 hh0 hVb hVM hHM u g hu hg hOsc hsource hPDE
  obtain ⟨G,hG,hG0,hGM,hGrad⟩:=H 0 V h hV hh hV0 hh0
    (by simpa only [hP0] using hVb) (by simpa only [hP0] using hVM)
    (by simpa only [hP0] using hHM) u g hu hg hOsc hsource hPDE
  have hD:MeasurableSet D₀:=measurableSet_ball.inter
    (isClosed_le continuous_const (EuclideanSpace.proj (0:Fin 2)).continuous).measurableSet
  have hs:‖staticRegularSection3‖≤1:=by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro z;rw [one_mul,staticRegularSection3_norm]
  have hMap:MapsTo staticRegularSection3 D₀ (ball (0:E₃) R):=by
    intro z hz
    rw [mem_ball_zero_iff,staticRegularSection3_norm]
    exact mem_ball_zero_iff.mp hz.1
  have hSec:∀z∈D₀,P (staticRegularSection3 z)=z:=by
    intro z hz
    change radialSignedFlatProjection 0 (staticRegularSection3 z)=z
    rw [radialSignedFlatProjection3_eq,staticRegularSection3_radialPoint,abs_of_nonneg hz.2]
    ext i;fin_cases i <;> rfl
  exact projected_section_gradient_fourth_moment hR.1 (hR16.trans (by norm_num)) hA hL (projection:=P)
    0 u (hu.mono (ball_subset_ball (by linarith [hR.1]))) G hG hG0 hGM hGrad
    staticRegularSection3 hs D₀ hD (by change D₀⊆ball (radialSignedFlatProjection 0 (0:E₃)) R;rw [hP0];exact inter_subset_left) hMap hSec

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
