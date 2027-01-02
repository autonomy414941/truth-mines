/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeUnitWindowSigmaEquation
import Mathlib.Tactic

/-! # Conditional actual unit-window axis sigma bound

Apply the actual half-plane Green cancellation theorem to the
native signed physical chart. The ordinary fourth moment of the
regular axial gradient, the two 3/2 source moments, the bounded
axial profile and the weighted L1 mass remain explicit inputs.
No length ceiling or global weighted integral is needed.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff ENNReal Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem halfdisk_power_of_continuousOn {R p:ℝ}(hp:0<p)
    {f:E₂→ℝ}(hf:ContinuousOn f (closedBall 0 R)):
    IntegrableOn (fun y=>|f y|^p) (flatUpperHalfDisk R) ∧
      MemLp f (ENNReal.ofReal p) (volume.restrict (flatUpperHalfDisk R)):=by
  have hsub:flatUpperHalfDisk R⊆closedBall (0:E₂) R:=fun _ hy=>ball_subset_closedBall hy.1
  have hi:IntegrableOn (fun y=>|f y|^p) (flatUpperHalfDisk R):=
    ((hf.abs.rpow_const (fun _ _=>Or.inr hp.le)).integrableOn_compact (isCompact_closedBall _ _)).mono_set hsub
  have hm: AEStronglyMeasurable f (volume.restrict (flatUpperHalfDisk R)):=
    (hf.mono hsub).aestronglyMeasurable (flatUpperHalfDisk_measurable R)
  refine ⟨hi,?_⟩
  apply (integrable_norm_rpow_iff hm (by simp [hp]) ENNReal.ofReal_ne_top).mp
  unfold IntegrableOn at hi
  simpa only [ENNReal.toReal_ofReal hp.le,Real.norm_eq_abs] using hi

private theorem partial_abs_le_gradient (f:E₂→ℝ)(z:E₂)(i:Fin 2):
    |partialDeriv i f z|≤‖fderiv ℝ f z‖:=by
  rw [←Real.norm_eq_abs]
  unfold partialDeriv
  simpa [norm_stdBasis] using (fderiv ℝ f z).le_opNorm (stdBasis i)

private theorem native_sigma_source_sum_bound {a b:ℝ}(ha:0≤a)(hb:0≤b):
    |-(a+b/2)|^(3/2:ℝ)≤(2:ℝ)^(3/2:ℝ)*(a^(3/2:ℝ)+b^(3/2:ℝ)):=by
  rw [abs_neg,abs_of_nonneg (by positivity:0≤a+b/2)]
  by_cases h:a≤b
  · calc
      _≤(2*b)^(3/2:ℝ):=Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      _=(2:ℝ)^(3/2:ℝ)*b^(3/2:ℝ):=Real.mul_rpow (by norm_num) hb
      _≤_:=mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.rpow_nonneg ha _)) (by positivity)
  · calc
      _≤(2*a)^(3/2:ℝ):=Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      _=(2:ℝ)^(3/2:ℝ)*a^(3/2:ℝ):=Real.mul_rpow (by norm_num) ha
      _≤_:=mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.rpow_nonneg hb _)) (by positivity)

/-- The actual conditional physical collar sigma estimate, in
either inward polar chart at any physical longitudinal center.
The same statement covers reflected horizon corners since Eq-S
was proved on the whole reflected band. -/
theorem nativeUnitWindow_axis_sigma_bound {R B M Nv Nt Np:ℝ}
    (hR:0<R)(hRπ:2*R<Real.pi)(hB:0≤B)(hM:0≤M)(hNv:0≤Nv)(hNt:0≤Nt)(hNp:0≤Np):
    ∃C≥0,∀(S:Space)(T:GlobalTwist S)(north:Bool)(c:ℝ),
      let v:=nativeUnitWindowAxialLog S north c
      let σ:=nativeOpenAxisReflectedSigma S north c
      let D:=flatUpperHalfDisk R
      (∀z∈closedBall 0 R,|v z|≤B) →
      (∫y in D,y 1*|σ y+v y|)≤M →
      (∫y in D,‖fderiv ℝ v y‖^(4:ℝ))≤Nv →
      (∫y in D,(nativeUnitWindowTwistEnergy S T north c y)^(3/2:ℝ))≤Nt →
      (∫y in D,(nativeUnitWindowPotential S north c y)^(3/2:ℝ))≤Np →
      ∀z∈ball 0 (R/8),0≤z 1→|σ z|≤C:=by
  let N:ℝ:=(2:ℝ)^(3/2:ℝ)*(Nt+Np)
  have hN:0≤N:=by unfold N;positivity
  obtain ⟨C,hC,hSup⟩:=halfDisk_weighted_source_sup hR
    (B:=2*B) (M:=M) (N4:=16*Nv) (N2:=Nv) (N15:=N)
    (by positivity) hM (by positivity) hNv hN
  refine ⟨C+B,by positivity,?_⟩
  intro S T north c v σ D hV hmass hDmom hTmom hPmom z hz hz0
  let w:=nativeUnitWindowSigmaSum S north c
  let Tkin:=nativeUnitWindowTwistEnergy S T north c
  let Vpot:=nativeUnitWindowPotential S north c
  let F:E₂→ℝ:=fun y=>-2*partialDeriv 1 v y
  let H:E₂→ℝ:=fun y=>-gradSq v y
  let K:E₂→ℝ:=fun y=>-(Tkin y+Vpot y/2)
  have hc(y:E₂)(i:Fin 2):|y i|≤‖y‖:=by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le y i
  have hcsub:closedBall (0:E₂) R⊆nativeUnitWindowAxisBand:=by
    intro y hy
    change |y 1|<Real.pi
    have H:=mem_closedBall.mp hy
    rw [dist_zero_right] at H
    exact (hc y 1).trans_lt (H.trans_lt (by linarith))
  have hsub:ball (0:E₂) (2*R)⊆nativeUnitWindowAxisBand:=by
    intro y hy
    change |y 1|<Real.pi
    exact (hc y 1).trans_lt ((mem_ball_zero_iff.mp hy).trans hRπ)
  have hv:=nativeUnitWindowAxialLog_smoothOn S north c
  have hw:ContDiffOn ℝ ∞ w (ball 0 (2*R)):=
    (nativeUnitWindowSigmaSum_smoothOn S north c).mono hsub
  have hgrad:ContinuousOn (fderiv ℝ v) (closedBall (0:E₂) R):=
    ((hv.fderiv_of_isOpen nativeUnitWindowAxisBand_open (m:=∞) (by simp)).continuousOn).mono hcsub
  have hpart(i:Fin 2):ContinuousOn (partialDeriv i v) (closedBall (0:E₂) R):=
    hgrad.clm_apply continuousOn_const
  have hFc:ContinuousOn F (closedBall (0:E₂) R):=continuousOn_const.mul (hpart 1)
  have hHc:ContinuousOn H (closedBall (0:E₂) R):=by
    change ContinuousOn (fun y=>-gradSq v y) _
    simp_rw [←gradientMagnitude_sq_eq_gradSq]
    exact (hgrad.norm.pow 2).neg
  have hTc:Continuous Tkin:=(nativeUnitWindowTwistEnergy_smooth S T north c).continuous
  have hPc:Continuous Vpot:=(nativeUnitWindowPotential_smooth S north c).continuous
  have hKc:Continuous K:=(hTc.add (hPc.div_const 2)).neg
  obtain ⟨hFi,hFLp⟩:=halfdisk_power_of_continuousOn (R:=R) (p:=4) (by norm_num) hFc
  obtain ⟨hHi,hHLp⟩:=halfdisk_power_of_continuousOn (R:=R) (p:=2) (by norm_num) hHc
  obtain ⟨hKi,hKLp⟩:=halfdisk_power_of_continuousOn (R:=R) (p:=3/2) (by norm_num) hKc.continuousOn
  have hset:MeasurableSet D:=flatUpperHalfDisk_measurable R
  have hDsub:D⊆closedBall (0:E₂) R:=fun _ hy=>ball_subset_closedBall hy.1
  have hnormI:IntegrableOn (fun y=>‖fderiv ℝ v y‖^(4:ℝ)) D:=
    ((hgrad.norm.rpow_const (fun _ _=>Or.inr (by norm_num))).integrableOn_compact (isCompact_closedBall _ _)).mono_set hDsub
  have hTnon(y:E₂):0≤Tkin y:=nativeUnitWindowTwistEnergy_nonneg S T north c y
  have hPnon(y:E₂):0≤Vpot y:=(nativeUnitWindowPotential_pos S north c y).le
  have hTi:IntegrableOn (fun y=>Tkin y^(3/2:ℝ)) D:=
    ((hTc.rpow_const (fun _=>Or.inr (by norm_num))).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)).mono_set hDsub
  have hPi:IntegrableOn (fun y=>Vpot y^(3/2:ℝ)) D:=
    ((hPc.rpow_const (fun _=>Or.inr (by norm_num))).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)).mono_set hDsub
  have hFm:(∫y in D,|F y|^(4:ℝ))≤16*Nv:=by
    calc
      _≤∫y in D,16*‖fderiv ℝ v y‖^(4:ℝ):=by
        apply setIntegral_mono_on hFi (hnormI.const_mul _) hset
        intro y _
        unfold F
        rw [abs_mul,abs_of_nonpos (by norm_num:(-2:ℝ)≤0),neg_neg,
          Real.mul_rpow (by norm_num) (abs_nonneg _)]
        have H:=Real.rpow_le_rpow (abs_nonneg _) (partial_abs_le_gradient v y 1) (by norm_num:0≤(4:ℝ))
        rw [show (2:ℝ)^(4:ℝ)=16 by norm_num [Real.rpow_natCast]]
        exact mul_le_mul_of_nonneg_left H (by norm_num)
      _=16*(∫y in D,‖fderiv ℝ v y‖^(4:ℝ)):=integral_const_mul _ _
      _≤_:=mul_le_mul_of_nonneg_left hDmom (by norm_num)
  have hHm:(∫y in D,|H y|^(2:ℝ))≤Nv:=by
    have E(y:E₂):|H y|^(2:ℝ)=‖fderiv ℝ v y‖^(4:ℝ):=by
      unfold H
      rw [abs_neg,←gradientMagnitude_sq_eq_gradSq,abs_of_nonneg (sq_nonneg _)]
      unfold gradientMagnitude
      rw [Real.rpow_two,show (‖fderiv ℝ v y‖^2)^2=‖fderiv ℝ v y‖^4 by ring]
      norm_num [Real.rpow_natCast]
    simp_rw [E]
    exact hDmom
  have hKm:(∫y in D,|K y|^(3/2:ℝ))≤N:=by
    calc
      _≤∫y in D,(2:ℝ)^(3/2:ℝ)*(Tkin y^(3/2:ℝ)+Vpot y^(3/2:ℝ)):=
        setIntegral_mono_on hKi ((hTi.add hPi).const_mul _) hset
          (fun y _=>native_sigma_source_sum_bound (hTnon y) (hPnon y))
      _=(2:ℝ)^(3/2:ℝ)*((∫y in D,Tkin y^(3/2:ℝ))+(∫y in D,Vpot y^(3/2:ℝ))):=by
        rw [integral_const_mul,integral_add hTi hPi]
      _≤_:=mul_le_mul_of_nonneg_left (add_le_add hTmom hPmom) (by positivity)
  have hwb(t:ℝ)(ht:t∈Icc (-R) R):|w (microscopicEuclidean (t,0))|≤2*B:=by
    have hn:‖microscopicEuclidean (t,0)‖=|t|:=by
      apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
      rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,sq_abs]
      change t^2+(0:ℝ)^2=t^2
      ring
    have hh:microscopicEuclidean (t,0)∈closedBall (0:E₂) R:=by
      rw [mem_closedBall,dist_zero_right,hn]
      exact abs_le.mpr ht
    unfold w
    rw [nativeUnitWindow_axis_trace,abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
    exact mul_le_mul_of_nonneg_left (hV _ hh) (by norm_num)
  have hEq(y:E₂)(hy:y∈D):Δ w y=F y/y 1+H y+K y:=by
    have hyπ:y 1<Real.pi:=(le_abs_self _).trans_lt ((hc y 1).trans_lt
      ((mem_ball_zero_iff.mp hy.1).trans (by linarith)))
    have E:=nativeUnitWindow_sigmaSum_equation S T north c hy.2 hyπ
    change Δ w y=_
    rw [E]
    unfold F H K
    ring
  have HW:|w z|≤C:=
    hSup w F H K hw hwb hmass hFLp hHLp hKLp hFm hHm hKm hEq z hz hz0
  have hzR:z∈closedBall (0:E₂) R:=mem_closedBall.mpr ((mem_ball.mp hz).le.trans (by linarith))
  change |σ z|≤_
  have E:σ z=w z-v z:=by unfold w nativeUnitWindowSigmaSum;change σ z=σ z+v z-v z;ring
  rw [E]
  have J:=abs_sub_le (w z) 0 (v z)
  simp only [sub_zero,zero_sub,abs_neg] at J
  exact J.trans (add_le_add HW (hV z hzR))

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
