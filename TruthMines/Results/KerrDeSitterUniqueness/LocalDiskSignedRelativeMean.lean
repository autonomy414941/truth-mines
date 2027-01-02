/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskSignedSourceSup
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskGradientKernel
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskWhitneyScaling
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskLogJensen
import all TruthMines.Results.KerrDeSitterUniqueness.LocalDiskGreenBounds
import Mathlib.Tactic

/-! # Signed Green relative-mean estimate and positive potential -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Laplacian ENNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.MeasureTheory.SphereMeasure
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

/-- The signed center is bounded above by the signed area mean and
the genuine positive logarithmic potential of the absolute source. -/
private theorem signed_green_relative_mean_global {w:Plane→ℝ}(hw:ContDiff ℝ ∞ w):
    surfaceMass*w 0≤2*(∫z in ball (0:Plane) 1,w z)+
      ∫z in ball (0:Plane) 1,|Δ w z| *diskLog 1 z:=by
  let H:=∫z in ball (0:Plane) 1,|Δ w z| *diskLog 1 z
  have hpt (t:ℝ)(ht:t∈Ioo 0 1):surfaceMass*w 0≤sphereIntegral w t+H:=by
    have he:=sphereIntegral_sub_center_eq_log hw ht.1
    have hsrc:=diskLog_integral_abs_le (laplacian_continuous hw) ht.1 ht.2.le
    linarith only [he,hsrc,neg_abs_le (∫z in ball (0:Plane) t,Δ w z*diskLog t z)]
  have hc:=continuous_sphereIntegral hw.continuous
  have hle:=intervalIntegral.integral_mono_on_of_le_Ioo (μ:=volume) (by norm_num:0≤(1:ℝ))
    ((continuous_id.mul continuous_const).intervalIntegrable 0 1)
    ((continuous_id.mul (hc.add continuous_const)).intervalIntegrable 0 1)
    (fun t ht=>mul_le_mul_of_nonneg_left (hpt t ht) ht.1.le)
  change (∫t in 0..1,t*(surfaceMass*w 0))≤
    ∫t in 0..1,t*(sphereIntegral w t+H) at hle
  rw [integral_linear_const] at hle
  simp_rw [mul_add] at hle
  have hi₁:IntervalIntegrable (fun t=>t*sphereIntegral w t) volume 0 1:=
    (continuous_id.mul hc).intervalIntegrable 0 1
  have hi₂:IntervalIntegrable (fun t=>t*H) volume 0 1:=
    (continuous_id.mul continuous_const).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add hi₁ hi₂,integral_linear_const] at hle
  have hball:=integral_ball_eq_interval (n:=2) (by decide) hw.continuous (by norm_num:0≤(1:ℝ))
  change (∫z in ball (0:Plane) 1,w z)=∫t in 0..1,sphereSurfaceIntegral w t at hball
  simp only [sphereSurfaceIntegral,Nat.reduceSubDiff,pow_one] at hball
  rw [←hball] at hle
  dsimp [H] at hle
  linarith only [hle]

/-- Uniform signed relative-mean estimate, based only on the actual
fourth source moment on the unit disk. The smoothness is local. -/
theorem disk_signed_relative_mean_of_fourth_source {N:ℝ}(hN:0≤N):
    ∃ C≥0,∀w:Plane→ℝ,ContDiffOn ℝ ∞ w (ball 0 2)→
      (∫z in ball (0:Plane) 1,|Δ w z|^(4:ℝ))≤N→
      w 0≤diskMean w 0 1+C:=by
  let q:ℝ:=4/3
  have hq:0<q:=by norm_num [q]
  let K:=N^(1/4:ℝ)*(q^q*(surfaceMass*(1:ℝ)^2))^(1/q:ℝ)
  have hK0:0≤q^q*(surfaceMass*(1:ℝ)^2):=mul_nonneg (Real.rpow_nonneg hq.le _) (mul_nonneg surfaceMass_pos.le (sq_nonneg _))
  have hK:0≤K:=mul_nonneg (Real.rpow_nonneg hN _) (Real.rpow_nonneg hK0 _)
  let C:=K/surfaceMass
  have hC:0≤C:=div_nonneg hK surfaceMass_pos.le
  refine ⟨C,hC,?_⟩
  intro w hw hN'
  obtain ⟨v,hv,hev,hlap⟩:=exists_smooth_disk_extension (by norm_num:0<(1:ℝ))
    (by norm_num:(1:ℝ)<2) hw
  have hvN:(∫z in ball (0:Plane) 1,|Δ v z|^(4:ℝ))≤N:=by
    rw [setIntegral_congr_fun measurableSet_ball (fun z hz=>by rw [hlap hz])]
    exact hN'
  have hpq:(4:ℝ).HolderConjugate q:=Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num [q]⟩
  have hH:=diskLog_holder_bound (R:=1) (by norm_num) hpq (laplacian_continuous hv) (0:Plane)
  simp only [sub_zero] at hH
  have hbound:(∫z in ball (0:Plane) 1,|Δ v z| *diskLog 1 z)≤K:=
    hH.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (setIntegral_nonneg measurableSet_ball
        (fun _ _=>Real.rpow_nonneg (abs_nonneg _) _)) hvN (by norm_num))
      (Real.rpow_nonneg hK0 _))
  have hg:=signed_green_relative_mean_global hv
  have hV:volume.real (ball (0:Plane) 1)=Real.pi:=by rw [plane_ball_real_volume 0 (by norm_num:0≤(1:ℝ))];ring
  have hmean:surfaceMass*diskMean v 0 1=2*(∫z in ball (0:Plane) 1,v z):=by
    rw [diskMean,hV,surfaceMass_eq_two_pi]
    field_simp [Real.pi_pos.ne']
  have hCC:surfaceMass*C=K:=by dsimp [C];field_simp [surfaceMass_pos.ne']
  have hcenter:v 0≤diskMean v 0 1+C:=by
    apply (le_of_mul_le_mul_left · surfaceMass_pos)
    rw [mul_add,hmean,hCC]
    linarith only [hg,hbound]
  have hmeanEq:diskMean v 0 1=diskMean w 0 1:=by
    unfold diskMean
    rw [setIntegral_congr_fun measurableSet_ball (fun z hz=>hev (ball_subset_closedBall hz))]
  rw [hev (mem_closedBall_self (by norm_num)),hmeanEq] at hcenter
  exact hcenter

/-- Jensen for the true positive potential Q=2 lambda exp(2(w-p)).
Only the signed mean estimate and the regular-field oscillation are
used; no pointwise input on the potential is assumed. -/
theorem disk_relative_mean_positive_potential {C M lam:ℝ}(_hM:0≤M)(hlam:0<lam)
    (w p:Plane→ℝ)(hw:ContDiffOn ℝ ∞ w (ball 0 2))(hp:ContDiffOn ℝ ∞ p (ball 0 2))
    (hmean:w 0≤diskMean w 0 1+C)
    (hosc:∀z∈ball (0:Plane) 1,|p z-p 0|≤M):
    let Q:=fun z=>2*lam*Real.exp (2*(w z-p z))
    IntegrableOn Q (ball 0 1)∧
      Q 0≤Real.exp (2*(C+M))*(∫z in ball 0 1,Q z)/Real.pi:=by
  let A:=ball (0:Plane) 1
  let ν:=volume.restrict A
  let f:=fun z:Plane=>2*(w z-p z)
  let Q:=fun z:Plane=>2*lam*Real.exp (f z)
  have hsub:closedBall (0:Plane) 1⊆ball 0 2:=closedBall_subset_ball (by norm_num)
  have hwi:IntegrableOn w A:=
    ((hw.continuousOn.mono hsub).integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hpi:IntegrableOn p A:=
    ((hp.continuousOn.mono hsub).integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hfi:IntegrableOn f A:=(hwi.sub hpi).const_mul _
  have hfc:ContinuousOn f (closedBall (0:Plane) 1):=
    continuousOn_const.mul ((hw.continuousOn.mono hsub).sub (hp.continuousOn.mono hsub))
  have hei:IntegrableOn (fun z=>Real.exp (f z)) A:=
    ((Real.continuous_exp.comp_continuousOn hfc).integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hQi:IntegrableOn Q A:=hei.const_mul _
  have hvolA:volume.real A=Real.pi:=by dsimp [A];rw [plane_ball_real_volume 0 (by norm_num:0≤(1:ℝ))];ring
  let _ : IsFiniteMeasure ν:=isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hvol:ν.real univ=Real.pi:=by rw [show ν=volume.restrict A by rfl,measureReal_restrict_apply_univ,hvolA]
  have hν:ν≠0:=by
    intro hh
    have h0:ν.real univ=0:=by simp [hh]
    linarith [Real.pi_pos]
  let _ : NeZero ν:=⟨hν⟩
  have hJ:=convexOn_exp.map_average_le (μ:=ν) (f:=f) Real.continuous_exp.continuousOn isClosed_univ
    (ae_of_all _ fun _=>mem_univ _) hfi hei
  rw [average_eq,average_eq,smul_eq_mul,smul_eq_mul,hvol] at hJ
  have hP:(∫z in A,p z)≤Real.pi*(p 0+M):=by
    have hi:IntegrableOn (fun _:Plane=>p 0+M) A:=by
      exact (continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall (0:Plane) 1)).mono_set ball_subset_closedBall
    have h:=setIntegral_mono_on hpi hi measurableSet_ball (fun z hz=>by linarith [(abs_le.mp (hosc z hz)).2])
    rw [integral_const,smul_eq_mul,measureReal_restrict_apply_univ,hvolA] at h
    exact h
  have hfEq:(∫z in A,f z)=2*((∫z in A,w z)-(∫z in A,p z)):=by
    unfold f
    rw [integral_const_mul,integral_sub hwi hpi]
  have hmean':w 0≤(∫z in A,w z)/Real.pi+C:=by
    change w 0≤diskMean w 0 1+C at hmean
    unfold diskMean at hmean
    rwa [show volume.real (ball (0:Plane) 1)=Real.pi from hvolA] at hmean
  have hrel:f 0≤2*(C+M)+Real.pi⁻¹*(∫z in A,f z):=by
    rw [hfEq]
    have H: (∫z in A,p z)/Real.pi≤p 0+M:=(div_le_iff₀ Real.pi_pos).2 (by nlinarith [hP])
    change 2*(w 0-p 0)≤_
    simp only [div_eq_mul_inv] at hmean' H
    nlinarith only [hmean',H]
  refine ⟨hQi,?_⟩
  change 2*lam*Real.exp (f 0)≤Real.exp (2*(C+M))*(∫z in A,Q z)/Real.pi
  calc
    _≤2*lam*Real.exp (2*(C+M)+Real.pi⁻¹*(∫z in A,f z)):=by
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hrel) (by positivity)
    _=2*lam*(Real.exp (2*(C+M))*Real.exp (Real.pi⁻¹*(∫z in A,f z))):=by rw [Real.exp_add]
    _≤2*lam*(Real.exp (2*(C+M))*(Real.pi⁻¹*(∫z in A,Real.exp (f z)))):=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJ (Real.exp_nonneg _)) (by positivity)
    _=_:=by unfold Q;rw [integral_const_mul];ring

/-- Combined unit-disk consequence with a constant depending only on
the genuine source moment bound. -/
theorem disk_positive_potential_of_fourth_source {N:ℝ}(hN:0≤N):
    ∃C≥0,∀{M lam:ℝ},0≤M→0<lam→∀w p:Plane→ℝ,
      ContDiffOn ℝ ∞ w (ball 0 2)→ContDiffOn ℝ ∞ p (ball 0 2)→
      (∫z in ball (0:Plane) 1,|Δ w z|^(4:ℝ))≤N→
      (∀z∈ball (0:Plane) 1,|p z-p 0|≤M)→
      let Q:=fun z=>2*lam*Real.exp (2*(w z-p z))
      IntegrableOn Q (ball 0 1)∧
      Q 0≤Real.exp (2*(C+M))*(∫z in ball 0 1,Q z)/Real.pi:=by
  obtain ⟨C,hC,H⟩:=disk_signed_relative_mean_of_fourth_source hN
  refine ⟨C,hC,?_⟩
  intro M lam hM hlam w p hw hp hsrc hosc
  exact disk_relative_mean_positive_potential hM hlam w p hw hp (H w hw hsrc) hosc

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
