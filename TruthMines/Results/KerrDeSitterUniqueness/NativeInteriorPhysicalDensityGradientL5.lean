/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativePhysicalDensityGradientL5
import Mathlib.Tactic

/-! # Actual physical interior logarithmic gradient

The away-axis bound gives the original nonnegative potential a
pointwise ceiling; the verified planar Harnack gradient theorem
then yields the unweighted L5 moment on the smaller physical disk.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory
open scoped ENNReal ContDiff Topology Laplacian
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

theorem fixedSpin_interior_physical_logDensity_L5 {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2):
    ∃R>0,∃K≥1,∃N≥0,∀(S:Space)(T:GlobalTwist S),
      S.Λ=Λ→T.J=J→S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
      ∀c:E₂,c 0∈Icc δ (Real.pi-δ)→2*R≤c 1→c 1+2*R≤S.μ*Real.pi→
      let u:=nativeOpenAxisNormalDensity S true 0
      let F:=fun z:E₂=>‖fderiv ℝ (fun y=>Real.log (u y)) z‖^5
      0<u c∧
      (∀z∈closedBall c R,u c/K≤u z∧u z≤K*u c)∧
      IntegrableOn F (closedBall c (R/2))∧
        (∫ z in closedBall c (R/2),F z)≤N:=by
  obtain ⟨M,hM,HM⟩:=fixedSpin_awayAxis_sigma_bounds (A:=A) hΛ hJ
    (δ:=δ/2) (by positivity) (by linarith)
  let R:=δ/4
  have hR:0<R:=by dsimp[R];positivity
  let N:=2*Λ*Real.exp (2*M)
  have hN:0≤N:=by dsimp[N];positivity
  obtain ⟨K,hK,HK⟩:=positive_potential_harnack_gradient hR hN
  let Nbound:=K^5*(Real.pi*R^2)
  have hNb:0≤Nbound:=by dsimp[Nbound];positivity
  refine ⟨R,hR,K,hK,Nbound,hNb,?_⟩
  intro S T hS hT hAl hAr c hc hc1 hc2 u F
  let V:=nativeOpenAxisNormalPotential S true 0
  have H:=HK c u V (nativeOpenAxisNormalDensity_smooth S true 0).contDiffOn
    (nativeOpenAxisNormalPotential_smooth S true 0).contDiffOn
  have HP(x:E₂)(hx:x∈ball c (2*R)):0<u x∧0≤V x∧V x≤N∧Δ u x=-(V x*u x):=by
    have hx0:|x 0-c 0|<2*R:=by
      have H:|x 0-c 0|≤‖x-c‖:=by simpa only [PiLp.sub_apply] using microscopic_coordinate_abs_le (x-c) 0
      exact H.trans_lt (by simpa only [dist_eq_norm] using mem_ball.mp hx)
    have hx1:|x 1-c 1|<2*R:=by
      have H:|x 1-c 1|≤‖x-c‖:=by simpa only [PiLp.sub_apply] using microscopic_coordinate_abs_le (x-c) 1
      exact H.trans_lt (by simpa only [dist_eq_norm] using mem_ball.mp hx)
    have hp0:x 0∈Icc (δ/2) (Real.pi-δ/2):=by
      obtain ⟨l,h⟩:=abs_lt.mp hx0
      constructor <;> dsimp [R] at * <;> linarith [hc.1,hc.2]
    have hp1:0<x 1∧x 1<S.μ*Real.pi:=by
      obtain ⟨l,h⟩:=abs_lt.mp hx1
      exact ⟨by linarith,by linarith⟩
    have hChart:nativeOpenAxisNormalChart S true 0 x=(x 1/S.μ,x 0):=by
      rw [nativeOpenAxisNormalChart_coords];simp
    have hExt:nativeOpenAxisNormalChart S true 0 x∈Exterior:=by
      rw [hChart]
      refine ⟨⟨div_pos hp1.1 S.μ_pos,(div_lt_iff₀ S.μ_pos).2 (by simpa [mul_comm] using hp1.2)⟩,?_⟩
      constructor <;> linarith [hp0.1,hp0.2]
    have Hσ:=HM S T hS hT hAl hAr (nativeOpenAxisNormalChart S true 0 x)
      ⟨⟨hExt.1.1.le,hExt.1.2.le⟩,by rw [hChart];exact hp0⟩
    have hU:0<u x:=by
      unfold u nativeOpenAxisNormalDensity
      exact mul_pos (U_pos S hExt) (V_pos S hExt)
    have hV:0≤V x:=by unfold V nativeOpenAxisNormalPotential;have h:=S.Λ_pos;positivity
    have hVN:V x≤N:=by
      unfold V nativeOpenAxisNormalPotential N
      rw [hS]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [(le_abs_self _).trans Hσ])) (by positivity)
    exact ⟨hU,hV,hVN,by simpa [u,V] using nativeOpenAxisNormalDensity_equation S T true 0 x⟩
  have huc:0<u c:=(HP c (mem_ball_self (by positivity))).1
  refine ⟨huc,fun z hz=>⟨(H HP z hz).1,(H HP z hz).2.1⟩,?_⟩
  let D:=closedBall c (R/2)
  have hsub:D⊆ball c (2*R):=closedBall_subset_ball (by linarith)
  have hsub':D⊆closedBall c R:=closedBall_subset_closedBall (by linarith)
  have hlog:ContDiffOn ℝ ∞ (fun y=>Real.log (u y)) (ball c (2*R)):=
    (nativeOpenAxisNormalDensity_smooth S true 0).contDiffOn.log (fun z hz=>(HP z hz).1.ne')
  have hFc:ContinuousOn F D:=((hlog.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)).norm.pow 5).mono hsub
  have hi:IntegrableOn F D:=hFc.integrableOn_compact (isCompact_closedBall _ _)
  have hconst:IntegrableOn (fun _ : E₂=>K^5) D:=integrableOn_const measure_closedBall_lt_top.ne
  have hvol:volume.real D≤Real.pi*R^2:=by
    rw [←plane_ball_real_volume c hR.le]
    exact measureReal_mono (closedBall_subset_ball (by linarith) : D⊆ball c R) measure_ball_lt_top.ne
  refine ⟨hi,?_⟩
  calc
    _≤∫ z in D,K^5:=setIntegral_mono_on hi hconst measurableSet_closedBall
      (fun z hz=>pow_le_pow_left₀ (norm_nonneg _) (H HP z (hsub' hz)).2.2.2 _)
    _=K^5*volume.real D:=by rw [setIntegral_const,smul_eq_mul,mul_comm]
    _≤Nbound:=mul_le_mul_of_nonneg_left hvol (by positivity)


end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
