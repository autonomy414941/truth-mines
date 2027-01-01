/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskSecondBlowupPositiveMass
import Mathlib.Tactic

/-! # Actual fourth-norm force data and the positive-mass estimate

A fourth-integrable force, rather than a pointwise force bound, suffices
in the normalized equations. The two Laplacians have common fourth
norms, hence the actual normalized energy has a common positive mass.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal NNReal Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

private theorem local_lap_measurable {u:Plane→ℝ}(hu:ContDiffOn ℝ ∞ u (ball 0 8)):
    AEStronglyMeasurable (Δ u) (volume.restrict (ball 0 3)):=by
  obtain ⟨v,hv,_,he⟩:=exists_smooth_disk_extension (by norm_num : (0:ℝ)<4)
    (by norm_num : (4:ℝ)<8) hu
  have hcont:ContinuousOn (Δ u) (ball 0 3):=
    (laplacian_continuous hv).continuousOn.congr
      (fun z hz=>(he (ball_subset_ball (by norm_num : (3:ℝ)≤4) hz)).symm)
  exact hcont.aestronglyMeasurable measurableSet_ball

/-- The literal force in L⁴ and a bounded drift suffice for local L⁴
bounds on both actual normalized Laplacians. -/
theorem normalized_halfPlane_fourth_laplacians {N:ℝ}(hN:0≤N):
    ∃ L≥0,∀(p Y:Plane→ℝ)(d:Plane→Fin 2→ℝ)(V:Plane→ℝ),
      ContDiffOn ℝ ∞ p (ball 0 8)→ContDiffOn ℝ ∞ Y (ball 0 8)→
      p 0=0→Y 0=0→(∀z∈closedBall (0:Plane) 4,hyperbolicEnergy p Y z≤4)→
      (∀z∈ball (0:Plane) 3,(∀i,|d z i|≤1)∧
        Δ p z=halfPlanePSource p Y d V z ∧ Δ Y z=halfPlaneYSource p Y d z)→
      MemLp V 4 (volume.restrict (ball 0 3))→
      lpNorm V 4 (volume.restrict (ball 0 3))≤N→
      MemLp (Δ p) 4 (volume.restrict (ball 0 3)) ∧
      lpNorm (Δ p) 4 (volume.restrict (ball 0 3))≤L ∧
      MemLp (Δ Y) 4 (volume.restrict (ball 0 3)) ∧
      lpNorm (Δ Y) 4 (volume.restrict (ball 0 3))≤L:=by
  let μ:Measure Plane:=volume.restrict (ball 0 3)
  let C:ℝ:=4*Real.exp 32
  let A:=lpNorm (fun _ : Plane=>(13:ℝ)) 4 μ
  let B:=lpNorm (fun _ : Plane=>18*C) 4 μ
  have hA:0≤A:=lpNorm_nonneg
  have hB:0≤B:=lpNorm_nonneg
  refine ⟨A+N+B,by linarith,?_⟩
  intro p Y d V hp hY hp0 hY0 hE he hV hVN
  have hv:=normalized_halfPlane_value_bounds (L:=4) (by norm_num)
    (by norm_num;exact hp) (by norm_num;exact hY) hp0 hY0 hE
  have hbound (z:Plane)(hz:z∈ball 0 3):
      |(Δ p) z+V z|≤13∧|(Δ Y) z|≤18*C:=by
    have h4: z∈closedBall (0:Plane) 4:=
      ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)) hz
    have hD:∀i:Fin 2,|partialDeriv i Y z|≤C:=by
      intro i;have H:=(hv z h4).2.2.1 i
      norm_num at H
      exact H
    have H:=halfPlane_sources_bounded (p:=p) (Y:=Y) (d:=d) (V:=fun _=>0)
      (show 0≤C by positivity) (hE z h4) (he z hz).1 (by norm_num) hD
    have hpeq:(Δ p) z+V z=halfPlanePSource p Y d (fun _=>0) z:=by
      rw [(he z hz).2.1]
      simp only [halfPlanePSource]
      ring
    rw [hpeq,(he z hz).2.2]
    exact H
  let : IsFiniteMeasure μ:=isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let F:Plane→ℝ:=(Δ p)+V
  have hFm:AEStronglyMeasurable F μ:=(local_lap_measurable hp).add hV.aestronglyMeasurable
  have hFn:∀ᵐ z∂μ,‖F z‖≤13:=by
    filter_upwards [ae_restrict_mem (μ:=(volume:Measure Plane)) measurableSet_ball] with z hz
    exact (hbound z hz).1
  have hF:MemLp F 4 μ:=MemLp.of_bound hFm 13 hFn
  have hFA:lpNorm F 4 μ≤A:=by
    have hconst:MemLp (fun _ : Plane=>(13:ℝ)) 4 μ:=memLp_const _
    unfold A
    rw [←toReal_eLpNorm,←toReal_eLpNorm]
    exact ENNReal.toNNReal_mono hconst.eLpNorm_ne_top (eLpNorm_mono_ae_real hFm hFn)
  have E:(Δ p)=F-V:=by
    funext z
    change _ = (Δ p) z+V z-V z
    ring
  have hP: MemLp (Δ p) 4 μ:=by rw [E];exact hF.sub hV
  have hPN:lpNorm (Δ p) 4 μ≤A+N:=by
    rw [E]
    exact (lpNorm_sub_le hF (by norm_num)).trans (add_le_add hFA hVN)
  have HY:=poisson_memLp_of_bound (R:=1) (B:=18*C) (by norm_num) (by positivity)
    (hY.mono (ball_subset_ball (by norm_num)))
    (fun z hz=>(hbound z (by simpa using hz)).2)
  have hYM:MemLp (Δ Y) 4 μ:=by simpa [μ] using HY.1
  have hYN:lpNorm (Δ Y) 4 μ≤B:=by simpa [B,μ] using HY.2
  exact ⟨hP,hPN.trans (by linarith),hYM,hYN.trans (by linarith)⟩

/-- The positive mass conclusion with the genuine local normalized
equations, a bounded drift, and an actual fourth-norm force. -/
theorem normalized_halfPlane_positive_mass_of_fourth_force {N:ℝ}(hN:0≤N):
    ∃r:ℝ,0<r∧r≤1∧∃e:ℝ,0<e∧
      ∀(p Y:Plane→ℝ)(d:Plane→Fin 2→ℝ)(V:Plane→ℝ),
      ContDiffOn ℝ ∞ p (ball 0 8)→ContDiffOn ℝ ∞ Y (ball 0 8)→
      p 0=0→Y 0=0→hyperbolicEnergy p Y 0=1→
      (∀z∈closedBall (0:Plane) 4,hyperbolicEnergy p Y z≤4)→
      (∀z∈ball (0:Plane) 3,(∀i,|d z i|≤1)∧
        Δ p z=halfPlanePSource p Y d V z ∧ Δ Y z=halfPlaneYSource p Y d z)→
      MemLp V 4 (volume.restrict (ball 0 3))→
      lpNorm V 4 (volume.restrict (ball 0 3))≤N→
      IntegrableOn (hyperbolicEnergy p Y) (ball 0 r) ∧
      e≤∫z in ball 0 r,hyperbolicEnergy p Y z:=by
  obtain ⟨L,hL,H⟩:=normalized_halfPlane_fourth_laplacians hN
  obtain ⟨r,hr,hr1,e,he,G⟩:=normalized_halfPlane_positive_energy_mass hL
  refine ⟨r,hr,hr1,e,he,?_⟩
  intro p Y d V hp hY hp0 hY0 hE0 hE hEq hV hVN
  obtain ⟨hP,hPN,hYp,hYN⟩:=H p Y d V hp hY hp0 hY0 hE hEq hV hVN
  exact G p Y hp hY hp0 hY0 hE0 hE hP hPN hYp hYN

/-- Exact planar fourth-moment scaling for the rescaled scalar force. -/
theorem halfPlaneForce_fourth_moment (V:Plane→ℝ)(c:Plane){r R:ℝ}
    (hr:0<r)(hI:IntegrableOn (fun z=>|V z|^(4:ℕ)) (ball c (r*R))):
    IntegrableOn (fun z=>|halfPlaneForce V c r z|^(4:ℕ)) (ball 0 R) ∧
    (∫ z in ball 0 R,|halfPlaneForce V c r z|^(4:ℕ))=
      r^6*(∫ z in ball c (r*R),|V z|^(4:ℕ)):=by
  let f:=fun z=>|V z|^(4:ℕ)
  have E:∀z:Plane,|halfPlaneForce V c r z|^(4:ℕ)=r^8*f (blowupAffine c r z):=by
    intro z
    simp only [halfPlaneForce,abs_mul,abs_of_nonneg (sq_nonneg r),mul_pow,f]
    ring
  have hi:=integrableOn_blowupAffine_ball hr hI
  refine ⟨IntegrableOn.congr_fun (hi.const_mul (r^8)) (fun z _=>(E z).symm) measurableSet_ball,?_⟩
  calc
    _=∫z in ball (0:Plane) R,r^6*(r^2*f (blowupAffine c r z)):=by
      apply setIntegral_congr_fun measurableSet_ball
      intro z _
      change |halfPlaneForce V c r z|^(4:ℕ)=r^6*(r^2*f (blowupAffine c r z))
      rw [E]
      ring
    _= _:=by rw [integral_const_mul,blowupAffine_integral_ball f c hr R]

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
