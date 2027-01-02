/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskPoissonMean
import Mathlib.Tactic

/-! # Actual local C¹ compactness for signed Poisson fields

The fourth-power source norm makes the smooth mean defect vanish
uniformly. The already proved signed derivative estimate is then
applied to the difference with the harmonic limit on smaller disks.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open Set Filter MeasureTheory Metric InnerProductSpace
open scoped Topology ContDiff ENNReal NNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

theorem local_signed_poisson_harmonic_C1_limit {R M : ℝ} (hR : 0<R) (hM : 0≤M)
    (c : Plane) (q : ℕ→Plane→ℝ)
    (hq : ∀ n, ContDiff ℝ ∞ (q n))
    (hsup : ∀ n x,x∈closedBall c (2*R)→|q n x|≤M)
    (hsource : Tendsto (fun n=>diskFourthNorm (Laplacian.laplacian (q n)) c (2*R)) atTop (𝓝 0)) :
    ∃ ψ : ℕ→ℕ, StrictMono ψ ∧ ∃ h : Plane→ℝ,
      AnalyticOnNhd ℝ h (ball c (R/2))∧HarmonicOnNhd h (ball c (R/2))∧
      TendstoUniformlyOn (fun n=>q (ψ n)) h atTop (closedBall c (R/2))∧
      TendstoUniformlyOn (fun n=>fderiv ℝ (q (ψ n))) (fderiv ℝ h) atTop (closedBall c (R/4)) := by
  let E (n : ℕ) := diskFourthNorm (Laplacian.laplacian (q n)) c (2*R)
  have hE : Tendsto E atTop (𝓝 0) := hsource
  have hEn (n : ℕ) : 0≤E n := diskFourthNorm_nonneg _ _ _
  let V := volume.real (ball c (2*R))
  have hV : 0≤V := measureReal_nonneg
  have mass (n : ℕ) : (∫ y in ball c (2*R),|q n y|)≤M*V := by
    have H := norm_setIntegral_le_of_norm_le_const (μ:=(volume:Measure Plane))
      (s:=ball c (2*R)) (f:=fun y=>|q n y|) measure_ball_lt_top
      (fun y hy=>by simpa [Real.norm_eq_abs,abs_abs] using hsup n y (ball_subset_closedBall hy))
    rwa [Real.norm_eq_abs,abs_of_nonneg (setIntegral_nonneg measurableSet_ball
      (fun _ _=>abs_nonneg _))] at H
  have hsrc : Tendsto (fun n=>∫ y in ball c (2*R),|Laplacian.laplacian (q n) y|)
      atTop (𝓝 0) := by
    refine squeeze_zero (fun _=>setIntegral_nonneg measurableSet_ball (fun _ _=>abs_nonneg _))
      (fun n=>disk_abs_integral_le_fourth (laplacian_continuous (hq n)) Subset.rfl) ?_
    simpa [E,V] using hE.mul_const (V^(3/4:ℝ))
  obtain ⟨ψ,hψ,h,hc,hharm,hmean⟩ := radialSmoothMean_local_signed_harmonic_subseq
    hR (mul_nonneg hM hV) c q (fun n=>(hq n).contDiffOn) mass hsrc
  have han : AnalyticOnNhd ℝ h (ball c (R/2)) :=
    fun x hx=>plane_harmonicAt_analyticAt (hharm x hx)
  have hsmooth : ContDiffOn ℝ ∞ h (ball c (R/2)) :=
    fun x hx=>(han x hx).contDiffAt.contDiffWithinAt
  have hS := surfaceMass_pos
  let K := 2*Real.sqrt surfaceMass*R/surfaceMass*V^(1/4:ℝ)
  have hK : 0≤K := by dsimp [K]; positivity
  have hKE : Tendsto (fun n=>K*E (ψ n)) atTop (𝓝 0) := by
    simpa using (hE.comp hψ.tendsto_atTop).const_mul K
  have hval : TendstoUniformlyOn (fun n=>q (ψ n)) h atTop (closedBall c (R/2)) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε he
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hmean (ε/2) (by positivity),
      (tendsto_order.1 hKE).2 (ε/2) (by positivity)] with n hm hsmall x hx
    have hx' : x∈ball c R := closedBall_subset_ball (by linarith) hx
    have H := radialSmoothMean_signed_error (hq (ψ n)) hR c hx'
    change |q (ψ n) x-radialSmoothMean R (q (ψ n)) x|≤K*E (ψ n) at H
    simp only [Real.dist_eq] at hm ⊢
    have a := abs_sub_le (h x) (radialSmoothMean R (q (ψ n)) x) (q (ψ n) x)
    rw [abs_sub_comm (radialSmoothMean R (q (ψ n)) x) (q (ψ n) x)] at a
    linarith [H.trans_lt hsmall,hm x hx]
  refine ⟨ψ,hψ,h,han,hharm,hval,?_⟩
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε he
  let r := R/8
  have hr : 0<r := by dsimp [r]; positivity
  let A := 2*(surfaceMass/r)/(surfaceMass/2)
  let B := 4*Real.sqrt r*(surfaceMass/2)^(3/4:ℝ)/(surfaceMass/2)
  have hA : 0≤A := by dsimp [A]; positivity
  have hB : 0≤B := by dsimp [B]; positivity
  let δ := ε/(2*(A+B+1))
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hδε : (A+B)*δ<ε := by
    dsimp [δ]
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ (by positivity : 0<2*(A+B+1))).2
    nlinarith [mul_nonneg he.le hA,mul_nonneg he.le hB]
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hval δ hδ,
    (tendsto_order.1 (hE.comp hψ.tendsto_atTop)).2 δ hδ] with n hv hsrcn x hx
  have subA : ball x (R/4)⊆ball c (R/2) := by
    intro y hy
    rw [mem_ball] at hy ⊢
    linarith [dist_triangle y x c,mem_closedBall.mp hx]
  have subB : closedBall x r⊆closedBall c (R/2) := by
    intro y hy
    rw [mem_closedBall] at hy ⊢
    dsimp [r] at hy
    linarith [dist_triangle y x c,mem_closedBall.mp hx]
  have subC : ball x r⊆ball c (2*R) :=
    (ball_subset_ball (by dsimp [r]; linarith : r≤R/4)).trans
      (subA.trans (ball_subset_ball (by linarith)))
  let w (y : Plane) := q (ψ n) y-h y
  have hw : ContDiffOn ℝ ∞ w (ball x (R/4)) :=
    (hq (ψ n)).contDiffOn.sub (hsmooth.mono subA)
  have hbd (y : Plane) (hy : y∈closedBall x r) : |w y|≤δ := by
    simpa [w,Real.dist_eq,abs_sub_comm] using (hv y (subB hy)).le
  have hgrad := signed_poisson_fderiv_bound hr (by dsimp [r]; linarith : r<R/4) hw hbd
  have hLap (y : Plane) (hy : y∈ball x r) :
      Laplacian.laplacian w y=Laplacian.laplacian (q (ψ n)) y := by
    have hy' : y∈ball c (R/2) := subA (ball_subset_ball (by dsimp [r];linarith) hy)
    have h1 : ContDiffAt ℝ 2 (q (ψ n)) y := ((hq (ψ n)).of_le (by simp)).contDiffAt
    have h2 : ContDiffAt ℝ 2 h y := (hharm y hy').1
    have hz : Laplacian.laplacian h y=0 := (hharm y hy').2.eq_of_nhds
    change Laplacian.laplacian (q (ψ n)-h) y=_
    rw [h1.laplacian_sub h2,hz,sub_zero]
  have hmass : diskFourthNorm (Laplacian.laplacian w) x r≤E (ψ n) := by
    have e : diskFourthNorm (Laplacian.laplacian w) x r=
        diskFourthNorm (Laplacian.laplacian (q (ψ n))) x r := by
      unfold diskFourthNorm
      congr 1
      apply setIntegral_congr_fun measurableSet_ball
      intro y hy
      change |Laplacian.laplacian w y|^(4:ℝ)=|Laplacian.laplacian (q (ψ n)) y|^(4:ℝ)
      rw [hLap y hy]
    rw [e]
    exact diskFourthNorm_mono_of_continuous (laplacian_continuous (hq (ψ n))) subC
  have hnorm : ‖fderiv ℝ w x‖≤A*δ+B*E (ψ n) := by
    refine hgrad.trans ?_
    have hcoef : 0≤2*Real.sqrt r*(surfaceMass/2)^(3/4:ℝ) := by positivity
    have hp : 0≤surfaceMass/2 := (div_pos surfaceMass_pos (by norm_num)).le
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (add_le_add (le_refl (surfaceMass*δ/r)) (mul_le_mul_of_nonneg_left hmass hcoef)) hp)
      (show (0:ℝ)≤2 by norm_num)).trans_eq ?_
    dsimp [A,B]
    ring
  have hDx : fderiv ℝ w x=fderiv ℝ (q (ψ n)) x-fderiv ℝ h x :=
    fderiv_sub ((hq (ψ n)).differentiable (by simp) x)
      ((hharm x (closedBall_subset_ball (by linarith) hx)).1.differentiableAt (by norm_num))
  rw [dist_eq_norm,norm_sub_rev,← hDx]
  have hle : A*δ+B*E (ψ n)≤(A+B)*δ := by
    calc
      _ ≤ A*δ+B*δ := add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hsrcn.le hB)
      _ = _ := by ring
  exact (hnorm.trans hle).trans_lt hδε

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
