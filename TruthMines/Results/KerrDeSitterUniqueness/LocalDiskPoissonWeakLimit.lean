/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskWeakSchauderGreen
public import Mathlib.Topology.UniformSpace.UniformApproximation

/-! # Passage to the actual weak planar Poisson equation

Uniform convergence of functions and of their genuine Laplacians
on an interior closed disk passes the Green test identity to the
limit. Each smooth equation is localized by the existing smooth
extension; the test and its Laplacian vanish outside that disk.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
open TruthMines.Core.Analysis.EllipticRegularity
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

private theorem integral_weighted_uniform_limit {K:Set Plane} (hK:IsCompact K)
    (q:ℕ→Plane→ℝ) (u g:Plane→ℝ) (hg:Continuous g) (hs:tsupport g⊆K)
    (hq:∀ᶠ n in atTop,ContinuousOn (q n) K)
    (hlim:TendstoUniformlyOn q u atTop K) :
    Tendsto (fun n=>∫ x,q n x*g x) atTop (𝓝 (∫ x,u x*g x)) := by
  have hu := hlim.continuousOn hq.frequently
  have hz (x:Plane) (hx:x∉K): g x=0 := image_eq_zero_of_notMem_tsupport (fun h=>hx (hs h))
  have eq (v:Plane→ℝ) : (∫ x in K,v x*g x)=∫ x,v x*g x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx=>by rw [hz x hx,mul_zero])
  have hGc : HasCompactSupport g := hK.of_isClosed_subset isClosed_closure hs
  obtain ⟨B,hB⟩ := hGc.exists_bound_of_continuous hg
  let C := max B 1
  have hC : 0<C := (by norm_num : (0:ℝ)<1).trans_le (le_max_right _ _)
  have hCb (x:Plane) : |g x|≤C :=
    (by simpa [Real.norm_eq_abs] using hB x : |g x|≤B).trans (le_max_left _ _)
  let V := (volume:Measure Plane).real K
  have hV : 0≤V := measureReal_nonneg
  have hfinite : (volume:Measure Plane) K<⊤ := hK.measure_lt_top
  have hi : IntegrableOn (fun x=>u x*g x) K :=
    (hu.mul hg.continuousOn).integrableOn_compact hK
  rw [Metric.tendsto_nhds]
  intro ε he
  let δ:=ε/(C*V+1)
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hε : δ*C*V<ε := by
    dsimp [δ]
    rw [show ε/(C*V+1)*C*V=(ε*(C*V))/(C*V+1) by ring]
    exact (div_lt_iff₀ (by positivity : 0<C*V+1)).2 (by linarith)
  filter_upwards [hq,Metric.tendstoUniformlyOn_iff.mp hlim δ hδ] with n hn hclose
  have hj : IntegrableOn (fun x=>q n x*g x) K :=
    (hn.mul hg.continuousOn).integrableOn_compact hK
  rw [dist_eq_norm,←eq (q n),←eq u,←integral_sub hj hi]
  have e : (fun x=>q n x*g x-u x*g x)=fun x=>(q n x-u x)*g x := by funext x; ring
  rw [e]
  refine (norm_setIntegral_le_of_norm_le_const hfinite (C:=δ*C) (fun x hx=>?_)).trans_lt hε
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul (by simpa [Real.dist_eq,abs_sub_comm] using (hclose x hx).le)
    (hCb x) (abs_nonneg _) hδ.le

/-- Genuine weak Poisson identity under local uniform value and source
convergence. No second derivative of the limit is assumed. -/
theorem weak_poisson_of_uniform_source_limit {R:ℝ} (hR:0<R) (c:Plane)
    (q:ℕ→Plane→ℝ) (u f:Plane→ℝ)
    (hq:∀ᶠ n in atTop,ContDiffOn ℝ ∞ (q n) (ball c (2*R)))
    (hval:TendstoUniformlyOn q u atTop (closedBall c R))
    (hsrc:TendstoUniformlyOn (fun n=>Laplacian.laplacian (q n)) f atTop (closedBall c R)) :
    ∀ φ,IsSmoothTestOn (ball c R) φ→
      (∫ x,u x*Laplacian.laplacian φ x)=∫ x,f x*φ x := by
  intro φ hφ
  let K := closedBall c R
  have hK : IsCompact K := isCompact_closedBall _ _
  have hsup : tsupport φ⊆K := hφ.2.2.trans ball_subset_closedBall
  have hsupΔ : tsupport (Laplacian.laplacian φ)⊆K :=
    (weakSchauder_laplacian_tsupport_subset φ).trans hsup
  have φ2 : ContDiff ℝ 2 φ := hφ.1.of_le (by simp)
  have hcq : ∀ᶠ n in atTop,ContinuousOn (q n) K :=
    hq.mono fun _ hn=>hn.continuousOn.mono (closedBall_subset_ball (by linarith))
  have hcΔ : ∀ᶠ n in atTop,ContinuousOn (Laplacian.laplacian (q n)) K := by
    filter_upwards [hq] with n hn
    obtain ⟨v,hv,_,he⟩ := exists_smooth_disk_extension
      (by positivity : 0<3*R/2) (by linarith : 3*R/2<2*R) hn
    have hKsub : K⊆ball c (3*R/2) := closedBall_subset_ball (by linarith : R<3*R/2)
    have hc : ContinuousOn (Laplacian.laplacian v) K := (laplacian_continuous hv).continuousOn
    exact hc.congr (fun x hx=>(he (hKsub hx)).symm)
  have L := integral_weighted_uniform_limit hK q u (Laplacian.laplacian φ)
    (weakSchauder_laplacian_continuous φ2) hsupΔ hcq hval
  have H := integral_weighted_uniform_limit hK (fun n=>Laplacian.laplacian (q n)) f φ
    hφ.continuous hsup hcΔ hsrc
  have e : (fun n=>∫ x,q n x*Laplacian.laplacian φ x)=ᶠ[atTop]
      (fun n=>∫ x,Laplacian.laplacian (q n) x*φ x) := by
    filter_upwards [hq] with n hn
    obtain ⟨v,hv,he,hlap⟩ := exists_smooth_disk_extension
      (by positivity : 0<3*R/2) (by linarith : 3*R/2<2*R) hn
    have e₀ : (∫ x,q n x*Laplacian.laplacian φ x)=∫ x,v x*Laplacian.laplacian φ x := by
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx:x∈K
      · rw [he (closedBall_subset_closedBall (by linarith : R≤3*R/2) hx)]
      · rw [image_eq_zero_of_notMem_tsupport (fun h=>hx (hsupΔ h)),mul_zero,mul_zero]
    have e₁ : (∫ x,Laplacian.laplacian (q n) x*φ x)=∫ x,Laplacian.laplacian v x*φ x := by
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx:x∈K
      · rw [hlap (closedBall_subset_ball (by linarith : R<3*R/2) hx)]
      · rw [image_eq_zero_of_notMem_tsupport (fun h=>hx (hsup h)),mul_zero,mul_zero]
    rw [e₀,e₁]
    exact weakSchauder_integral_green_second (hv.of_le (by simp)) φ2 hφ.2.1
  exact tendsto_nhds_unique_of_eventuallyEq L H e

/-- Exhausted-plane form of the same weak test identity. Every genuine
compact test is contained in some disk with the required uniform
convergences. -/
theorem global_weak_poisson_of_uniform_source_limit (q:ℕ→Plane→ℝ) (u f:Plane→ℝ)
    (hq:∀R:ℝ,0<R→∀ᶠ n in atTop,ContDiffOn ℝ ∞ (q n) (ball 0 (2*R)))
    (hval:∀R:ℝ,0<R→TendstoUniformlyOn q u atTop (closedBall 0 R))
    (hsrc:∀R:ℝ,0<R→TendstoUniformlyOn (fun n=>Laplacian.laplacian (q n)) f atTop (closedBall 0 R)) :
    ∀ φ,IsSmoothTestOn (univ:Set Plane) φ→
      (∫ x,u x*Laplacian.laplacian φ x)=∫ x,f x*φ x := by
  intro φ hφ
  obtain ⟨B,hB⟩ := hφ.2.1.isBounded.subset_ball (0:Plane)
  let R := max B 1
  have hR : 0<R := (by norm_num : (0:ℝ)<1).trans_le (le_max_right _ _)
  have ht : IsSmoothTestOn (ball (0:Plane) R) φ :=
    ⟨hφ.1,hφ.2.1,hB.trans (ball_subset_ball (le_max_left _ _))⟩
  exact weak_poisson_of_uniform_source_limit hR 0 q u f (hq R hR) (hval R hR) (hsrc R hR) φ ht

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
