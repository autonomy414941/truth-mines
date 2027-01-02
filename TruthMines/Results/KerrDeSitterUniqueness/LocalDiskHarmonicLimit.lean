/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskMollifiedCompactness
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic

/-! # Local harmonic subsequence limit

Vanishing actual Laplacian mass forces the limit of the true mollified
two-jets to have zero Laplacian. The argument is for an actual subsequence,
on a strictly interior disk, with no assumed elliptic regularity of its
limit.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Metric Filter MeasureTheory ContinuousLinearMap
open scoped Topology ContDiff
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

theorem diskTwoJet_uniform_components {s : Set Plane} {u : ℕ→Plane→ℝ}
    {H : Plane→DiskTwoJet}
    (hu : TendstoUniformlyOn (fun n => diskTwoJet (u n)) H atTop s) :
    TendstoUniformlyOn u (fun x => (H x).1) atTop s ∧
      TendstoUniformlyOn (fun n => fderiv ℝ (u n)) (fun x => (H x).2.1) atTop s ∧
      TendstoUniformlyOn (fun n => fderiv ℝ (fderiv ℝ (u n))) (fun x => (H x).2.2) atTop s := by
  have hu' := (Metric.tendstoUniformlyOn_iff (α:=DiskTwoJet)).mp hu
  refine ⟨(Metric.tendstoUniformlyOn_iff (α:=ℝ)).2 ?_,
    (Metric.tendstoUniformlyOn_iff (α:=DiskJet1)).2 ?_,
    (Metric.tendstoUniformlyOn_iff (α:=DiskJet2)).2 ?_⟩ <;>
    intro ε hε <;> filter_upwards [hu' ε hε] with n hn x hx
  all_goals
    have hh := hn x hx
    rw [diskTwoJet,Prod.dist_eq,Prod.dist_eq,max_lt_iff,max_lt_iff] at hh
  · exact hh.1
  · exact hh.2.1
  · exact hh.2.2

theorem diskTwoJet_limit_identifies {s : Set Plane} (hs : IsOpen s)
    {u : ℕ→Plane→ℝ} {H : Plane→DiskTwoJet}
    (hu : ∀ n, ContDiffOn ℝ ∞ (u n) s)
    (hH : ContinuousOn H s)
    (hlim : TendstoUniformlyOn (fun n => diskTwoJet (u n)) H atTop s) :
    let h := fun x => (H x).1
    ContDiffOn ℝ 2 h s ∧ EqOn (fderiv ℝ h) (fun x => (H x).2.1) s ∧
      EqOn (fderiv ℝ (fderiv ℝ h)) (fun x => (H x).2.2) s := by
  let h := fun x => (H x).1
  let h₁ := fun x => (H x).2.1
  let h₂ := fun x => (H x).2.2
  obtain ⟨hlim₀,hlim₁,hlim₂⟩ := diskTwoJet_uniform_components hlim
  have hcd₁ (n : ℕ) : ContDiffOn ℝ ∞ (fderiv ℝ (u n)) s :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen hs).mp (hu n)).2
  have hd₀ (x : Plane) (hx : x∈s) : HasFDerivAt h (h₁ x) x :=
    hasFDerivAt_of_tendstoUniformlyOn hs hlim₁
      (fun n y hy => ((hu n).differentiableOn (by simp) y hy).differentiableAt (hs.mem_nhds hy) |>.hasFDerivAt)
      (fun y hy => hlim₀.tendsto_at hy) hx
  have hd₁ (x : Plane) (hx : x∈s) : HasFDerivAt h₁ (h₂ x) x :=
    hasFDerivAt_of_tendstoUniformlyOn hs hlim₂
      (fun n y hy => ((hcd₁ n).differentiableOn (by simp) y hy).differentiableAt (hs.mem_nhds hy) |>.hasFDerivAt)
      (fun y hy => hlim₁.tendsto_at hy) hx
  have he₁ : EqOn (fderiv ℝ h) h₁ s := fun x hx => (hd₀ x hx).fderiv
  have he₂ : EqOn (fderiv ℝ (fderiv ℝ h)) h₂ s := by
    intro x hx
    have he : fderiv ℝ h =ᶠ[𝓝 x] h₁ := by
      filter_upwards [hs.mem_nhds hx] with y hy
      exact he₁ hy
    rw [he.fderiv_eq,(hd₁ x hx).fderiv]
  refine ⟨?_,he₁,he₂⟩
  have hcont₂ : ContinuousOn h₂ s := hH.snd.snd
  have hh₁ : ContDiffOn ℝ 1 h₁ s := by
    rw [show (1:ℕ∞ω) = 0+1 by simp, contDiffOn_succ_iff_fderiv_of_isOpen hs]
    refine ⟨fun x hx => (hd₁ x hx).differentiableAt.differentiableWithinAt,by simp,?_⟩
    exact (contDiffOn_zero.mpr hcont₂).congr (fun x hx => (hd₁ x hx).fderiv)
  rw [show (2:ℕ∞ω) = 1+1 by norm_num,contDiffOn_succ_iff_fderiv_of_isOpen hs]
  exact ⟨fun x hx => (hd₀ x hx).differentiableAt.differentiableWithinAt,by simp,hh₁.congr he₁⟩

theorem diskTwoJet_trace_continuous :
    Continuous (fun H : DiskJet2 => ∑ i : Fin 2,
      H (EuclideanSpace.basisFun (Fin 2) ℝ i) (EuclideanSpace.basisFun (Fin 2) ℝ i)) := by
  apply continuous_finsetSum
  intro i _
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin 2) ℝ i)).continuous.comp
    (ContinuousLinearMap.apply ℝ DiskJet1 (EuclideanSpace.basisFun (Fin 2) ℝ i)).continuous

theorem radialSmoothMean_local_harmonic_subseq {R M : ℝ} (hR : 0<R) (hM : 0≤M)
    (c : Plane) (q : ℕ→Plane→ℝ)
    (hq : ∀ n, ContDiffOn ℝ ∞ (q n) (ball c (3*R)))
    (hmass : ∀ n, (∫ y in ball c (2*R),|q n y|)≤M)
    (hneg : ∀ n y, y∈ball c (3*R)→Laplacian.laplacian (q n) y≤0)
    (hsource : Tendsto (fun n => ∫ y in ball c (2*R), -Laplacian.laplacian (q n) y)
      atTop (𝓝 0)) :
    ∃ ψ : ℕ→ℕ, StrictMono ψ ∧ ∃ h : Plane→ℝ,
      ContinuousOn h (closedBall c (R/2)) ∧
      InnerProductSpace.HarmonicOnNhd h (ball c (R/2)) ∧
      TendstoUniformlyOn (fun n => radialSmoothMean R (q (ψ n))) h atTop
        (closedBall c (R/2)) := by
  obtain ⟨ψ,hψ,H,hH,hlim⟩ := radialSmoothMean_local_jet_subseq hR hM c q hq hmass
  let u (n : ℕ) := radialSmoothMean R (q (ψ n))
  let h (x : Plane) := (H x).1
  let U := ball c (R/2)
  let K := closedBall c (R/2)
  have hUK : U⊆K := ball_subset_closedBall
  have hUR : U⊆ball c R := ball_subset_ball (by linarith)
  obtain ⟨C,hC,hb⟩ := radialSmoothMean_local_derivative_bounds hR
  have hu (n : ℕ) : ContDiffOn ℝ ∞ (u n) U := ((hb _ _ (hq (ψ n))).1).mono hUR
  have hH' : ContinuousOn H U := hH.mono hUK
  have hl : TendstoUniformlyOn (fun n => diskTwoJet (u n)) H atTop U := hlim.mono hUK
  obtain ⟨hh,_,he₂⟩ := diskTwoJet_limit_identifies isOpen_ball hu hH' hl
  obtain ⟨hv,_,hv₂⟩ := diskTwoJet_uniform_components hlim
  obtain ⟨D,hD,hDle⟩ := radialSmoothMean_local_laplacian_bound hR
  have hsource' := hsource.comp hψ.tendsto_atTop
  have hsourceabs (n : ℕ) :
      (∫ y in ball c (2*R),|Laplacian.laplacian (q (ψ n)) y|)=
        ∫ y in ball c (2*R),-Laplacian.laplacian (q (ψ n)) y := by
    apply setIntegral_congr_fun measurableSet_ball
    intro y hy
    exact abs_of_nonpos (hneg _ _ (ball_subset_ball (by linarith) hy))
  have hzero (x : Plane) (hx : x∈U) : Laplacian.laplacian h x=0 := by
    have hlt : Tendsto (fun n => Laplacian.laplacian (u n) x) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_abs_tendsto_zero]
      refine squeeze_zero (g:=fun n => D*(∫ y in ball c (2*R),-Laplacian.laplacian (q (ψ n)) y))
        (fun _ => abs_nonneg _) (fun n => ?_) ?_
      · simpa [u,hsourceabs n] using hDle (q (ψ n)) c (hq (ψ n)) x (hUR hx)
      · simpa [Function.comp_def] using hsource'.const_mul D
    have ht := diskTwoJet_trace_continuous.continuousAt.tendsto.comp (hv₂.tendsto_at (hUK hx))
    have ht' : Tendsto (fun n => Laplacian.laplacian (u n) x) atTop
        (𝓝 (Laplacian.laplacian h x)) := by
      simpa only [Function.comp_def,← diskLaplacian_trace,← he₂ hx] using ht
    exact tendsto_nhds_unique ht' hlt
  refine ⟨ψ,hψ,h,hH.fst,?_ ,hv⟩
  intro x hx
  refine ⟨hh.contDiffAt (isOpen_ball.mem_nhds hx),?_⟩
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy
  exact hzero y hy

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
