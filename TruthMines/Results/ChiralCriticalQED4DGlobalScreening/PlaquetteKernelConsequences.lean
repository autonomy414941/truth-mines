/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.PlaquetteIsotropicEnergy

/-! # Pointwise and plane-wise bounds of the stationary kernel -/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open MeasureTheory Finset
open TruthMines.Core.MeasureTheory.GaugeTheory

theorem stationaryPlaquetteKernel_sameAxis_zero (μ : Measure PlaquetteConfigZ4)
    (hA : ∀ x i j,∀ᵐ F ∂μ,F x j i= -F x i j) (i : Fin 4) (z : SiteZ4) :
    stationaryPlaquetteKernel μ i i i i z=0 := by
  unfold stationaryPlaquetteKernel
  calc
    _ = ∫ F,(0:ℝ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hA z i i] with F hF
      have h : F z i i=0 := by linarith
      rw [h,zero_mul]
    _ = 0 := integral_zero _ _

theorem stationaryPlaquetteKernel_diagonal_le_half (μ : Measure PlaquetteConfigZ4)
    (hA : ∀ x i j,∀ᵐ F ∂μ,F x j i= -F x i j)
    (hQ : ∀ supp c,plaquetteKernelQuadratic (stationaryPlaquetteKernel μ) supp c≤freeMaxwellZ4QuadraticForm supp c)
    (i j : Fin 4) :
    stationaryPlaquetteKernel μ i j i j 0≤1/2 := by
  by_cases h : i=j
  · subst j; rw [stationaryPlaquetteKernel_sameAxis_zero μ hA]; norm_num
  · have hq := hQ {0} (planePlaquetteTest i j (fun _ ↦ 1))
    rw [freeMaxwellZ4QuadraticForm_singleton h,plaquetteKernelQuadratic_plane] at hq
    simpa using hq

theorem stationaryPlaquetteKernel_plane (μ : Measure PlaquetteConfigZ4)
    (hA : ∀ x i j,∀ᵐ F ∂μ,F x j i= -F x i j)
    (hQ : ∀ supp c,0≤plaquetteKernelQuadratic (stationaryPlaquetteKernel μ) supp c ∧
      plaquetteKernelQuadratic (stationaryPlaquetteKernel μ) supp c≤freeMaxwellZ4QuadraticForm supp c)
    (i j : Fin 4) (supp : Finset SiteZ4) (g : SiteZ4→ℝ) :
    0≤∑ x∈supp,∑ y∈supp,g x*g y*stationaryPlaquetteKernel μ i j i j (x-y) ∧
      (∑ x∈supp,∑ y∈supp,g x*g y*stationaryPlaquetteKernel μ i j i j (x-y))≤∑ x∈supp,(g x)^2 := by
  by_cases h : i=j
  · subst j
    simp_rw [stationaryPlaquetteKernel_sameAxis_zero μ hA,mul_zero,Finset.sum_const_zero]
    exact ⟨le_rfl,Finset.sum_nonneg fun _ _ ↦ sq_nonneg _⟩
  · have hq := hQ supp (planePlaquetteTest i j g)
    rw [plaquetteKernelQuadratic_plane] at hq
    exact ⟨hq.1,hq.2.trans (freeMaxwellZ4QuadraticForm_plane_le supp g h)⟩

theorem stationaryPlaquetteKernel_box (μ : Measure PlaquetteConfigZ4)
    (hA : ∀ x i j,∀ᵐ F ∂μ,F x j i= -F x i j)
    (hQ : ∀ supp c,0≤plaquetteKernelQuadratic (stationaryPlaquetteKernel μ) supp c ∧
      plaquetteKernelQuadratic (stationaryPlaquetteKernel μ) supp c≤freeMaxwellZ4QuadraticForm supp c)
    (i j : Fin 4) (R : ℕ) :
    0≤(1/((2*(R:ℝ)+1)^8))*∑ x∈hypercubeBoxZ4 R,∑ y∈hypercubeBoxZ4 R,
      stationaryPlaquetteKernel μ i j i j (x-y) ∧
    (1/((2*(R:ℝ)+1)^8))*∑ x∈hypercubeBoxZ4 R,∑ y∈hypercubeBoxZ4 R,
      stationaryPlaquetteKernel μ i j i j (x-y)≤(1/2:ℝ)/((2*(R:ℝ)+1)^4) := by
  by_cases h : i=j
  · subst j
    simp_rw [stationaryPlaquetteKernel_sameAxis_zero μ hA,Finset.sum_const_zero,mul_zero]
    exact ⟨le_rfl,by positivity⟩
  · have hq := hQ (hypercubeBoxZ4 R) (planePlaquetteTest i j (fun _ ↦ 1))
    rw [plaquetteKernelQuadratic_plane,freeMaxwellZ4QuadraticForm_box R h] at hq
    simp only [one_mul] at hq
    refine ⟨mul_nonneg (by positivity) hq.1,?_⟩
    refine (mul_le_mul_of_nonneg_left hq.2 (by positivity)).trans_eq ?_
    have hn : (2*(R:ℝ)+1)≠0 := by positivity
    field_simp [hn]

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
