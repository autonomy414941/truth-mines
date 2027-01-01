/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.PlaquetteKernelQuadratic
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.BrillouinFejerWavepacket

/-! # Fejér comparisons for the actual stationary plaquette kernel

The frozen momentum-space expression is exactly the sum of two
real finite-support quadratic forms. The genuine Maxwell Fejér
limit therefore transports any two-sided covariance-form bounds
to the stated eventual momentum bounds.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset Filter Topology
open TruthMines.Core.MeasureTheory.GaugeTheory

theorem fejerMomentumPlaquetteZ4_eq_quadratic
    (S : Fin 4 → Fin 4 → Fin 4 → Fin 4 → SiteZ4 → ℝ)
    (R : ℕ) (q : Fin 4 → ℝ) (ω : Fin 4 → Fin 4 → ℝ) :
    fejerMomentumPlaquetteZ4 S R q ω =
      (plaquetteKernelQuadratic S (hypercubeBoxZ4 R)
          (fun x μ ν => ω μ ν*Real.cos (∑ γ,q γ*(x γ:ℝ)))+
       plaquetteKernelQuadratic S (hypercubeBoxZ4 R)
          (fun x μ ν => ω μ ν*Real.sin (∑ γ,q γ*(x γ:ℝ))))/(2*(R:ℝ)+1)^4 := by
  unfold fejerMomentumPlaquetteZ4 plaquetteKernelQuadratic
  rw [one_div,← div_eq_inv_mul]
  congr 1
  simp_rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro μ _
  apply Finset.sum_congr rfl
  intro ν _
  apply Finset.sum_congr rfl
  intro ρ _
  apply Finset.sum_congr rfl
  intro σ _
  simp only [Int.cast_sub,mul_sub,Finset.sum_sub_distrib,Real.cos_sub]
  ring

theorem fejerMomentumPlaquetteZ4_nonneg_of_quadratic
    (S : Fin 4 → Fin 4 → Fin 4 → Fin 4 → SiteZ4 → ℝ)
    (hPSD : ∀ supp c,0 ≤ plaquetteKernelQuadratic S supp c)
    (R : ℕ) (q : Fin 4 → ℝ) (ω : Fin 4 → Fin 4 → ℝ) :
    0 ≤ fejerMomentumPlaquetteZ4 S R q ω := by
  rw [fejerMomentumPlaquetteZ4_eq_quadratic]
  exact div_nonneg (add_nonneg (hPSD _ _) (hPSD _ _)) (by positivity)

theorem fejerMomentumPlaquetteZ4_upper_eventually
    (S : Fin 4 → Fin 4 → Fin 4 → Fin 4 → SiteZ4 → ℝ)
    (hUpper : ∀ supp c,plaquetteKernelQuadratic S supp c ≤ freeMaxwellZ4QuadraticForm supp c)
    (q : Fin 4 → ℝ) (ω : Fin 4 → Fin 4 → ℝ) (ε : ℝ)
    (hq : 0 < brillouinMomentumSq q) (hε : 0 < ε) :
    ∀ᶠ R in atTop,fejerMomentumPlaquetteZ4 S R q ω ≤ freeMaxwellSymbolZ4 q ω+ε := by
  have ht := freeMaxwellZ4QuadraticForm_wavepacket_tendsto q ω hq
  have he := (tendsto_order.mp ht).2 (freeMaxwellSymbolZ4 q ω+ε) (by linarith)
  filter_upwards [he] with R hR
  rw [fejerMomentumPlaquetteZ4_eq_quadratic]
  exact (div_le_div_of_nonneg_right (add_le_add (hUpper _ _) (hUpper _ _)) (by positivity)).trans hR.le

theorem fejerMomentumPlaquetteZ4_lower_eventually
    (S : Fin 4 → Fin 4 → Fin 4 → Fin 4 → SiteZ4 → ℝ) (z : ℝ)
    (hLower : ∀ supp c,z*freeMaxwellZ4QuadraticForm supp c ≤ plaquetteKernelQuadratic S supp c)
    (q : Fin 4 → ℝ) (ω : Fin 4 → Fin 4 → ℝ) (ε : ℝ)
    (hq : 0 < brillouinMomentumSq q) (hε : 0 < ε) :
    ∀ᶠ R in atTop,z*freeMaxwellSymbolZ4 q ω-ε ≤ fejerMomentumPlaquetteZ4 S R q ω := by
  have ht := (tendsto_const_nhds (x := z)).mul (freeMaxwellZ4QuadraticForm_wavepacket_tendsto q ω hq)
  have he := (tendsto_order.mp ht).1 (z*freeMaxwellSymbolZ4 q ω-ε) (by linarith)
  filter_upwards [he] with R hR
  rw [fejerMomentumPlaquetteZ4_eq_quadratic]
  refine hR.le.trans ?_
  rw [← mul_div_assoc,mul_add]
  exact div_le_div_of_nonneg_right (add_le_add (hLower _ _) (hLower _ _)) (by positivity)

theorem hasTwoSidedInfraredPlaquetteEquivalence_of_quadratic
    (S : Fin 4 → Fin 4 → Fin 4 → Fin 4 → SiteZ4 → ℝ) (z : ℝ)
    (hz : 0 < z) (hz₁ : z ≤ 1)
    (hLower : ∀ supp c,z*freeMaxwellZ4QuadraticForm supp c ≤ plaquetteKernelQuadratic S supp c) :
    HasTwoSidedInfraredPlaquetteEquivalence S z := by
  refine ⟨hz,hz₁,?_,?_⟩
  · intro supp c
    exact hLower supp c
  · intro q ω ε hq hε
    exact fejerMomentumPlaquetteZ4_lower_eventually S z hLower q ω ε hq hε

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
