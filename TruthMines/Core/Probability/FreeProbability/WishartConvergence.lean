/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.WishartVariance
public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten.HaarConjugationConvergence

/-! # Almost sure Marchenko–Pastur moments of rectangular Wishart matrices

The aspect ratio may converge to any nonnegative finite rate.
No independence between different dimensions is required.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Equiv Filter Topology MeasureTheory Matrix
open scoped BigOperators Topology
namespace TruthMines.Core.Probability.GaussianWick.Wishart
open scoped GaussianWick
open TruthMines.Core.Probability.FreeProbability.MarchenkoPastur
open TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The genuine Gaussian marginals for rectangular arrays of all sizes,
with arbitrary dependence between different dimensions. -/
def RectangularGaussianMarginals (μ : Measure Ω) (m : ℕ→ℕ)
    (Z : ∀ N : ℕ,Ω→(Fin (N+1)×Fin (m N)→ℂ)) : Prop :=
  ∀ N,MeasurePreserving (Z N) μ (iidComplexGaussian (Fin (N+1)×Fin (m N)))

theorem wishart_moments_almostSure (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m : ℕ→ℕ) (Z : ∀ N : ℕ,Ω→(Fin (N+1)×Fin (m N)→ℂ))
    (hZ : RectangularGaussianMarginals μ m Z) (r : ℝ) (hr : 0≤r)
    (hRatio : Tendsto (fun N : ℕ=>(m N:ℝ)/(N+1)) atTop (𝓝 (r^2))) :
    ∀ᵐ ω ∂μ,∀ k : ℕ,
      Tendsto (fun N : ℕ=>wishartMoment (N+1) (m N) k (Z N ω))
        atTop (𝓝 ((((∫ x : ℝ,x^k ∂mpLaw r):ℝ):ℂ))) := by
  classical
  apply ae_all_iff.2
  intro k
  let a (N : ℕ) := ∫ z,wishartMoment (N+1) (m N) k z ∂iidComplexGaussian (Fin (N+1)×Fin (m N))
  let f (N : ℕ) (ω : Ω) := wishartMoment (N+1) (m N) k (Z N ω)-a N
  let R := r^2+1
  let D : ℝ := (Fintype.card (FullPairing (Fin (2*k)⊕Fin (2*k))):ℝ)*R^(2*k)
  have hR : 1≤R := by unfold R; nlinarith
  have hI (N : ℕ) : Integrable (fun ω=>‖f N ω‖^2) μ :=
    (hZ N).integrable_comp_of_integrable (wishartMoment_centered_square (N+1) (m N) k).1
  have hRatio' : ∀ᶠ N : ℕ in atTop, (m N:ℝ)/(N+1)≤R := by
    filter_upwards [hRatio.eventually_lt_const (show r^2<R by unfold R; linarith)] with N h
    exact h.le
  have hB : ∀ᶠ N : ℕ in atTop,(∫ ω,‖f N ω‖^2 ∂μ)≤D/((N:ℝ)+1)^2 := by
    filter_upwards [hRatio'] with N hN
    let F := fun z : Fin (N+1)×Fin (m N)→ℂ=>‖wishartMoment (N+1) (m N) k z-a N‖^2
    have hme : Measurable F :=
      (((wishartMoment_continuous (N+1) (m N) k).sub continuous_const).norm.pow 2).measurable
    change (∫ ω,F (Z N ω) ∂μ)≤_
    have he : (∫ z,F z ∂iidComplexGaussian (Fin (N+1)×Fin (m N)))=
        ∫ ω,F (Z N ω) ∂μ := by
      rw [← (hZ N).map_eq,integral_map (hZ N).measurable.aemeasurable hme.aestronglyMeasurable]
    rw [← he]
    simpa [D,F,a,Nat.cast_add,Nat.cast_one] using wishartMoment_variance_bound (N+1) (m N) k R hR
      (by simpa using hN)
  filter_upwards [ae_tendsto_zero_of_sq_bound μ f hI D (by positivity) hB] with ω hw
  have ha := wishart_expected_limit m r hr hRatio k
  simpa [f,a] using hw.add ha

/-- The full Marchenko–Pastur theorem in moments for rectangular complex
Gaussian covariance matrices, stated directly in terms of the nonnegative
limiting aspect ratio (rather than its square root). -/
theorem marchenko_pastur_moments (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m : ℕ→ℕ) (Z : ∀ N : ℕ,Ω→(Fin (N+1)×Fin (m N)→ℂ))
    (hZ : RectangularGaussianMarginals μ m Z) (rate : ℝ) (hrate : 0≤rate)
    (hRatio : Tendsto (fun N : ℕ=>(m N:ℝ)/(N+1)) atTop (𝓝 rate)) :
    (∀ k : ℕ,
      Tendsto (fun N : ℕ=>∫ ω,wishartMoment (N+1) (m N) k (Z N ω) ∂μ)
        atTop (𝓝 ((((∫ x : ℝ,x^k ∂mpLaw (Real.sqrt rate)):ℝ):ℂ)))) ∧
      (∀ᵐ ω ∂μ,∀ k : ℕ,
        Tendsto (fun N : ℕ=>wishartMoment (N+1) (m N) k (Z N ω))
          atTop (𝓝 ((((∫ x : ℝ,x^k ∂mpLaw (Real.sqrt rate)):ℝ):ℂ)))) := by
  have hR : Tendsto (fun N : ℕ=>(m N:ℝ)/(N+1)) atTop (𝓝 ((Real.sqrt rate)^2)) := by
    rw [Real.sq_sqrt hrate]
    exact hRatio
  refine ⟨?_,wishart_moments_almostSure μ m Z hZ _ (Real.sqrt_nonneg _) hR⟩
  intro k
  have he (N : ℕ) : (∫ ω,wishartMoment (N+1) (m N) k (Z N ω) ∂μ)=
      ∫ z,wishartMoment (N+1) (m N) k z ∂iidComplexGaussian (Fin (N+1)×Fin (m N)) := by
    rw [← (hZ N).map_eq,integral_map (hZ N).measurable.aemeasurable
      (wishartMoment_continuous (N+1) (m N) k).aestronglyMeasurable]
  simp_rw [he]
  exact wishart_expected_limit m _ (Real.sqrt_nonneg _) hR k

end TruthMines.Core.Probability.GaussianWick.Wishart
