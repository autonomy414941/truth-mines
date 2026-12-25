/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.WishartEmpirical
public import TruthMines.Core.Probability.FreeProbability.CompactMomentConvergence

/-! # Marchenko–Pastur theorem (almost sure weak law)

The empirical eigenvalue probability measures of the actual rectangular
complex Gaussian sample covariance matrices converge almost surely to the
Marchenko–Pastur probability measure in the weak probability topology.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped Topology
namespace TruthMines.Core.Probability.GaussianWick.Wishart
open TruthMines.Core.Probability.FreeProbability
open MarchenkoPastur

def mpProbability (r : ℝ) (hr : 0≤r) : ProbabilityMeasure ℝ :=
  ⟨mpLaw r,mpLaw_probability hr⟩

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The classical Marchenko–Pastur theorem for genuine rectangular
complex Gaussian sample covariance matrices, including limiting aspect
ratio zero. All eigenvalues are counted with multiplicity, and no
independence across matrix sizes is required. -/
theorem marchenko_pastur_weak_almostSure (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m : ℕ→ℕ) (Z : ∀ N : ℕ,Ω→(Fin (N+1)×Fin (m N)→ℂ))
    (hZ : RectangularGaussianMarginals μ m Z) (rate : ℝ) (hRate : 0≤rate)
    (hRatio : Tendsto (fun N : ℕ=>(m N:ℝ)/(N+1)) atTop (𝓝 rate)) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun N : ℕ=>wishartEmpirical (N+1) (m N) (Z N ω)) atTop
        (𝓝 (mpProbability (Real.sqrt rate) (Real.sqrt_nonneg rate))) := by
  let r := Real.sqrt rate
  have hr : 0≤r := Real.sqrt_nonneg rate
  have hRate' : Tendsto (fun N : ℕ=>(m N:ℝ)/(N+1)) atTop (𝓝 (r^2)) := by
    simpa [r,Real.sq_sqrt hRate] using hRatio
  filter_upwards [wishart_moments_almostSure μ m Z hZ r hr hRate'] with ω hω
  let ν : ℕ→ProbabilityMeasure ℝ := fun N=>wishartEmpirical (N+1) (m N) (Z N ω)
  let ν₀ := mpProbability r hr
  let L := (r+1)^2
  have hL : 1≤L := by unfold L; nlinarith
  have hpos (N : ℕ) : ∀ᵐ x ∂(ν N : Measure ℝ),0≤x := wishartEmpirical_nonnegative _ _ _
  have hsupp : ∀ᵐ x ∂(ν₀ : Measure ℝ),x∈Set.Icc 0 L := by
    change ∀ᵐ x ∂mpLaw r,x∈Set.Icc 0 L
    filter_upwards [mpLaw_supported hr] with x hx
    rcases hx with hx|hx
    · change x=0 at hx
      subst x
      exact ⟨le_rfl,by positivity⟩
    · exact ⟨(sq_nonneg _).trans hx.1,hx.2⟩
  have hI (N k : ℕ) : Integrable (fun x : ℝ=>x^k) (ν N : Measure ℝ) :=
    empiricalEigenvalues_integrable _ _ _ _
  have hI₀ (k : ℕ) : Integrable (fun x : ℝ=>x^k) (ν₀ : Measure ℝ) := mpLaw_integrable_pow hr k
  have hMom (k : ℕ) : Tendsto (fun N : ℕ=>∫ x : ℝ,x^k ∂(ν N : Measure ℝ)) atTop
      (𝓝 (∫ x : ℝ,x^k ∂(ν₀ : Measure ℝ))) := by
    have he (N : ℕ) : wishartMoment (N+1) (m N) k (Z N ω)=
        Complex.ofReal (∫ x : ℝ,x^k ∂(ν N : Measure ℝ)) := (wishartEmpirical_moment _ _ _ _).symm
    have h := hω k
    simp_rw [he] at h
    have ht := (Complex.continuous_re.tendsto _).comp h
    simpa [Function.comp_def,ν₀,mpProbability] using ht
  exact weak_of_nonnegative_moments ν ν₀ L hL hpos hsupp hI hI₀ hMom

end TruthMines.Core.Probability.GaussianWick.Wishart
