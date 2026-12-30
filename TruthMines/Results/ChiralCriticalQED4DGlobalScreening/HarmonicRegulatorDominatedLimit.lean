/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.HarmonicPolynomialAverages
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Removal of the vanishing harmonic regulator under the residual measure

After the actual linear harmonic splitting, the remaining positive
Maxwell measure is finite. A bounded observable times a finite
Fourier polynomial can be averaged over the spreading harmonic
Gaussian first. Dominated convergence removes the extra positive
quadratic regulator on all the other coordinates.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open MeasureTheory Filter
open scoped Topology ENNReal
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {ι Ω : Type*} [Fintype ι]
  [TopologicalSpace Ω] [FirstCountableTopology Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]

omit [MeasurableSpace Ω] [OpensMeasurableSpace Ω] in
private theorem continuous_innerAverage (ν : Measure (ι → ℝ)) [IsFiniteMeasure ν]
    (f : Ω → (ι → ℝ) → ℂ) (hf : Continuous (Function.uncurry f))
    (C : ℝ) (hC : ∀ z θ, ‖f z θ‖≤C) :
    Continuous (fun z ↦ ∫ θ, f z θ ∂ν) := by
  apply continuous_of_dominated (bound := fun _ ↦ C)
  · intro z
    exact (hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · intro z
    exact Filter.Eventually.of_forall (hC z)
  · exact integrable_const _
  · exact Filter.Eventually.of_forall fun θ ↦ hf.comp (continuous_id.prodMk continuous_const)

omit [FirstCountableTopology Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω] in
private theorem norm_innerAverage_le (ν : Measure (ι → ℝ)) [IsProbabilityMeasure ν]
    (f : Ω → (ι → ℝ) → ℂ) (hf : Continuous (Function.uncurry f))
    (C : ℝ) (hC : ∀ z θ, ‖f z θ‖≤C) (z : Ω) :
    ‖∫ θ, f z θ ∂ν‖≤C := by
  have hi : Integrable (f z) ν :=
    Integrable.of_bound (hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable C
      (Filter.Eventually.of_forall (hC z))
  calc
    _ ≤ ∫ θ, ‖f z θ‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ ∫ _θ : ι→ℝ, C ∂ν := integral_mono hi.norm (integrable_const _) (hC z)
    _ = _ := by simp

/-- The exact normalized Gaussian regulator limit after the
remaining finite positive measure has been fixed. -/
theorem harmonicRegulator_dominated_limit
    (μ : Measure Ω) [IsFiniteMeasure μ] (a : ι → ℝ) (ha : ∀ i, 0<a i)
    (r : Ω → ℝ) (hr : Continuous r) (hr0 : ∀ z, 0≤r z)
    (f : Ω → (ι → ℝ) → ℂ) (hf : Continuous (Function.uncurry f))
    (hpoly : ∀ z, f z ∈ harmonicPolynomialSpace (ι := ι))
    (C : ℝ) (_hC0 : 0≤C) (hC : ∀ z θ, ‖f z θ‖≤C) :
    Tendsto (fun n : ℕ ↦ ∫ z, (Real.exp (-r z/((n+1:ℕ):ℝ)) : ℂ) *
        (∫ θ, f z θ ∂spreadingModeMeasure a n) ∂μ) atTop
      (𝓝 (∫ z, ∫ θ, f z θ ∂fullAngleProduct ι ∂μ)) := by
  have hp (n : ℕ) : IsProbabilityMeasure (spreadingModeMeasure a n) :=
    spreadingModeMeasure_isProbability a ha n
  apply tendsto_integral_of_dominated_convergence (fun _ ↦ C)
  · intro n
    have h1 : Continuous (fun z ↦ (Real.exp (-r z/((n+1:ℕ):ℝ)) : ℂ)) :=
      Complex.continuous_ofReal.comp (Real.continuous_exp.comp (hr.neg.div_const _))
    exact (h1.mul (continuous_innerAverage _ f hf C hC)).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    exact Filter.Eventually.of_forall fun z ↦ by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
      have hreg : Real.exp (-r z/((n+1:ℕ):ℝ))≤1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hr0 z)) (by positivity))
      exact (mul_le_mul hreg (norm_innerAverage_le _ f hf C hC z) (norm_nonneg _) (by norm_num)).trans_eq (one_mul C)
  · exact Filter.Eventually.of_forall fun z ↦ by
      have ht : Tendsto (fun n : ℕ ↦ ((n+1:ℕ):ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
      have hi := tendsto_inv_atTop_zero.comp ht
      have hreg : Tendsto (fun n : ℕ ↦ (Real.exp (-r z/((n+1:ℕ):ℝ)) : ℂ)) atTop (𝓝 1) := by
        have hm := (tendsto_const_nhds (x := -r z) (f := atTop)).mul hi
        have he := Complex.continuous_ofReal.continuousAt.tendsto.comp (Real.continuous_exp.continuousAt.tendsto.comp hm)
        simpa only [Function.comp_def,← div_eq_mul_inv,mul_zero,Real.exp_zero,Complex.ofReal_one] using he
      simpa only [one_mul] using hreg.mul (harmonicPolynomial_gaussian_tendsto a ha (f z) (hpoly z))

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
