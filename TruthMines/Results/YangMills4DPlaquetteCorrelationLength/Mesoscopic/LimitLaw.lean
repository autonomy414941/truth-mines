module

public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.Mesoscopic.Squeezing

/-!
# Resolving the unsmeared axial correlation

Use one averaging block just before the target lag and another just
after it. Time reflection positivity orders the actual correlations.
Both averaged free expressions have the same exact limit. No relative
pointwise estimate of the coupling error is assumed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic

open MeasureTheory Filter
open scoped Topology

open TruthMines.Core.MeasureTheory.GaugeTheory

variable {N : ℕ} {β : ℕ → ℝ} {r d : ℕ → ℕ}
    {μ : ℕ → ProbabilityMeasure (InfiniteGaugeConfig N)}

private theorem averaged_limit (hN : 2 ≤ N) (h : Scale β r)
    (hμ : ∀ k, IsEvenTimePeriodicLimit N (β k) (μ k))
    (hd : ∀ᶠ k in atTop, r k ≤ d k + 2 * width (β k) (r k) ∧ d k ≤ r k) :
    Tendsto (fun k => (r k : ℝ) ^ 8 * blockMean (plaquetteAxialCorrelator (β k) (μ k))
      (d k) (width (β k) (r k))) atTop (𝓝 (amplitude N)) := by
  obtain ⟨C, _, he⟩ := wilson_axial hN
  have hh := h.block_error.const_mul C
  rw [mul_zero] at hh
  have herr : Tendsto (fun k => (r k : ℝ) ^ 8 *
      (blockMean (plaquetteAxialCorrelator (β k) (μ k)) (d k) (width (β k) (r k)) -
        blockMean (suNFreeMaxwellWickCovariance N) (d k) (width (β k) (r k)))) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hh
    filter_upwards [h.weak.eventually he, hd, h.width_le, h.width_rate, h.fits]
      with k hk hdk hm hs hf
    rw [sub_zero, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (r k : ℝ) ^ 8)]
    rw [mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (hk (hμ k) (width_pos _ _) hs (by omega)) (by positivity)
  have ht := herr.add (wick_block_limit N h hd)
  rw [zero_add] at ht
  refine ht.congr fun k => ?_
  simp only [mul_sub, sub_add_cancel]

/-- Exact connected asymptotics along the growing axis. The full power
window reaches every c < 1/360. The estimate is uniform in the choice
of the infinite-volume measure at each β. -/
theorem axial_limit (hN : 2 ≤ N) (h : Scale β r)
    (hμ : ∀ k, IsEvenTimePeriodicLimit N (β k) (μ k)) :
    Tendsto (fun k => (r k : ℝ) ^ 8 * plaquetteAxialCorrelator (β k) (μ k) (r k))
      atTop (𝓝 (amplitude N)) := by
  let m := fun k => width (β k) (r k)
  let d := fun k => r k - 2 * m k
  have hl := averaged_limit hN h hμ (d := r) (Eventually.of_forall fun k => ⟨by omega, le_rfl⟩)
  have hu := averaged_limit hN h hμ (d := d) (Eventually.of_forall fun k => by unfold d m; omega)
  have ha : ∀ᶠ k in atTop, Antitone (plaquetteAxialCorrelator (β k) (μ k)) := by
    filter_upwards [h.weak.eventually (eventually_ge_atTop 0)] with k hk
    exact antitone_nat_of_succ_le (plaquetteAxialCorrelator_antitone_succ hk (hμ k))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [ha] with k hk
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mean_le (width_pos _ _) fun i j => hk (by omega)
  · filter_upwards [ha, h.width_le] with k hk hw
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mean_ge (width_pos _ _)
    intro i j
    apply hk
    have := i.isLt
    have := j.isLt
    unfold d m
    omega

end TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic
