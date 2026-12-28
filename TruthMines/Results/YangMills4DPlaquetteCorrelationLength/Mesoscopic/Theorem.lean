module

public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.Mesoscopic.LowEnergy

/-!
# Positive spectral weight in shrinking nonstationary bands

This statement is about the centered magnetic (1,2)-plaquette in a pure
four-dimensional periodic Wilson limit. Only the time period of the
approximating tori must be even. A band with lower energy endpoint zero is open there, so
the entire stationary subspace is excluded without assuming ergodicity.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic

open MeasureTheory Filter
open scoped Topology

open TruthMines.Core.MeasureTheory.GaugeTheory

/-- Spectral values with energies A/r < E ≤ B/r. -/
def band (r : ℕ) (A B : ℝ) : Set unitInterval :=
  {t | Real.exp (-B / (r : ℝ)) ≤ t.val ∧ t.val < Real.exp (-A / (r : ℝ))}

private theorem band_measure (ν : Measure unitInterval) [IsFiniteMeasure ν]
    {r : ℕ} (hr : 0 < r) {A B : ℝ} (h : A < B) :
    ν.real (band r A B) =
      ν.real {t : unitInterval | Real.exp (-B / (r : ℝ)) ≤ t.val} -
      ν.real {t : unitInterval | Real.exp (-A / (r : ℝ)) ≤ t.val} := by
  have hi : low r A ⊆ low r B := fun _ ht =>
    (Real.exp_le_exp.mpr (neg_le_neg h.le)).trans ht
  have he : band r A B = low r B \ low r A := by
    rw [low_eq hr, low_eq hr]
    ext t
    simp [band]
  rw [he, measureReal_sdiff hi (measurableSet_low r A), low_eq hr, low_eq hr]

/-- In every fixed positive interval in rescaled energy the spectral measure
of the centered plaquette vector has a strictly positive asymptotic coefficient.
In particular the limiting power law cannot be due to a fixed vector. -/
theorem positive_band_limit {N : ℕ} (hN : 2 ≤ N) {β : ℕ → ℝ} {r : ℕ → ℕ}
    (h : Scale β r) {μ : ℕ → ProbabilityMeasure (InfiniteGaugeConfig N)}
    (hμ : ∀ k, IsEvenTimePeriodicLimit N (β k) (μ k)) (hβ : ∀ k, 0 ≤ β k)
    {A B : ℝ} (hA : 0 ≤ A) (hAB : A < B) :
    0 < amplitude N * ((B ^ 8 - A ^ 8) / 40320) ∧
    Tendsto (fun k => (r k : ℝ) ^ 8 *
      (plaquetteMeasure (hμ k) (hβ k)).real (band (r k) A B))
      atTop (𝓝 (amplitude N * ((B ^ 8 - A ^ 8) / 40320))) := by
  constructor
  · exact mul_pos (amplitude_pos hN)
      (div_pos (sub_pos.mpr (pow_lt_pow_left₀ hAB hA (by decide))) (by norm_num))
  have ht := (low_energy_limit hN h hμ hβ (hA.trans hAB.le)).sub
    (low_energy_limit hN h hμ hβ hA)
  rw [sub_div, mul_sub]
  refine ht.congr' ?_
  filter_upwards [h.growing.eventually (eventually_gt_atTop 0)] with k hk
  rw [band_measure _ hk hAB, mul_sub]

end TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic
