module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.TimeMomentUniqueness
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# From compact time moments to weak convergence

The measures have variable mass. Moment zero puts the tail of the
sequence in a compact set and every limit point has every stated moment.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic

open MeasureTheory Filter
open scoped Topology

open scoped NNReal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.CyclicSpectrum

/-- The nth moment of a finite positive measure on the transfer interval. -/
def moment (n : ℕ) (μ : FiniteMeasure unitInterval) : ℝ :=
  ∫ t, t.val ^ n ∂(μ : Measure unitInterval)

theorem moment_zero (μ : FiniteMeasure unitInterval) : moment 0 μ = μ.mass := by
  simp only [moment, pow_zero, integral_const, smul_eq_mul, mul_one, measureReal_def,
    ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal]

theorem continuous_moment (n : ℕ) : Continuous (moment n) := by
  let g := BoundedContinuousFunction.mkOfCompact
    (⟨fun t => t.val ^ n, by fun_prop⟩ : C(unitInterval, ℝ))
  exact continuous_iff_continuousAt.mpr fun μ =>
    FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp
      (show Tendsto (fun x => x) (𝓝 μ) (𝓝 μ) from tendsto_id) g

theorem weak_of_moments {ν : ℕ → FiniteMeasure unitInterval} {ρ : FiniteMeasure unitInterval}
    (h : ∀ n, Tendsto (fun k => moment n (ν k)) atTop (𝓝 (moment n ρ))) :
    Tendsto ν atTop (𝓝 ρ) := by
  have hb : ∀ᶠ k in atTop, (ν k).mass ≤ ρ.mass + 1 := by
    have h0 := h 0
    simp_rw [moment_zero] at h0
    filter_upwards [h0.eventually (gt_mem_nhds (show (ρ.mass : ℝ) < ρ.mass + 1 by linarith))]
      with k hk
    exact_mod_cast hk.le
  refine (isCompact_setOfPred_finiteMeasure_le_of_compactSpace unitInterval
    (ρ.mass + 1)).tendsto_nhds_of_unique_mapClusterPt hb ?_
  intro μ _ hμ
  apply FiniteMeasure.toMeasure_injective
  apply measure_eq_of_moments
  intro n
  let l := 𝓝 μ ⊓ map ν atTop
  have : NeBot l := hμ
  have h1 : Tendsto (moment n) l (𝓝 (moment n μ)) :=
    (continuous_moment n).continuousAt.mono_left inf_le_left
  have h2 : Tendsto (moment n) (map ν atTop) (𝓝 (moment n ρ)) := by
    rw [tendsto_map'_iff]
    exact h n
  exact tendsto_nhds_unique h1 (h2.mono_left inf_le_right)

end TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic
