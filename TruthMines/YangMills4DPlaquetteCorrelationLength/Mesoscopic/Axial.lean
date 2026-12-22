module

public import TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic.Thermodynamic

/-!
# Comparison for the time-axis correlator

Embedding two spatial (1,2)-plaquettes into a window costs at most a
factor four in its side. The comparator is the square of the exact
infinite-lattice propagator, including the color multiplicity.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic

open MeasureTheory Filter
open scoped Topology

open TruthMines.Core.MeasureTheory.GaugeTheory

private theorem axial_pair (r : ℕ) (hr : 1 ≤ r) :
    ∃ p q : BoxPlaquette (fun _ => r + 1),
      infMaxwellEntry p q = freeMaxwellAxialPropagator r ∧
      ∀ (N : ℕ) (β : ℝ) (μ : ProbabilityMeasure (InfiniteGaugeConfig N)),
        infiniteCovariance β μ p q = plaquetteAxialCorrelator β μ r := by
  let b : Fin 4 → ℕ := fun _ => r + 1
  let x : BoxSite b := fun _ => ⟨0, Nat.zero_lt_succ _⟩
  have h0 : (x 0 : ℕ) + r < b 0 := by simp [x, b]
  have h1 : (x 1 : ℕ) + 1 < b 1 := by change 0 + 1 < r + 1; omega
  have h2 : (x 2 : ℕ) + 1 < b 2 := by change 0 + 1 < r + 1; omega
  let p := boxAxialPlaq0 x h1 h2
  let q := boxAxialPlaqR x r h0 h1 h2
  refine ⟨p, q, ?_, ?_⟩
  · rw [← infMaxwellBoxOp_entry]
    exact infMaxwellBoxOp_axial x r h0 h1 h2
  intro N β μ
  have hp : (fun i => ((p.1.1 i : ℕ) : ℤ)) = timeAxisSiteZ4 0 := by
    funext i
    simp [p, boxAxialPlaq0, x, timeAxisSiteZ4]
  have hq : (fun i => ((q.1.1 i : ℕ) : ℤ)) = timeAxisSiteZ4 r := by
    funext i
    by_cases hi : i = 0 <;> simp [q, boxAxialPlaqR, x, timeAxisSiteZ4, hi]
  unfold infiniteCovariance infiniteEnergy
  rw [hp, hq]
  rfl

/-- Uniform two-sided bound with a separation-independent error. -/
theorem wilson_axial {N : ℕ} (hN : 2 ≤ N) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ β : ℝ in atTop,
      ∀ {μ : ProbabilityMeasure (InfiniteGaugeConfig N)}, AllEvenLimit N β μ →
      ∀ {r : ℕ}, 1 ≤ r → 4 * r ≤ tileScale β →
        |plaquetteAxialCorrelator β μ r - suNFreeMaxwellWickCovariance N r| ≤ C * rate β := by
  obtain ⟨C, hC, h⟩ := covariance_limit hN
  refine ⟨C, hC, ?_⟩
  filter_upwards [h] with β hβ
  intro μ hμ r hr hsize
  obtain ⟨p, q, hpq, he⟩ := axial_pair r hr
  have hc := hβ hμ (b := fun _ => r + 1) (fun i => by omega) p q
  rw [he, wickValue, hpq] at hc
  exact hc

end TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic
