module

public import TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic.Thermodynamic

/-!
# Connected Wick comparison at arbitrary offsets and orientations

Apply the same joint approximation three times on a list of length
two. The two coordinate tests determine the means. The product test
determines the second moment, including the diagonal case.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic

open MeasureTheory Filter
open scoped Topology

open TruthMines.Core.MeasureTheory.GaugeTheory

variable {N : ℕ} {b : Fin 4 → ℕ}

/-- Connected covariance for the two scaled energies. -/
def infiniteCovariance (β : ℝ) (μ : ProbabilityMeasure (InfiniteGaugeConfig N))
    (p q : BoxPlaquette b) : ℝ :=
  (∫ ω, infiniteEnergy β p ω * infiniteEnergy β q ω ∂(μ : Measure (InfiniteGaugeConfig N))) -
    (∫ ω, infiniteEnergy β p ω ∂(μ : Measure (InfiniteGaugeConfig N))) *
    (∫ ω, infiniteEnergy β q ω ∂(μ : Measure (InfiniteGaugeConfig N)))

/-- The free energy covariance for N² − 1 independent Maxwell colours. -/
def wickValue (N : ℕ) (p q : BoxPlaquette b) : ℝ :=
  (((N ^ 2 - 1 : ℕ) : ℝ) / 2) * (infMaxwellEntry p q) ^ 2

private theorem mean_value (N : ℕ) (p : Fin 2 → BoxPlaquette b) (i : Fin 2) :
    maxwellTest N p (fun x => x i) = ((N ^ 2 - 1 : ℕ) : ℝ) / 4 := by
  unfold maxwellTest gaussianEnergies
  rw [integral_gaussianHalfNormSq]
  simp_rw [fun t : ℝ => sq t, maxwellFactor_gram, maxwell_entry_diag]
  ring

private theorem connected (N : ℕ) (p : Fin 2 → BoxPlaquette b) :
    maxwellTest N p (fun x => x 0 * x 1) - (((N ^ 2 - 1 : ℕ) : ℝ) / 4) ^ 2 =
      wickValue N (p 0) (p 1) := by
  have hw := cov_gaussianHalfNormSq_eq_wick (N ^ 2 - 1) (maxwellFactor b (p 0))
    (maxwellFactor b (p 1))
  rw [maxwellFactor_gram] at hw
  change maxwellTest N p (fun x => x 0 * x 1) - maxwellTest N p (fun x => x 0) *
    maxwellTest N p (fun x => x 1) = wickValue N (p 0) (p 1) at hw
  rw [mean_value, mean_value] at hw
  rw [sq (((N ^ 2 - 1 : ℕ) : ℝ) / 4)]
  exact hw

private theorem subtract_means {x y z m w e : ℝ} (hm : 0 ≤ m) (he : e ≤ 1)
    (hx : |x - m| ≤ e) (hy : |y - m| ≤ e) (hz : |z - w| ≤ e) :
    |z - x * y - (w - m ^ 2)| ≤ (2 + 2 * m) * e := by
  have ht : |x| ≤ m + 1 := by
    have h := abs_le.mp (hx.trans he)
    exact abs_le.mpr ⟨by linarith only [h.1, hm], by linarith only [h.2]⟩
  have hu := mul_le_mul ht hy (abs_nonneg _) (by positivity)
  have hv := mul_le_mul_of_nonneg_left hx hm
  rw [show z - x * y - (w - m ^ 2) = (z - w) - (x * (y - m) + m * (x - m)) from by ring]
  refine (abs_sub _ _).trans ((add_le_add hz (abs_add_le _ _)).trans ?_)
  rw [abs_mul, abs_mul, abs_of_nonneg hm]
  linarith only [hu, hv]

/-- Uniform two-sided covariance bound for all periodic thermodynamic
limits and every pair in the window. -/
theorem covariance_limit (hN : 2 ≤ N) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ β : ℝ in atTop,
      ∀ {μ : ProbabilityMeasure (InfiniteGaugeConfig N)}, PeriodicLimit N β μ →
      ∀ {b : Fin 4 → ℕ}, (∀ i, 2 * b i ≤ tileScale β) →
      ∀ p q : BoxPlaquette b, |infiniteCovariance β μ p q - wickValue N p q| ≤ C * rate β := by
  obtain ⟨C, hc, hj⟩ := joint_limit hN
  let m := ((N ^ 2 - 1 : ℕ) : ℝ) / 4
  have hm : 0 ≤ m := by unfold m; positivity
  have ht : Tendsto (fun β => 2 * (C * rate β)) atTop (𝓝 0) := by
    simpa using (rate_tendsto.const_mul C).const_mul 2
  refine ⟨(2 + 2 * m) * (2 * C), by positivity, ?_⟩
  filter_upwards [hj, ht.eventually (Iic_mem_nhds zero_lt_one)] with β hβ hs
  intro μ hμ b hb p q
  let a : Fin 2 → BoxPlaquette b := ![p, q]
  have hx := hβ hμ hb a (evaluation 0)
  have hy := hβ hμ hb a (evaluation 1)
  have hz := hβ hμ hb a pair_product
  rw [mean_value] at hx hy
  simp only [Fintype.card_fin, Nat.cast_ofNat] at hx hy hz
  have h := subtract_means hm hs hx hy hz
  unfold m at h
  rw [connected N a] at h
  rw [mul_assoc, mul_assoc]
  exact h

end TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic
