module

public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.Mesoscopic.Thermodynamic
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.Mesoscopic.FreeBlock

/-!
# Observation averages on periodic Wilson limits

A block with m entries has bounded free fluctuations at normalization
1/√m. The coupled squared error is of order m times the one-site cost.
Taking the Young parameter proportional to √m balances these terms.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic

open MeasureTheory Filter
open scoped Topology

open TruthMines.Core.MeasureTheory.GaugeTheory

variable {m N : ℕ} {b : Fin 4 → ℕ}

def energyList (β : ℝ) (p : Slots m → BoxPlaquette b) (ω : InfiniteGaugeConfig N)
    (i : Slots m) := infiniteEnergy β (p i) ω

def blockTest (β : ℝ) (μ : ProbabilityMeasure (InfiniteGaugeConfig N))
    (p : Slots m → BoxPlaquette b) (F : (Fin 2 → ℝ) → ℝ) :=
  ∫ ω, F (centerBlock N m (energyList β p ω)) ∂(μ : Measure (InfiniteGaugeConfig N))

private theorem balance {C t : ℝ} (hm : 0 < m) (ht : 0 < t) :
    (Fintype.card (Slots m) : ℝ) * (C * t ^ 2) / (Real.sqrt m * t) =
      2 * C * (Real.sqrt m * t) := by
  rw [show (Fintype.card (Slots m) : ℝ) = 2 * (m : ℝ) from by
    simp [Slots], div_eq_iff (by positivity)]
  have he := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) m)
  linear_combination -2 * C * t ^ 2 * he

/-- Two normalized blocks can be compared jointly with an error of order
√m times the one-site rate. -/
theorem block_test (hN : 2 ≤ N) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ β : ℝ in atTop, 0 < rate β ∧
      ∀ {μ : ProbabilityMeasure (InfiniteGaugeConfig N)}, PeriodicLimit N β μ →
      ∀ {b : Fin 4 → ℕ}, (∀ i, 2 * b i ≤ tileScale β) →
      ∀ {m : ℕ}, 0 < m → Real.sqrt m * rate β ≤ 1 →
      ∀ (p : Slots m → BoxPlaquette b), (∀ a, Function.Injective (fun i => p (a, i))) →
      ∀ {F : (Fin 2 → ℝ) → ℝ}, QuadraticTest F →
        |blockTest β μ p F - maxwellTest N p (F ∘ centerBlock N m)| ≤
          C * (Real.sqrt m * rate β) := by
  obtain ⟨C, hc, hj⟩ := joint_limit hN
  have hd := colourDim_nonneg N
  refine ⟨2 * (1 + colourDim N) + 2 * C, by positivity, ?_⟩
  filter_upwards [hj, eventually_gt_atTop (Real.exp 1)] with β hβ he
  have hr := rate_positive he
  refine ⟨hr, ?_⟩
  intro μ hμ b hb m hm h1 p hp F hF
  let s := Real.sqrt m * rate β
  have hs : 0 < s := by unfold s; positivity
  have hT : Contraction (centerBlock N m) := block_contraction hm _
  refine (hβ hμ hb p hT hF hs h1).trans ?_
  have hsum : (∑ j, s * (1 + maxwellTest N p (fun y => centerBlock N m y j ^ 2))) ≤
      ∑ _j : Fin 2, s * (1 + colourDim N) := by
    apply Finset.sum_le_sum
    intro j _
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (free_block_second N p hp hm j)) hs.le
  refine (add_le_add hsum le_rfl).trans_eq ?_
  unfold s
  rw [balance hm hr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

end TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic
