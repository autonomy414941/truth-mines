module

public import TruthMines.Results.SquarefulTriples.Blocks

/-!
# Weighted total variation, first on arbitrary finite sets of labels
-/

open Finset Real
open TruthMines.Core.NumberTheory.Campana (Comparison)

@[expose] public noncomputable section

namespace SquarefulTriples

variable {T σ η : ℝ}

def discrepancy (σ T : ℝ) (f : Form) :=
  (f.weight : ℝ) ^ σ * |mass (T ^ 36) f - f.coefficient|

lemma discrepancy_nonneg (σ T : ℝ) (f : Form) : 0 ≤ discrepancy σ T f := by
  unfold discrepancy
  positivity

theorem finite_variation (hσ : 0 ≤ σ) (hη : 0 < η) (he : σ + η < 1 / 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ T : ℝ, 1 ≤ T → ∀ S : Finset Form,
      ∑ f ∈ S, discrepancy σ T f ≤ K * T ^ (σ + η - 1 / 2) := by
  obtain ⟨C, hC, h⟩ := mass_bound hη
  exact (h.comparison hC hη).finite hσ he

end SquarefulTriples
