module

public import TruthMines.Results.DihedralPoints.Light

/-!
# Summing the weighted errors over arbitrary sets of labels
-/

@[expose] public section

open Finset TruthMines.Core.NumberTheory.Campana Real

noncomputable section

namespace DihedralPoints

variable {σ η : ℝ}

theorem distribution {k : ℕ} (hk : 2 ≤ k) (hσ : 0 ≤ σ) (hη : 0 < η) (he : σ+η < gain k) :
    ∃ K : ℝ, 0 < K ∧ ∀ T : ℝ, 1 ≤ T → ∀ S : Finset Form,
      ∑ f ∈ S, (f.weight : ℝ)^σ * |normalized k T f - coefficient k f| ≤
        K * T^(σ+η-gain k) := by
  have hp : 0 < k := by omega
  obtain ⟨C,hC,h⟩ := tail hk hη
  have hh : Comparison (normalized k) (coefficient k) (localCost k) C η (gain k) :=
    ⟨normalized_nonneg _,coefficient_nonneg _,localCost_pos _,hC,hη,gain_le hp,
      fun hT hS => light hp hT hS,h⟩
  exact hh.finite hσ he

end DihedralPoints
