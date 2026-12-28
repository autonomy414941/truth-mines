module

public import TruthMines.Results.SquarefulTriples.LabelGrowth

/-!
# Error above a cutoff in label weight

For heavy labels we compare with total variation at a weight close to the critical moment.
-/

open Filter Finset Real Topology

@[expose] public noncomputable section

namespace SquarefulTriples

variable {σ η : ℝ}

lemma heavy (hσ : 0 ≤ σ) (hη : 0 < η) (he : σ+η < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ B D : ℝ, 1 ≤ B → 1 ≤ D → ∀ S : Finset Form,
      (∀ f ∈ S, D ≤ (f.weight : ℝ)) →
      ∑ f ∈ S, error σ B f ≤ C * B^((1:ℝ)/2) / D^(1/2-σ-η) := by
  obtain ⟨C,hC,h⟩ := error_bound (show 0 ≤ 1/2-η by linarith)
    (show 0 < η/288 by positivity) (by linarith)
  refine ⟨C,hC,?_⟩
  intro B D hB hD S hh
  have hd := zero_lt_one.trans_le hD
  rw [le_div_iff₀ (by positivity),sum_mul]
  calc
    _ ≤ ∑ f ∈ S, error (1/2-η) B f := by
      refine sum_le_sum fun f hf => ?_
      have hw : 0 < (f.weight : ℝ) := hd.trans_le (hh f hf)
      rw [error,error,mul_right_comm,show 1/2-η = σ+(1/2-σ-η) by ring,rpow_add hw]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (rpow_le_rpow hd.le (hh f hf) (by linarith)) (by positivity)) (abs_nonneg _)
    _ ≤ _ := (h B hB S).trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le hB (by linarith)) hC.le)

end SquarefulTriples
