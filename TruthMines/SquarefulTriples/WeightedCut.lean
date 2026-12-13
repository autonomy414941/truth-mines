import TruthMines.SquarefulTriples.LabelGrowth

/-!
# Error on the two sides of a cutoff in label weight

For light labels we use the lattice estimate. For heavy labels we
compare with total variation at a weight close to the critical moment.
-/

open Filter Finset Real Topology

noncomputable section

namespace SquarefulTriples

variable {σ η : ℝ}

lemma light (hσ : 0 ≤ σ) (hη : 0 < η) (he : η ≤ 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ X D : ℝ, 1 ≤ X → 1 ≤ D → ∀ S : Finset Form,
      (∀ f ∈ S, (f.weight : ℝ) ≤ D) →
      ∑ f ∈ S, error σ (X^4) f ≤ C * D^(1+σ+2*η) * X^(1+η) := by
  obtain ⟨K,hK,h⟩ := Form.uniform_fiber hη he
  obtain ⟨L,hL,hc⟩ := label_count hη
  refine ⟨L*K,by positivity,?_⟩
  intro X D hX hD S hh
  have hd := zero_lt_one.trans_le hD
  have hx := zero_lt_one.trans_le hX
  have hu (f : Form) (hf : f ∈ S) : error σ (X^4) f ≤ D^σ * (K * D^η * X^(1+η)) := by
    have ht := h f 1 X one_pos hX f.minimum_one
    rw [div_one] at ht
    rw [error,show X^4 = (X^2)^2 by ring,sqrt_sq (sq_nonneg _),← pow_mul]
    exact mul_le_mul (rpow_le_rpow (by positivity) (hh f hf) hσ)
      (ht.trans (by gcongr; exact hh f hf)) (abs_nonneg _) (by positivity)
  have ht := sum_le_card_nsmul S _ _ hu
  rw [nsmul_eq_mul] at ht
  refine ht.trans ((mul_le_mul_of_nonneg_right (hc D hD S hh) (by positivity)).trans_eq ?_)
  rw [show 1+σ+2*η = 1+η+σ+η by ring,rpow_add hd (1+η+σ),rpow_add hd (1+η)]
  ring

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
