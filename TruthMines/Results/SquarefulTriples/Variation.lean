module

public import TruthMines.Results.SquarefulTriples.Weighted

/-!
# Power-saving variation of the squarefree-part distribution

At height `B` the count of each label is approximated by a constant
times `√B`. The errors are absolutely summable even after weighting by
the product of the three squarefree parts to a power below `1/2`.
-/

open Finset Real

@[expose] public noncomputable section

namespace SquarefulTriples

variable {B σ δ : ℝ}

def error (σ B : ℝ) (f : Form) :=
  (f.weight : ℝ)^σ * |(#(f.fiber B) : ℝ) - f.coefficient * √B|

lemma error_nonneg (σ B : ℝ) (f : Form) : 0 ≤ error σ B f := by unfold error; positivity

lemma change_height (hB : 1 ≤ B) (σ : ℝ) (f : Form) :
    error σ B f = √B * discrepancy σ (B^(1/144 : ℝ)) f := by
  have hb := zero_lt_one.trans_le hB
  have he : ((B^(1/144 : ℝ))^36)^4 = B := by
    rw [← Real.rpow_mul_natCast hb.le,← Real.rpow_mul_natCast hb.le]
    norm_num
  have hs : ((B^(1/144 : ℝ))^36)^2 = √B := by
    rw [← Real.rpow_mul_natCast hb.le,← Real.rpow_mul_natCast hb.le,Real.sqrt_eq_rpow]
    norm_num
  rw [discrepancy,mass,hs,he,div_sub' (by positivity),abs_div,
    abs_of_pos (Real.sqrt_pos_of_pos hb),mul_comm (√B) f.coefficient,error]
  have hp := Real.sqrt_pos_of_pos hb
  field_simp

lemma error_bound (hσ : 0 ≤ σ) (hδ : 0 < δ) (he : σ + 144*δ < 1/2) :
    ∃ K : ℝ, 0 < K ∧ ∀ B : ℝ, 1 ≤ B → ∀ S : Finset Form,
      ∑ f ∈ S, error σ B f ≤ K * B^(1/2-δ) := by
  let η := 1/2-σ-144*δ
  have hη : 0 < η := by unfold η; linarith
  obtain ⟨K,hK,h⟩ := finite_variation hσ hη (by unfold η; linarith)
  refine ⟨K,hK,?_⟩
  intro B hB S
  have hb := zero_lt_one.trans_le hB
  have ht := Real.one_le_rpow hB (by norm_num : (0 : ℝ) ≤ 1/144)
  simp_rw [change_height hB]
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (h _ ht S) (Real.sqrt_nonneg B)).trans_eq ?_
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul hb.le,mul_left_comm,← Real.rpow_add hb]
  congr 2
  unfold η
  ring

theorem variation (hσ : 0 ≤ σ) (hδ : 0 < δ) (he : σ + 144*δ < 1/2) :
    ∃ K : ℝ, 0 < K ∧ ∀ B : ℝ, 1 ≤ B →
      Summable (error σ B) ∧ (∑' f : Form, error σ B f) ≤ K * B^(1/2-δ) := by
  obtain ⟨K,hK,h⟩ := error_bound hσ hδ he
  exact ⟨K,hK,fun B hB => ⟨summable_of_sum_le (error_nonneg σ B) (h B hB),
    Real.tsum_le_of_sum_le (error_nonneg σ B) (h B hB)⟩⟩

end SquarefulTriples
