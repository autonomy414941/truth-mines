module

public import TruthMines.Results.GappedDeck.Kernel

/-!
# Concentration at the first discrepancy
-/

@[expose] public section

namespace TruthMines.Results.GappedDeck

noncomputable section

open Finset Polynomial

variable {i j k l m n N a b t r : ℕ} {x y : ℕ → Bool} {d : ℕ → ℝ}

def peak (N a m : ℕ) : ℝ[X] :=
  ((kernel m).comp (1 - (X - C (a:ℝ)) * C (2/(N:ℝ))))^2

lemma peak_degree (N a m : ℕ) : (peak N a m).natDegree ≤ 2*m := by
  rw [peak,natDegree_pow,natDegree_comp]
  apply Nat.mul_le_mul_left
  refine le_trans (mul_le_of_le_one_right (Nat.zero_le _) ?_) (kernel_degree m)
  refine (natDegree_sub_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans ?_))
  rw [natDegree_X_sub_C,natDegree_C,add_zero]

lemma peak_eval (N a m i : ℕ) :
    (peak N a m).eval (i:ℝ) = ((kernel m).eval (1 - 2*(((i:ℝ)-a)/N)))^2 := by
  simp only [peak,eval_pow,eval_comp,eval_sub,eval_one,eval_mul,eval_X,eval_C,div_eq_mul_inv]
  rw [mul_left_comm ((i:ℝ)-a)]

lemma peak_value (N a m : ℕ) : (peak N a m).eval (a:ℝ) = ((m:ℝ)+1)^4 := by
  rw [peak_eval,sub_self,zero_div,mul_zero,sub_zero,kernel_value,← pow_mul]

lemma peak_tail (m : ℕ) (ha : a < i) (hi : i-a ≤ N) :
    |(peak N a m).eval (i:ℝ)| ≤ ((N:ℝ)/((i:ℝ)-a))^2 := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have he : 0 < (i:ℝ) - a := sub_pos.mpr (by exact_mod_cast ha)
  have hh : ((i:ℝ)-a)/N ≤ 1 := by
    rw [div_le_one hn]
    rw [← Nat.cast_sub ha.le]
    exact_mod_cast hi
  have hb := kernel_bound m (by positivity) hh
  rw [one_div,inv_div] at hb
  rw [peak_eval,abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) hb 2

end

end TruthMines.Results.GappedDeck
