import TruthMines.DihedralPoints.SliceEstimate
import TruthMines.DihedralPoints.Tail
import TruthMines.SquarefulTriples.Geometric

/-!
# Summing errors for coefficients of product at most T
-/

open Finset SquarefulTriples Real

noncomputable section

namespace DihedralPoints

variable {k : ℕ} {T : ℝ} {S : Finset Form}

def localCost (k : ℕ) := factorCost * 2^degree k

lemma localCost_pos (k : ℕ) : 0 < localCost k := by
  have := factorCost_pos
  unfold localCost
  positivity

lemma power_scale (k : ℕ) (hT : 1 ≤ T) :
    (T^radiusPower k)^(3/2 : ℝ) = (T^(degree k+4))^3 := by
  have ht := zero_lt_one.trans_le hT
  rw [radiusPower,mul_comm 2,pow_mul,← Real.rpow_natCast_mul (by positivity),
    show (↑(2 : ℕ) : ℝ) * (3/2) = ↑(3 : ℕ) by norm_num,Real.rpow_natCast]

lemma per_label (hk : 0 < k) (hT : 1 ≤ T) (f : Form) (hf : (f.weight : ℝ) ≤ T) :
    |normalized k T f - coefficient k f| ≤ localCost k / T^4 := by
  have ht := zero_lt_one.trans_le hT
  have h := slice_estimate hk f (X := T^radiusPower k) (one_le_pow₀ hT)
  rw [power_scale _ hT,← pow_mul] at h
  have hc := factorCost_pos
  have hb : (base f : ℝ) ≤ 2*T := by rw [base,Nat.cast_mul,Nat.cast_ofNat]; gcongr
  rw [normalized,div_sub' (by positivity),mul_comm _ (coefficient k f),abs_div,
    abs_of_pos (by positivity : 0 < (T^radiusPower k)^2)]
  calc
    _ ≤ (factorCost * (2*T)^degree k * (T^(degree k+4))^3) / (T^radiusPower k)^2 := by
      exact div_le_div_of_nonneg_right (h.trans (by gcongr)) (sq_nonneg _)
    _ = _ := by
      rw [radiusPower,mul_comm 2 (degree k + 4),pow_mul T,mul_pow,pow_add T,localCost]
      field_simp

lemma light (hk : 0 < k) (hT : 1 ≤ T) (hS : ∀ f ∈ S, (f.weight : ℝ) ≤ T) :
    ∑ f ∈ S, |normalized k T f - coefficient k f| ≤ localCost k / T := by
  have ht := zero_lt_one.trans_le hT
  have hc := localCost_pos k
  refine (sum_le_sum (fun f hf => per_label hk hT f (hS f hf))).trans ?_
  rw [sum_const,nsmul_eq_mul]
  calc
    _ ≤ T^3 * (localCost k / T^4) := mul_le_mul_of_nonneg_right (labels_bound hT hS) (by positivity)
    _ = _ := by field_simp

end DihedralPoints
