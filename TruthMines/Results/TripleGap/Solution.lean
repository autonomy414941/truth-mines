module

public import TruthMines.Results.TripleGap.Statement
import TruthMines.Results.TripleGap.Converse
import TruthMines.Results.TripleGap.Field
import TruthMines.Core.Analysis.PolynomialExponentialDecay

/-!
# Proofs for the exponential separation between pair and triple designs
-/

noncomputable section

namespace TruthMines.Results.TripleGap

open Finset Function Real Filter
open scoped Classical
open TruthMines.Core.InformationTheory.SubsetSum

private theorem cost_bound {b n : ℕ} (h : b ≤ n) :
    factorCost b ≤ factorCost 1 * ((n:ℝ)+1)^2 := by
  have hn := Nat.cast_nonneg (α := ℝ) n
  have hs : 0 ≤ log 3 * beta := mul_nonneg (log_nonneg (by norm_num)) beta_pos.le
  have hp : penalty b ≤ penalty 1 * ((n:ℝ)+1) := by
    have hc : (b:ℝ) ≤ n := by exact_mod_cast h
    unfold penalty
    push_cast
    linarith [mul_le_mul_of_nonneg_left hc hs]
  have hl := mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith : (1:ℝ) ≤ n+1) (n := 2))
    (labels_nonneg 2)
  have he := pow_le_pow_left₀ (penalty_pos b).le hp 2
  unfold factorCost
  linarith

/-- Distinguishing all three-element subsets by their ordinary coordinate sums
forces an asymptotic rate at most 0.49950921 bits per coordinate. -/
public theorem triple_rate : Claim.triple_rate := by
  let K := L * factorCost 1
  have hk : 0 < K := mul_pos L_pos (cost_pos _)
  apply eventually_atTop.1
  filter_upwards [TruthMines.Core.Analysis.eventually_pow_add_one_mul_exp_neg_le 2 (mul_pos (by norm_num : (0:ℝ) < 2)
    (sub_pos.mpr slack)) (inv_pos.mpr hk)] with n hn
  intro A _ f hf
  by_cases hm : (Fintype.card A : ℝ) ≤ exp (n*exponent)
  · exact hm.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left slack.le (Nat.cast_nonneg _)))
  rw [neg_mul, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _),
    inv_mul_eq_div, le_div_iff₀ hk, mul_comm] at hn
  obtain ⟨a,b,he,hb,hc⟩ := lengths n
  have hi : (Fintype.card A : ℝ)^2 ≤ (8/3:ℝ)^n / L^b * factorCost b := by
    subst n
    exact count_bound hf ((exp_le_exp.mpr hb).trans (lt_of_not_ge hm).le)
  have hl : L * factorCost b ≤ K * ((n:ℝ)+1)^2 := by
    unfold K
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (cost_bound (show b ≤ n by omega)) L_pos.le
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ (0:ℕ)) (by positivity)
  refine hi.trans ((mul_le_mul_of_nonneg_right hc (cost_pos _).le).trans ?_)
  rw [mul_right_comm L]
  refine (mul_le_mul_of_nonneg_right (hl.trans hn) (by positivity)).trans_eq ?_
  rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add]
  push_cast
  congr 1
  ring


/-- In every length n ≥ 2 the field construction gives 2^⌊n/2⌋ items. -/
public theorem pair_construction : Claim.pair_construction := by
  intro n hn
  let k := n/2
  have hk : k ≠ 0 := by unfold k; omega
  let K := GaloisField 2 k
  let _ := Fintype.ofFinite K
  let e := (Module.finBasisOfFinrankEq (ZMod 2) K (GaloisField.finrank 2 hk)).equivFun
  have h : k+k ≤ n := by unfold k; omega
  exact ⟨K, inferInstance, cubicWord e h, cubic_tests e h,
    Fintype.card_eq_nat_card.trans (GaloisField.card 2 k hk)⟩

/-- For every sufficiently large number n of count tests there is a design
for pairs supporting exponentially more items than *any* design for triples. -/
public theorem strict_gap : Claim.strict_gap := by
  obtain ⟨N,hN⟩ := triple_rate
  refine ⟨max N 100000, ?_⟩
  intro n hn
  obtain ⟨B,hB,g,hg,hc⟩ := pair_construction n (by omega)
  refine ⟨B,hB,g,hg,hc,?_⟩
  intro A _ f hf
  have he : (n:ℝ) ≤ 2 * ↑(n/2) + 1 := by exact_mod_cast (show n ≤ 2*(n/2)+1 by omega)
  have hl : (100000:ℝ) ≤ n := by exact_mod_cast (show 100000 ≤ n by omega)
  refine (mul_le_mul_of_nonneg_right (hN n (by omega) A f hf) (exp_pos _).le).trans ?_
  rw [hc,Nat.cast_pow,Nat.cast_ofNat, ← exp_log (by norm_num : (0:ℝ) < 2), ← exp_nat_mul,
    ← exp_add,exp_le_exp]
  rw [log_exp]
  have hi : (n:ℝ) * 0.49950921 + n * 0.00048 ≤ ↑(n/2) := by linarith
  linarith [mul_le_mul_of_nonneg_right hi (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]

end TruthMines.Results.TripleGap
