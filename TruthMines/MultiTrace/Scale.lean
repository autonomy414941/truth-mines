module

public import TruthMines.MultiTrace.Many
public import TruthMines.MultiTrace.Lower

/-!
# An alphabet error uniform over a logarithmic range of trace counts
-/

@[expose] public section

namespace TruthMines.MultiTrace

noncomputable section

open Finset Real LargeAlphabetDeletion RepeatChannel

variable {q t : ℕ}

namespace Parameter

variable (p : Parameter)

lemma hit_eq (t : ℕ) : p.hitRate t = (1-p.d)^t := by
  simp [hitRate,column_mass,weight,bit,full]

lemma wait_bound (t : ℕ) :
    p.waitThree t ≤ 13 * (((1-p.d)⁻¹)^3)^t := by
  let a := (p.hitRate t)⁻¹
  have ha : 1 ≤ a := one_le_inv₀ (p.hitRate_pos _) |>.mpr (p.hitRate_le _)
  have he : (((1-p.d)⁻¹)^3)^t = a^3 := by
    rw [← pow_mul,Nat.mul_comm,pow_mul,inv_pow,← p.hit_eq]
  have hh : a ≤ a^2 := by nlinarith
  have hu : a^2 ≤ a^3 := by nlinarith [mul_le_mul_of_nonneg_right ha (sq_nonneg a)]
  rw [he,waitThree,waitTwo,waitOne]
  simp only [div_eq_mul_inv]
  dsimp only [a] at *
  linarith only [hh,hu]

lemma unit_bound (t : ℕ) : unitCost t ≤ (2:ℝ)^t := by
  unfold unitCost
  have he : (Fintype.card (Option (Mark t)):ℝ) = 2^t+1 := by simp [Mark]
  rw [he]
  linarith only [log_le_sub_one_of_pos (by positivity : 0 < (2:ℝ)^t+1)]

/-- A common exponential majorant for the error terms of the two bounds. -/
def growth := 4 * ((1-p.d)⁻¹)^3 + exp (priceOne p.d + priceTwo p.d)

lemma growth_gt : 1 < p.growth := by
  have hp := sub_pos.mpr p.lt
  have ha : 1 ≤ exp (priceOne p.d + priceTwo p.d) := one_le_exp_iff.mpr
    (add_nonneg (priceOne_nonneg p.pos p.lt) (priceTwo_nonneg p.pos p.lt))
  unfold growth
  exact lt_add_of_pos_of_le (by positivity) ha

lemma charge_growth (t : ℕ) : p.charge t ≤ 2*p.growth^t := by
  rw [charge,exp_nat_mul]
  have hp := sub_pos.mpr p.lt
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact pow_le_pow_left₀ (exp_pos _).le (le_add_of_nonneg_left (by positivity)) t

lemma error_growth (q t : ℕ) :
    p.error q t ≤ (27 + 13*log ((q:ℝ)+1)) * p.growth^t / q := by
  have hd := sub_pos.mpr p.lt
  have hl : 0 ≤ log ((q:ℝ)+1) := log_nonneg (by simp)
  have ht : (t:ℝ)+1 ≤ 2^t := by exact_mod_cast (Nat.lt_two_pow_self (n := t))
  have hk : log ((q:ℝ)+1) + 2 * unitCost t ≤ (log ((q:ℝ)+1) + 2) * 2^t := by
    linarith only [unit_bound t,mul_le_mul_of_nonneg_left
      (show (1:ℝ) ≤ 2^t by exact one_le_pow₀ (by norm_num)) hl]
  have hm := mul_le_mul_of_nonneg_left (p.wait_bound t) (premium_nn t q)
  have hu : premium t q ≤ (2:ℝ)^t * ((log ((q:ℝ)+1)+2)*2^t) / q := by
    rw [premium]
    exact div_le_div_of_nonneg_right (mul_le_mul ht hk
      (add_nonneg hl (mul_nonneg (by norm_num) (unitCost_nn t))) (by positivity)) (by positivity)
  have hg : (4 * ((1-p.d)⁻¹)^3)^t ≤ p.growth^t :=
    pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right (exp_pos _).le) _
  apply (add_le_add le_rfl (hm.trans (mul_le_mul_of_nonneg_right hu (by positivity)))).trans
  rw [mul_pow,show (4:ℝ) = 2*2 by norm_num,mul_pow] at hg
  have he := mul_le_mul_of_nonneg_left hg
    (show 0 ≤ (log ((q:ℝ)+1)+2) by positivity)
  simp only [div_eq_mul_inv]
  linarith only [mul_le_mul_of_nonneg_right he (by positivity : (0:ℝ) ≤ (q:ℝ)⁻¹),
    mul_le_mul_of_nonneg_right (one_le_pow₀ (n := t) p.growth_gt.le)
      (by positivity : (0:ℝ) ≤ (q:ℝ)⁻¹)]

end Parameter

end

end TruthMines.MultiTrace
