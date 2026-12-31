module

public import TruthMines.Results.BlackwellFeedback.Silence

/-!
# Counting messages and candidate lists

The mode of the binomial distribution with 3m trials and parameter
1/3 is m. For the residual list use a single term in another binomial
expansion with reference parameter w, thereby avoiding any limit
theorem or asymptotic formula.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Feedback

open Finset Filter Real
open scoped Classical

private def term (m i : ℕ) := 2^(3*m-i)*(3*m).choose i

private theorem next (m i : ℕ) (hi : i < 3*m) :
    2*(i+1)*term m (i+1) = (3*m-i)*term m i := by
  unfold term
  rw [show 3*m-i=3*m-(i+1)+1 by omega,pow_succ]
  have h := Nat.choose_succ_right_eq (3*m) i
  rw [show 3*m-i=3*m-(i+1)+1 by omega] at h
  calc
    _ = 2*2^(3*m-(i+1))*((3*m).choose (i+1)*(i+1)) := by ring
    _ = _ := by rw [h]; ring

private theorem modal (m i : ℕ) (hi : i ≤ 3*m) : term m i ≤ term m m := by
  rcases le_total i m with h|h
  · clear hi
    induction h using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ j hj ih =>
      apply le_trans _ ih
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*(j+1) by positivity)
      rw [next m j (by omega)]
      exact Nat.mul_le_mul_right _ (by omega)
  · induction h with
    | refl => exact le_rfl
    | @step i him ih =>
      apply le_trans _ (ih (by omega))
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*(i+1) by positivity)
      rw [next m i (by omega)]
      change m ≤ i at him
      exact Nat.mul_le_mul_right _ (by omega)

theorem messages (m : ℕ) : 3^(3*m) ≤ (3*m+1) * (2^(2*m) * Fintype.card (Source m)) := by
  rw [show (3:ℕ)^(3*m) = (1+2)^(3*m) from rfl,add_pow,source_card]
  refine (sum_le_sum (s := range (3*m+1)) (g := fun _ ↦ term m m) ?_).trans_eq ?_
  · intro i hi
    simp only [one_pow,one_mul,Nat.cast_id]
    exact modal m i (Nat.le_of_lt_succ (mem_range.mp hi))
  · simp [term,show 3*m-m=2*m by omega]

theorem message_log (m : ℕ) :
    (3*log 3-2*log 2)*m - log (3*m+1) ≤ log (Fintype.card (Source m)) := by
  let : Nonempty (Source m) := source_nonempty m
  have hh := Nat.cast_le (α := ℝ) |>.mpr (messages m)
  push_cast at hh
  have he := log_le_log (by positivity) hh
  have hcard : 0 < (Fintype.card (Source m) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [log_mul (by positivity) (mul_ne_zero (pow_ne_zero _ (by norm_num)) hcard.ne'),
    log_mul (by positivity) hcard.ne', log_pow, log_pow] at he
  push_cast at he
  linarith only [he]

theorem list_log {m i : ℕ} {w : ℝ} (hw : 0 < w) (hw' : w ≤ 1/2)
    (hi : (i : ℝ) ≤ w*m) :
    log (m.choose i) ≤ m * (log (1/(1-w)) + w*log ((1-w)/w)) := by
  have hi' : i ≤ m := Nat.cast_le (α := ℝ) |>.mp
    (hi.trans (mul_le_of_le_one_left (by positivity) (by linarith)))
  have hp : 0 < 1-w := by linarith
  have hc : 0 < (m.choose i : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hi')
  have hh : w^i * (1-w)^(m-i) * (m.choose i : ℝ) ≤ (w+(1-w))^m := by
    rw [add_pow]
    exact single_le_sum (f := fun j ↦ w^j * (1-w)^(m-j) * (m.choose j : ℝ))
      (fun j _ ↦ by positivity) (mem_range.mpr (by omega))
  rw [show w+(1-w) = 1 by ring,one_pow] at hh
  have he := log_le_log (by positivity) hh
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_one,Nat.cast_sub hi'] at he
  have hn := sub_nonneg.mpr (log_le_log hw (show w ≤ 1-w by linarith))
  rw [log_div one_ne_zero hp.ne',log_one,log_div hp.ne' hw.ne']
  linarith only [he,mul_le_mul_of_nonneg_right hi hn]


end TruthMines.BMC.Feedback
