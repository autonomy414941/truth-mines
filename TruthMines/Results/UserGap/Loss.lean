module

public import TruthMines.Results.UserGap.Cube
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The numerical margin for the independent-input estimate
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.UserGap

open Finset Function Real
open scoped Classical

open TruthMines.Core.InformationTheory TruthMines.Core.InformationTheory.BinaryAdder
open TruthMines.Core.InformationTheory.ExponentialPacking

def coeff (h : ℕ) : ℝ :=
  if h = 3 then 1/2 else if h = 4 then 5/8 else if h = 5 then 3/4 else 1

theorem coeff_pos (h : ℕ) : 0 < coeff h := by unfold coeff; split_ifs <;> norm_num

def slope (h : ℕ) : ℝ := 2^h / (4*h*coeff h)

variable {h : ℕ}

theorem slope_pos (hh : 3 ≤ h) : 0 < slope h := by
  have hc := coeff_pos h
  have : 0 < h := by omega
  unfold slope
  positivity

theorem loss_nonneg (h : ℕ) : 0 ≤ loss h := by
  rw [loss_formula]
  apply mul_nonneg (by positivity)
  refine sum_nonneg fun k _ ↦ mul_nonneg (ways_pos _).le (log_nonneg ?_)
  unfold ways
  exact_mod_cast (show 1 ≤ h.choose k.val from Nat.choose_pos (Nat.le_of_lt_succ k.isLt))

private theorem half (n k : ℕ) : (n+1).choose k ≤ 2^n := by
  induction n generalizing k with
  | zero =>
    by_cases h : k ≤ 1
    · rcases (show k=0 ∨ k=1 by omega) with rfl|rfl <;> decide
    simp [Nat.choose_eq_zero_of_lt (by omega : 1 < k)]
  | succ n ih =>
    cases k with
    | zero => simpa using (one_le_pow₀ (by decide : 1 ≤ (2:ℕ)) (n := n+1))
    | succ k =>
      rw [Nat.choose_succ_succ,pow_succ,mul_two]
      exact Nat.add_le_add (ih _) (ih _)

private theorem loss_le (n : ℕ) : loss (n+1) ≤ n * log 2 := by
  rw [loss_formula]
  have he : ∑ k : Count (n+1), (2^(n+1):ℝ)⁻¹ * ways k = 1 := by
    simpa only [fair_bin, mul_comm _ ((2^(n+1):ℝ)⁻¹)] using sum_bin (n+1) (1/2)
  calc
    _ ≤ ∑ k : Count (n+1), (2^(n+1):ℝ)⁻¹ * ways k * (n * log 2) := by
      rw [mul_sum]
      apply sum_le_sum
      intro k _
      rw [← mul_assoc, ← log_pow]
      exact mul_le_mul_of_nonneg_left (log_le_log (ways_pos k) (by unfold ways; exact_mod_cast half n k.val))
        (mul_nonneg (by positivity) (ways_pos _).le)
    _ = _ := by rw [← sum_mul,he,one_mul]

private theorem large (n : ℕ) (hn : 6 ≤ n) :
    4*((n:ℝ)+1)*(n*log 2) < 2^(n+1:ℕ)-2 := by
  have hl : log 2 < 7/10 := by linarith [log_two_lt_d9]
  refine lt_trans (mul_lt_mul_of_pos_left
    (mul_lt_mul_of_pos_left hl (by positivity : 0 < (n:ℝ))) (by positivity)) ?_
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have : (6:ℝ) ≤ n := by exact_mod_cast hn
    rw [pow_succ _ (n+1), Nat.cast_succ]
    nlinarith [mul_nonneg (show 0 ≤ (n:ℝ) - 6 by linarith)
      (show 0 ≤ (n:ℝ)+1 by positivity)]

private theorem small (hh : 3 ≤ h) (hu : h ≤ 6) :
    4*h*coeff h*loss h < (2:ℝ)^h-2 := by
  have h4 : log 4 = 2*log 2 := by rw [show (4:ℝ)=2*2 by norm_num,log_mul, two_mul] <;> norm_num
  have h6 : log 6 = log 2+log 3 := by rw [show (6:ℝ)=2*3 by norm_num,log_mul] <;> norm_num
  have h10 : log 10 = log 2+log 5 := by rw [show (10:ℝ)=2*5 by norm_num,log_mul] <;> norm_num
  have h15 : log 15 = log 3+log 5 := by rw [show (15:ℝ)=3*5 by norm_num,log_mul] <;> norm_num
  have h20 : log 20 = 2*log 2+log 5 := by
    rw [show (20:ℝ)=4*5 by norm_num,log_mul,h4] <;> norm_num
  rw [loss_formula]
  rcases (show h=3 ∨ h=4 ∨ h=5 ∨ h=6 by omega) with rfl|rfl|rfl|rfl <;>
    norm_num [coeff, Count, Fin.sum_univ_succ, ways, Nat.choose, h4,h6,h10,h15,h20] <;>
    linarith only [log_two_lt_d9,log_three_lt_d9,log_five_lt_d9]

theorem margin (hh : 3 ≤ h) : loss h < slope h*(1-q h) := by
  have h₀ : 0 < h := by omega
  have hc := coeff_pos h
  have he : 4*h*coeff h*loss h < (2:ℝ)^h-2 := by
    rcases le_or_gt h 6 with hu|hl
    · exact small hh hu
    obtain _|n := h
    · omega
    rw [show coeff (n+1) = 1 by simp [coeff, show n+1 ≠ 3 by omega,
      show n+1 ≠ 4 by omega, show n+1 ≠ 5 by omega],mul_one, Nat.cast_succ]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (loss_le n) (by positivity)) (large n (by omega))
  unfold slope q
  field_simp
  linarith

end TruthMines.Results.UserGap
