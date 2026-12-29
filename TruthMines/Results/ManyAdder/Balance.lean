module

public import TruthMines.Results.ManyAdder.Pairing

/-!
# Adjacent binomial weights and power-biased counts
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ManyAdder

open Finset Function Real
open scoped Classical

variable {h : ℕ} {a p : ℝ}

theorem upper_bin (h : ℕ) (ha : 0 < a) (hp : 1/2 ≤ p) (hu : p < 1) :
    Upper (h := h) (fun k ↦ bin p k ^ a) := by
  intro k hk
  have hp' : 0 < p := by linarith
  have hq := sub_pos.mpr hu
  have hle : h - k.val ≤ k.val := by
    have hc : ((h - k.val : ℕ) : ℝ) ≤ k.val := by
      rw [Nat.cast_sub (Nat.le_of_lt_succ k.isLt)]
      linarith
    exact_mod_cast hc
  apply rpow_le_rpow (bin_pos _ hp' hu).le _ ha.le
  rw [rev_bin, bin, bin, sub_sub_cancel]
  apply mul_le_mul_of_nonneg_left _ (ways_pos _).le
  let m := h - k.val
  have he : k.val = m + (k.val - m) := (Nat.add_sub_of_le hle).symm
  change (1-p)^k.val * p^m ≤ p^k.val * (1-p)^m
  conv_lhs => lhs; rw [he, pow_add]
  conv_rhs => lhs; rw [he, pow_add]
  have hw := pow_le_pow_left₀ hq.le (show 1-p ≤ p by linarith) (k.val-m)
  linarith only [mul_le_mul_of_nonneg_left hw (show 0 ≤ (1-p)^m * p^m by positivity)]

private theorem adjacent (p : ℝ) (k : Fin h) :
    bin p k.succ * k.succ.val * (1-p) =
      bin p k.castSucc * ((h:ℝ) - k.castSucc.val) * p := by
  have hk : k.val < h := k.isLt
  have hc : (h.choose (k.val+1):ℝ) * (k.val + 1) =
      h.choose k.val * ((h:ℝ) - k.val) := by
    have ht := congrArg (Nat.cast (R := ℝ)) (Nat.choose_succ_right_eq h k.val)
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hk.le] using ht
  simp only [bin, ways, term, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  rw [show h - k.val = h - (k.val + 1) + 1 by omega, pow_succ, pow_succ]
  linear_combination p ^ k.val * p * (1-p) ^ (h - (k.val + 1)) * (1-p) * hc

theorem balance (h : ℕ) (ha : 0 < a) (hp : 0 < p) (hu : p < 1) :
    (∑ k : Count h, bin p k ^ a * (k.val:ℝ) ^ a) * (1-p)^a =
      (∑ k : Count h, bin p k ^ a * ((h:ℝ)-k.val)^a) * p^a := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc (fun k : Count h ↦
    bin p k ^ a * ((h:ℝ)-k.val)^a)]
  simp only [Fin.val_zero, Fin.val_last, Nat.cast_zero, sub_self, zero_rpow ha.ne',
    mul_zero, zero_add, add_zero, sum_mul]
  apply sum_congr rfl
  intro k _
  have hx : 0 ≤ (h:ℝ) - k.castSucc.val := sub_nonneg.mpr (count_le k.castSucc)
  have hy : 0 ≤ (k.succ.val:ℝ) := by positivity
  have ht := congrArg (fun x : ℝ ↦ x ^ a) (adjacent p k)
  simpa only [mul_rpow (mul_nonneg (bin_pos k.succ hp hu).le hy) (sub_pos.mpr hu).le,
    mul_rpow (mul_nonneg (bin_pos k.castSucc hp hu).le hx) hp.le,
    mul_rpow (bin_pos k.succ hp hu).le hy,
    mul_rpow (bin_pos k.castSucc hp hu).le hx] using ht

end TruthMines.Results.ManyAdder
