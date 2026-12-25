module

public import TruthMines.Results.WalshLower.Fourier

/-!
# Numerical estimates for the correction budget
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.WalshLower

open Finset Real
open scoped Classical BigOperators

/-- A group of 5504 factors costs strictly less than two in the
exponential tail bound. Split into short powers to keep the arithmetic
certificates small. -/
theorem group_cost (m : ℕ) :
    (1+1/8192:ℝ)^(5504*m) ≤ 2^m * (99/100)^m := by
  rw [pow_mul, ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [show 5504 = 128*43 from rfl, pow_mul]
  have h : (1+1/8192:ℝ)^128 ≤ 5079/5000 := by norm_num
  apply (pow_le_pow_left₀ (by positivity) h 43).trans
  norm_num

theorem group_amplitude {m : ℕ} {a : ℝ}
    (h : ((1/2:ℝ)^135)^m * a ≤ ((1/2)^135 * (1+1/8192))^(5504*m)) :
    a ≤ (1/2)^(742904*m) := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ((1/2:ℝ)^135)^m)
  apply h.trans
  rw [mul_pow]
  have hg : (1+1/8192:ℝ)^(5504*m) ≤ 2^m :=
    (group_cost m).trans (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (by norm_num) (by norm_num)))
  apply (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ ((1/2:ℝ)^135)^(5504*m))).trans
  rw [← pow_mul, ← pow_mul, ← pow_add,
    show 135*(5504*m) = (135*m + 742904*m) + m by omega, pow_add _ _ m,
    mul_assoc, ← mul_pow, one_div, inv_mul_cancel₀ (by norm_num), one_pow, mul_one]

private theorem negligible {m : ℕ} (hm : 10000 ≤ m) :
    ((m:ℝ)+1) * (99/100)^m ≤ 1/3000000 := by
  induction m, hm using Nat.le_induction with
  | base =>
    have h : (99/100:ℝ)^100 ≤ 1/2 := by norm_num
    rw [show 10000 = 100*100 from rfl, pow_mul]
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 100)
      (by positivity : 0 ≤ ((↑(100*100:ℕ)):ℝ)+1)).trans
    norm_num
  | succ m hm ih =>
    push_cast
    rw [pow_succ]
    have hm' : (10000:ℝ) ≤ m := by exact_mod_cast hm
    apply le_trans _ ih
    rw [mul_left_comm ((m:ℝ)+1+1), mul_comm (m+1:ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem power_mass {m d : ℕ} (hm : 10000 ≤ m) (hd : d < 707456*(m+1))
    {B : ℝ} (hb : 0 ≤ B)
    (h : (2:ℝ)^m * (1-B) ≤ 2 * (1+1/8192)^(5504*m)) :
    1/2 ≤ B^(d+1) := by
  have hc : 1-B ≤ 2*(99/100)^m := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^m)
    rw [mul_left_comm]
    exact h.trans (mul_le_mul_of_nonneg_left (group_cost m) (by norm_num))
  have hd' : ((d+1:ℕ):ℝ) ≤ 707456*((m:ℝ)+1) := by exact_mod_cast hd
  have he := (mul_le_mul_of_nonneg_left hc (by positivity : (0:ℝ) ≤ ↑(d+1:ℕ))).trans
    (mul_le_mul_of_nonneg_right hd' (by positivity))
  have hw := one_add_mul_le_pow (a := B-1) (by linarith) (d+1)
  rw [show 1+(B-1) = B by ring] at hw
  nlinarith [negligible hm]

theorem power_price {m d : ℕ} (hm : 10000 ≤ m) (hd : d < 707456*(m+1)) :
    ((1/2:ℝ)^(742904*m))^2 * (207/100)^(2*d) < 1/2 := by
  have hs : (207/100:ℝ)^20 ≤ 2^21 := by norm_num
  let k := (2*d)/20 + 1
  have h₁ : 2*d ≤ 20*k := by unfold k; omega
  have h₂ : 21*k+2 ≤ 742904*m*2 := by unfold k; omega
  have ht : (207/100:ℝ)^(2*d) ≤ 2^(21*k) := by
    apply (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 207/100) h₁).trans
    rw [pow_mul, pow_mul]
    exact pow_le_pow_left₀ (by positivity) hs k
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left ht (by positivity))
  rw [← pow_mul]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) h₂) (by positivity))
  rw [pow_add, mul_right_comm, ← mul_pow, one_div, inv_mul_cancel₀ (by norm_num), one_pow]
  norm_num

end TruthMines.Results.WalshLower
