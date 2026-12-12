module

public import TruthMines.ProuhetTarryEscottDivisibility.Concentration
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Data.Nat.Choose.Factorization

/-!
# Explicit degree thresholds for extra prime powers

For k ≥ 6 and t ≥ 2, the threshold t (p−1) p^(t−1) suffices for the
divisor p^t k!. We force agreement at the preceding period, then use
concentration and Legendre's bound to handle a discrepancy at the last step.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ProuhetTarryEscottDivisibility

variable {p s k m : ℕ} {a b : Fin (k+1) → ℤ}

/-- At the stated threshold the shorter period is already forced by size. -/
private lemma preceding_period (hm : Moments a b) (hp : p.Prime) (hs : 1 ≤ s)
    (hsm : s+1 ≤ m) (hl : m * (p^s * (p-1)) ≤ k) (hu : k < (m+1) * (p^s * (p-1))) :
    Balanced a b (p^s) := by
  have hq : p^s * (p-1) < p^m := by
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_right hp.pos hsm)
    rw [pow_succ]
    exact Nat.mul_lt_mul_of_pos_left (by have := hp.two_le; omega) (pow_pos hp.pos _)
  have hsize : k+1 < p^(m*p) := by
    have h := Nat.mul_lt_mul_of_le_of_lt
      (Nat.lt_pow_self (n := m) hp.one_lt) hq (pow_pos hp.pos m)
    apply lt_of_le_of_lt hu h |>.trans_le
    rw [← pow_add, ← mul_two]
    exact Nat.pow_le_pow_right hp.pos (Nat.mul_le_mul_left _ hp.two_le)
  cases s with
  | zero => omega
  | succ s =>
    apply hm.balanced_pow hp _ hsize
    rw [mul_assoc m, ← mul_assoc p, ← pow_succ']
    exact Nat.lt_succ_of_le hl

private lemma margin_growth (hp : p.Prime) {j : ℕ} (hj : j ≤ m)
    (h : s + (j+1)*p^s ≤ s*p^j) : s + (m+1)*p^s ≤ s*p^m := by
  induction m, hj using Nat.le_induction with
  | base => exact h
  | succ m _ ih =>
    have hl : p^s ≤ (m+1)*p^s := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have he := Nat.mul_le_mul_left (s*p^m) hp.two_le
    rw [pow_succ, ← mul_assoc, Nat.succ_mul (m+1)]
    omega

private lemma large_margin (hp : p.Prime) (hsm : s+1 ≤ m)
    (h : s+3 ≤ s*p) : s + (m+1)*p^s ≤ s*p^m := by
  apply margin_growth hp hsm
  have hi := Nat.mul_le_mul_right (p^s) h
  have hj : s < p^s := Nat.lt_pow_self hp.one_lt
  rw [pow_succ', ← mul_assoc]
  rw [show s+3 = (s+1+1)+1 by omega, Nat.succ_mul (s+1+1)] at hi
  omega

private lemma sufficient_margin (hp : p.Prime)
    (hu : k < (m+1) * (p^s * (p-1))) (h : s + (m+1)*p^s ≤ s*p^m) :
    ¬ (p : ℤ) ^ (s * p^m) ∣ (p : ℤ) ^ s * k.factorial := by
  have hval : k.factorial.factorization p < (m+1)*p^s := by
    refine lt_of_le_of_lt (Nat.factorization_factorial_le_div_pred hp k)
      ((Nat.div_lt_iff_lt_mul (by have := hp.two_le; omega)).mpr ?_)
    rwa [mul_assoc]
  rw [← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_mul, Int.natCast_dvd_natCast,
    hp.pow_dvd_iff_le_factorization (mul_ne_zero (pow_ne_zero _ hp.ne_zero)
      (Nat.factorial_ne_zero _)), Nat.factorization_mul (pow_ne_zero _ hp.ne_zero)
      (Nat.factorial_ne_zero _), Finsupp.add_apply, Nat.factorization_pow_self hp]
  omega

/-- A sufficient threshold depending only on the prime and requested exponent.
The list length is k+1, the degree of the matched power sums is k. -/
theorem Moments.prime_power_threshold (hm : Moments a b) (hp : p.Prime)
    (hk : 6 ≤ k) (hs : 1 ≤ s) (ht : (s+1) * (p^s * (p-1)) ≤ k) :
    (p : ℤ) ^ (s+1) * k.factorial ∣ constant a b := by
  let m := k / (p^s * (p-1))
  have hpos : 0 < p^s * (p-1) := Nat.mul_pos (pow_pos hp.pos _) (by have := hp.two_le; omega)
  have hsm : s+1 ≤ m := (Nat.le_div_iff_mul_le hpos).mpr ht
  have hl : m * (p^s * (p-1)) ≤ k := Nat.div_mul_le_self _ _
  have hu : k < (m+1) * (p^s * (p-1)) := by
    rw [mul_comm]
    exact Nat.lt_mul_div_succ _ hpos
  have hb := preceding_period hm hp hs hsm hl hu
  apply hm.refine_factorial hp hb hl
  by_cases h : s+3 ≤ s*p
  · exact sufficient_margin hp hu (large_margin hp hsm h)
  have he : p = 2 ∧ (s = 1 ∨ s = 2) ∨ p = 3 ∧ s = 1 := by
    have h₁ := Nat.mul_le_mul_left s hp.two_le
    have h₂ := hp.two_le
    by_cases h₃ : s = 1
    · subst s
      simp only [one_mul] at h
      omega
    have h₄ := Nat.mul_le_mul_right p (show 2 ≤ s by omega)
    omega
  rcases he with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
  · by_cases hj : 4 ≤ m
    · exact sufficient_margin hp hu (margin_growth hp hj (by decide))
    norm_num [m] at hj ⊢
    have : k < 8 := by omega
    interval_cases k <;> decide +kernel
  · by_cases hj : 4 ≤ m
    · exact sufficient_margin hp hu (margin_growth hp hj (by decide))
    norm_num [m] at ht hj ⊢
    have : k < 16 := by omega
    interval_cases k <;> decide +kernel
  · by_cases hj : 3 ≤ m
    · exact sufficient_margin hp hu (margin_growth hp hj (by decide))
    norm_num [m] at ht hj ⊢
    have : k < 18 := by omega
    interval_cases k <;> decide +kernel

end TruthMines.ProuhetTarryEscottDivisibility
