module

public import TruthMines.Results.PositiveTwists.Numerators

/-! # Separation of the nonlinear prime and prime power majorants -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory Complex
open scoped ComplexConjugate

namespace Local

variable {b : ℕ}

open scoped Classical

variable {ℓ p : Nat.Primes} {R : ℝ} {a a' : ℂ × ℂ} {t u : Free b} {k : ℕ}

/-- Two factors of p^(-7/20) gained at the first power, one at the second.
At the auxiliary prime we keep the full numerator. -/
def saving (ℓ p : Nat.Primes) (k : ℕ) :=
  pweight p (7/20) ^ (3-k) + if p = ℓ then (1:ℝ) else 0

def primeMajor (ℓ p : Nat.Primes) :=
  pweight p (21/20) + if p = ℓ then (1:ℝ) else 0

def powerMajor (n : ℕ) := Prime.ratio ^ (n+1-3)

theorem saving_pos (ℓ p : Nat.Primes) (k : ℕ) : 0 < saving ℓ p k := by
  have := pw_pos p (7/20)
  unfold saving
  split <;> positivity

theorem full_saving (h : 3 ≤ k ∨ p = ℓ) : 1 ≤ saving ℓ p k := by
  have := pw_pos p (7/20)
  unfold saving
  rcases h with hk|hp
  · rw [Nat.sub_eq_zero_of_le hk, pow_zero]
    split <;> norm_num
  rw [ite_eq_left hp]
  exact le_add_of_nonneg_left (by positivity)

theorem prime_pos (ℓ p : Nat.Primes) : 0 < primeMajor ℓ p := by
  have := pw_pos p (21/20)
  unfold primeMajor
  split <;> positivity

theorem power_pos (n : ℕ) : 0 < powerMajor n := pow_pos Prime.ratio_pos _

theorem prime_sum (ℓ : Nat.Primes) : Summable (primeMajor ℓ) := by
  have h : Summable (fun p => if p = ℓ then (1:ℝ) else 0) :=
    summable_of_ne_finset_zero (s := {ℓ}) (fun p hp => ite_eq_right (by simpa using hp))
  exact (pw_sum (by norm_num : (1:ℝ) < 21/20)).add h

theorem power_sum_major : Summable powerMajor := by
  rw [← summable_nat_add_iff 2]
  simpa [powerMajor, show ∀ n : ℕ, n+2+1-3 = n from fun _ => by omega] using
    summable_geometric_of_lt_one Prime.ratio_pos.le Prime.ratio_lt

theorem powers (p : Nat.Primes) (k : ℕ) :
    pweight p (7/20) ^ (3-k) * pweight p (7/20) ^ k ≤
      pweight p (21/20) * Prime.ratio ^ (k-3) := by
  have he : 3-k+k = 3+(k-3) := by omega
  have hc : pweight p (7/20) ^ 3 = pweight p (21/20) := by rw [pw_pow]; norm_num
  rw [← pow_add, he, pow_add, hc]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (pw_pos _ _).le (Prime.weight_ratio p le_rfl) _) (pw_pos _ _).le

theorem saved_bound (ℓ p : Nat.Primes) (n : ℕ) {s : ℂ} (hs : 7/20 ≤ s.re) :
    saving ℓ p (n+1) * ‖inversePower p s‖^(n+1) ≤ primeMajor ℓ p * powerMajor n := by
  rw [inversePower_norm]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pw_pos _ _).le
    (pw_anti p hs) _) (saving_pos _ _ _).le).trans ?_
  rw [saving, primeMajor, powerMajor, add_mul, add_mul]
  apply add_le_add (powers p (n+1))
  have he := pow_le_pow_left₀ (pw_pos _ _).le (Prime.weight_ratio p le_rfl) (n+1)
  exact mul_le_mul_of_nonneg_left (he.trans (pow_le_pow_of_le_one Prime.ratio_pos.le
    Prime.ratio_lt.le (Nat.sub_le _ _))) (by split <;> norm_num)

theorem centered {z : ℂ} (hz : -(3/20 : ℝ) < z.re) : 7/20 ≤ (1/2+z).re := by
  rw [add_re, div_ofNat_re, one_re]
  linarith

end Local

end TruthMines.Results.PositiveTwists
