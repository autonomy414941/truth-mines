module

public import TruthMines.Results.ProuhetTarryEscottDivisibility.Concentration
public import TruthMines.Results.ProuhetTarryEscottDivisibility.PrimePowerBounds
public import Mathlib.Tactic.IntervalCases

/-!
# The earlier prime-power bound as a consequence of the sharp thresholds
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.ProuhetTarryEscottDivisibility

variable {p s k : ℕ} {a b : Fin (k+1) → ℤ}

/-- A sufficient threshold depending only on the prime and requested exponent.
The list length is k+1, the degree of the matched power sums is k. -/
theorem Moments.prime_power_threshold (hm : Moments a b) (hp : p.Prime)
    (hk : 6 ≤ k) (hs : 1 ≤ s) (ht : (s+1) * (p^s * (p-1)) ≤ k) :
    (p : ℤ) ^ (s+1) * k.factorial ∣ constant a b := by
  apply hm.threshold_factorial hp
  by_cases h : p = 2
  · subst p
    cases s with
    | zero => omega
    | succ s =>
      cases s with
      | zero => exact le_trans (by decide : threshold 2 2 ≤ 6) hk
      | succ s =>
        have hb := (Nat.mul_le_mul_right (2^(s+1+1) * (2-1))
          (show 3 ≤ s+1+1+1 by omega)).trans ht
        rw [pow_succ 2 (s+1)] at hb
        change 5 * 2^(s+1) ≤ k
        omega
  by_cases h' : p = 3
  · subst p
    have hb := (Nat.mul_le_mul_right (3^s * (3-1)) (show 2 ≤ s+1 by omega)).trans ht
    simp only [threshold, ite_true, show (3 : ℕ) ≠ 2 by decide, ite_false, pow_succ]
    omega
  simp only [threshold, h, h', ite_false]
  exact (Nat.le_mul_of_pos_left _ (Nat.succ_pos s)).trans ht

end TruthMines.Results.ProuhetTarryEscottDivisibility
