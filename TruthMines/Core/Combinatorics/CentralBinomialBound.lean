module

public import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An upper bound for the middle binomial coefficient

The middle binomial coefficient satisfies `C(n, ⌊n / 2⌋) ≤ 2 ^ n / √(n + 1)`, stated without
square roots as `C(n, ⌊n / 2⌋) ^ 2 * (n + 1) ≤ 4 ^ n`.  Mathlib provides the cruder upper bound
`Nat.centralBinom_le_four_pow` and the lower bound
`Nat.four_pow_le_two_mul_add_one_mul_centralBinom`, `4 ^ m ≤ (2 * m + 1) * C(2m, m)`, which is
weaker than the upper bound here by a factor `√(2m + 1)`.

* `centralBinom_sq_mul_le`: `C(2m, m) ^ 2 * (2m + 1) ≤ 16 ^ m`;
* `choose_half_sq_mul_le`: `C(n, ⌊n / 2⌋) ^ 2 * (n + 1) ≤ 4 ^ n`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Combinatorics.CentralBinomialBound

/-- Squared central binomial coefficients: `C(2m, m) ^ 2 * (2m + 1) ≤ 16 ^ m`. -/
lemma centralBinom_sq_mul_le (m : ℕ) : m.centralBinom ^ 2 * (2 * m + 1) ≤ 16 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hrec := Nat.succ_mul_centralBinom_succ m
    have hpos : 0 < (m + 1) ^ 2 := by positivity
    refine Nat.le_of_mul_le_mul_left ?_ hpos
    calc (m + 1) ^ 2 * ((m + 1).centralBinom ^ 2 * (2 * (m + 1) + 1))
        = ((m + 1) * (m + 1).centralBinom) ^ 2 * (2 * m + 3) := by ring
      _ = 4 * (2 * m + 1) * (2 * m + 3) * (m.centralBinom ^ 2 * (2 * m + 1)) := by
          rw [hrec]; ring
      _ ≤ 4 * (2 * m + 1) * (2 * m + 3) * 16 ^ m := Nat.mul_le_mul_left _ ih
      _ ≤ (m + 1) ^ 2 * 16 ^ (m + 1) := by
          have : 4 * (2 * m + 1) * (2 * m + 3) ≤ (m + 1) ^ 2 * 16 := by nlinarith
          calc 4 * (2 * m + 1) * (2 * m + 3) * 16 ^ m ≤ (m + 1) ^ 2 * 16 * 16 ^ m :=
                Nat.mul_le_mul_right _ this
            _ = (m + 1) ^ 2 * 16 ^ (m + 1) := by ring

/-- The middle binomial coefficient is at most `2 ^ n / √(n + 1)`. -/
lemma choose_half_sq_mul_le (n : ℕ) : n.choose (n / 2) ^ 2 * (n + 1) ≤ 4 ^ n := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · have h := centralBinom_sq_mul_le m
    rw [Nat.centralBinom_eq_two_mul_choose] at h
    rw [Nat.mul_div_cancel_left m (by norm_num : 0 < 2), pow_mul]
    simpa using h
  · have h := centralBinom_sq_mul_le (m + 1)
    have hcb : (m + 1).centralBinom = 2 * (2 * m + 1).choose m := by
      rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (m + 1) = 2 * m + 1 + 1 by ring,
        Nat.choose_succ_succ, Nat.choose_symm_half]
      ring
    have hdiv : (2 * m + 1) / 2 = m := by omega
    rw [hcb] at h
    rw [hdiv]
    have h16 : (16 : ℕ) ^ (m + 1) = 4 * 4 ^ (2 * m + 1) := by
      rw [show (16 : ℕ) = 4 ^ 2 by norm_num, ← pow_mul]; ring
    rw [h16] at h
    nlinarith

end TruthMines.Core.Combinatorics.CentralBinomialBound
