import TruthMines.ExponentialRank.Uniform

/-! An integer formulation of the subexponential overhead. -/

namespace TruthMines.ExponentialRank

private theorem cube_bound (m : ℕ) (hm : 10 ≤ m) : m^3 ≤ 2^m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [pow_succ 2]
    have h₁ : 10 * m^2 ≤ m^3 := by nlinarith [Nat.mul_le_mul_right (m^2) hm]
    have h₂ : 10 * m ≤ m^2 := by nlinarith
    nlinarith

theorem overhead_bound (s k : ℕ) (hs : 2 ^ (10 + 16*k) ≤ s) :
    (57330 * overhead s)^k ≤ 2 ^ s := by
  let m := Nat.log 2 s
  have hm : 10 + 16*k ≤ m := Nat.le_log_of_pow_le (by decide : 1 < 2) hs
  have h₀ : 0 < s := lt_of_lt_of_le (by positivity) hs
  have h₁ : 3*s ≤ 2 ^ (m+3) := by
    have hh : s < 2 ^ (m+1) := Nat.lt_pow_succ_log_self (by decide) _
    rw [show m+3 = (m+1)+2 by omega, pow_add]
    omega
  have h₂ : (16 + (m+3)*4*(m+1)) * k ≤ s := by
    calc
      _ ≤ (16*m^2) * k := Nat.mul_le_mul_right _ (by nlinarith)
      _ ≤ m^3 := by nlinarith [Nat.mul_le_mul_right (m^2) (show 16*k ≤ m by omega)]
      _ ≤ 2^m := cube_bound m (by omega)
      _ ≤ s := Nat.pow_log_le_self _ h₀.ne'
  calc
    _ ≤ (2^16 * ((2 ^ (m+3))^4) ^ (m+1))^k := by unfold overhead; gcongr; decide
    _ = 2 ^ ((16 + (m+3)*4*(m+1))*k) := by
      conv_rhs => rw [pow_mul, pow_add, pow_mul _ _ (m+1), pow_mul _ _ 4]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) h₂

end TruthMines.ExponentialRank
