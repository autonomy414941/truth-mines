import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Bounds

/-! Numerical conversion of the grid estimate. -/

namespace TruthMines.ExponentialRank
open Finset

theorem exp_one : Real.exp 1 ≤ 3 := by
  have hh := (le_abs_self _).trans (Real.exp_bound (x := 1) (by norm_num) (n := 2) (by decide))
  norm_num [Finset.sum_range_succ, Nat.factorial] at hh
  linarith

theorem choose_le (s r : ℕ) : (s * r).choose r ≤ (3 * s) ^ r := by
  suffices h : (((s * r).choose r : ℕ) : ℝ) ≤ (3 * (s : ℝ)) ^ r by exact_mod_cast h
  calc
    _ ≤ ((s * r : ℕ) : ℝ)^r / r.factorial := Nat.choose_le_pow_div _ _
    _ = ((r : ℝ)^r / r.factorial) * s^r := by rw [Nat.cast_mul, mul_pow]; ring
    _ ≤ Real.exp r * (s : ℝ)^r :=
      mul_le_mul_of_nonneg_right (Real.pow_div_factorial_le_exp _ (by positivity) r) (by positivity)
    _ = (Real.exp 1)^r * (s : ℝ)^r := by rw [← Real.exp_nat_mul, mul_one]
    _ ≤ _ := by rw [mul_pow]; gcongr; exact exp_one

theorem grid_probability {q s r n z : ℕ} (hq : (3*s)^2 ≤ q) (hq' : 1 < q)
    (hr : r ≤ n) (hz : z ≤ q ^ (n-r) * (s*r).choose r) :
    ((z : ℝ) / q^n)^2 * q^r ≤ 1 := by
  have hc : z^2 * q^r ≤ (q^n)^2 := by
    calc
      _ ≤ (q ^ (n-r) * (3*s)^r)^2 * q^r := by
        gcongr
        exact hz.trans (Nat.mul_le_mul_left _ (choose_le s r))
      _ = (q ^ (n-r))^2 * ((3*s)^2)^r * q^r := by
        rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm r 2]
      _ ≤ (q ^ (n-r))^2 * q^r * q^r := by gcongr
      _ = (q^n)^2 := by rw [mul_assoc, ← sq, ← mul_pow, ← pow_add, Nat.sub_add_cancel hr]
  have hq₀ : (0 : ℝ) < q := by exact_mod_cast Nat.zero_lt_of_lt hq'
  rw [div_pow, div_mul_eq_mul_div, div_le_one (by positivity)]
  exact_mod_cast hc

end TruthMines.ExponentialRank
