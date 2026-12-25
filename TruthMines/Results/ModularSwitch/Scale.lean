module

public import TruthMines.Results.ModularSwitch.Statement
public import Mathlib.Tactic.Ring

/-!
# An integral exponential estimate without logarithmic rounding
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ModularSwitch

open Finset

private theorem bernoulli_nat (x k : ℕ) : (x+k)*x^k ≤ x*(x+1)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      (x+k.succ)*x^k.succ ≤ (x+k.succ)*x^k.succ + k*x^k := Nat.le_add_right _ _
      _ = ((x+k)*x^k)*(x+1) := by rw [pow_succ, Nat.succ_eq_add_one]; ring
      _ ≤ x*(x+1)^k*(x+1) := Nat.mul_le_mul_right _ ih
      _ = x*(x+1)^k.succ := by rw [pow_succ, mul_assoc]

theorem exponential {m k B V : ℕ} (hm : 2 ≤ m) (hB : 0 < B)
    (h : m^((m-1)*(k*B)) ≤ V^B * (m-1)^((m-1)*(k*B))) : 2^k ≤ V := by
  have hx : 0 < m-1 := by omega
  have hh : 2*(m-1)^(m-1) ≤ m^(m-1) := by
    apply Nat.le_of_mul_le_mul_left _ hx
    rw [← mul_assoc, show (m-1)*2 = (m-1)+(m-1) by omega]
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ m)] using bernoulli_nat (m-1) (m-1)
  have hpow := Nat.pow_le_pow_left hh (k*B)
  rw [mul_pow, ← pow_mul, ← pow_mul, pow_mul 2 k B] at hpow
  exact (Nat.pow_le_pow_iff_left hB.ne').mp
    (Nat.le_of_mul_le_mul_right (hpow.trans h) (Nat.pow_pos hx))


end TruthMines.Results.ModularSwitch
