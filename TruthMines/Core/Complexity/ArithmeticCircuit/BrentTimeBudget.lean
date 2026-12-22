module

public import TruthMines.Core.Complexity.ArithmeticCircuit.BrentDecomposition
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-!
# Integer depth budgets in Brent's simultaneous recursion

The induction works with the integer part of `log₂((n-1)^4)` (and elementary
values below four atoms). The threshold inequalities use exact natural
arithmetic, avoiding numerical approximations to the logarithm. Replacing the
ceiling at an exact power of two by floor plus one leaves enough slack for the
published bound on the final value depth.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Complexity.DivisionFree.Brent

/-- Common deadline for affine coefficients; the value deadline is three ticks earlier. -/
def budget (n : ℕ) := if n ≤ 3 then n + 2 else Nat.log 2 ((n - 1) ^ 4) + 1

/-- The smallest integer at least `(7n+5)/12`: threshold for cutting a value expression. -/
def valueThreshold (n : ℕ) := (7 * n + 16) / 12

/-- The smallest integer at least `(n+1)/2`: threshold along a designated path. -/
def pathThreshold (n : ℕ) := (n + 2) / 2

theorem valueThreshold_valid {n : ℕ} (h : 8 ≤ n) :
    1 < valueThreshold n ∧ valueThreshold n ≤ n := by unfold valueThreshold; omega

theorem pathThreshold_valid {n : ℕ} (h : 8 ≤ n) :
    1 < pathThreshold n ∧ pathThreshold n ≤ n := by unfold pathThreshold; omega

theorem budget_small {n : ℕ} (h : n ≤ 7) : n - 1 ≤ budget n - 3 := by
  interval_cases n <;> decide

private theorem log_mul_pow_two (z d : ℕ) (hz : z ≠ 0) :
    Nat.log 2 (z * 2 ^ d) = Nat.log 2 z + d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, ← Nat.mul_assoc, Nat.log_mul_base (by decide) (Nat.mul_ne_zero hz (by positivity)), ih]
    omega

theorem budget_large {n : ℕ} (h : 8 ≤ n) : 12 ≤ budget n := by
  rw [budget, ite_eq_right (by omega)]
  have hl := Nat.log_mono_right (b := 2) (Nat.pow_le_pow_left (by omega : 7 ≤ n - 1) 4)
  have hc : Nat.log 2 (7 ^ 4) = 11 := by decide
  omega

private theorem saved_ticks {j n d : ℕ} (hn : 8 ≤ n) (hd : d ≤ 5)
    (pow : (j - 1) ^ 4 * 2 ^ d ≤ (n - 1) ^ 4) : budget j + d ≤ budget n := by
  by_cases hj : j ≤ 3
  · rw [budget, ite_eq_left hj]
    have hlarge := budget_large hn
    omega
  · have hlog := Nat.log_mono_right (b := 2) pow
    rw [log_mul_pow_two _ _ (pow_ne_zero 4 (by omega : j - 1 ≠ 0))] at hlog
    simp only [budget, ite_eq_right hj, ite_eq_right (by omega : ¬n ≤ 3)]
    omega

private theorem save_five {j n : ℕ} (hn : 8 ≤ n)
    (h : 12 * (j - 1) ≤ 5 * (n - 1)) : budget j + 5 ≤ budget n := by
  apply saved_ticks hn (by decide)
  have hpow := Nat.pow_le_pow_left h 4
  norm_num [mul_pow] at hpow ⊢
  omega

private theorem save_three {j n : ℕ} (hn : 8 ≤ n)
    (h : 12 * (j - 1) ≤ 7 * (n - 1)) : budget j + 3 ≤ budget n := by
  apply saved_ticks hn (by decide)
  have hpow := Nat.pow_le_pow_left h 4
  norm_num [mul_pow] at hpow ⊢
  omega

private theorem save_four {j n : ℕ} (hn : 8 ≤ n)
    (h : 2 * (j - 1) ≤ n - 1) : budget j + 4 ≤ budget n := by
  apply saved_ticks hn (by decide)
  have hpow := Nat.pow_le_pow_left h 4
  simpa [mul_pow, Nat.mul_comm] using hpow

/-- A half-size piece has a four-tick reserve even in the first nontrivial
ordered-expression recursions (five through seven atoms). -/
theorem budget_half_reserve {n j : ℕ} (hn : 5 ≤ n) (h : 2*(j-1) ≤ n-1) :
    budget j + 4 ≤ budget n := by
  by_cases h8 : 8 ≤ n
  · exact save_four h8 h
  · have h7 : n ≤ 7 := by omega
    have h4 : j ≤ 4 := by omega
    interval_cases n <;> interval_cases j <;> first | omega | decide

theorem budget_le_large {j n : ℕ} (hn : 8 ≤ n) (h : j ≤ n) : budget j ≤ budget n := by
  have hx : (j - 1) ^ 4 * 2 ^ 0 ≤ (n - 1) ^ 4 := by
    simpa only [pow_zero, mul_one] using Nat.pow_le_pow_left (Nat.sub_le_sub_right h 1) 4
  simpa using saved_ticks hn (d := 0) (by decide) hx

variable {K : Type*} [CommRing K] {n : ℕ} {f a b : Poly K}

/-- All three pieces of the ordinary value split fit their actual deadlines. -/
theorem ValueCut.deadlines (s : ValueCut K n f (valueThreshold n)) (hn : 8 ≤ n) :
    budget s.outside + 5 ≤ budget n ∧ budget s.leftSize + 3 ≤ budget n ∧
      budget s.rightSize + 3 ≤ budget n := by
  have hc := s.leafCount
  have hcut := s.reaches
  have hl := s.smallLeft
  have hr := s.smallRight
  unfold valueThreshold at *
  exact ⟨save_five hn (by omega), save_three hn (by omega), save_three hn (by omega)⟩

/-- The two contexts have a four-tick reserve. The unmarked sibling may be large,
but its ordinary value circuit is available using the unshifted parent budget. -/
theorem AffineCut.deadlines (s : AffineCut K n a b (pathThreshold n)) (hn : 8 ≤ n) :
    budget s.outside + 4 ≤ budget n ∧ budget s.innerSize + 4 ≤ budget n ∧
      budget s.sideSize ≤ budget n := by
  have hc := s.leafCount
  have hcut := s.reaches
  have hi := s.smallInner
  have ho := s.outer.leaves_pos
  have hin := s.inner.leaves_pos
  unfold pathThreshold at *
  exact ⟨save_four hn (by omega), save_four hn (by omega), budget_le_large hn (by omega)⟩

/-- The integer recursion deadline implies the published real-valued deadline,
including the one-atom, zero-time case. -/
theorem value_deadline_real {n : ℕ} (hn : 0 < n) :
    ((budget n - 3 : ℕ) : ℝ) ≤ 4 * Real.logb 2 (n : ℝ) := by
  by_cases h1 : n = 1
  · subst n; simp [budget]
  have htwo : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  by_cases h3 : n ≤ 3
  · have hl : (1 : ℝ) ≤ Real.logb 2 n := by
      simpa using (Real.logb_le_logb_of_le (by norm_num : 1 < (2 : ℝ))
        (by norm_num : 0 < (2 : ℝ)) htwo)
    have hs : ((budget n - 3 : ℕ) : ℝ) ≤ 2 := by
      exact_mod_cast (show budget n - 3 ≤ 2 by rw [budget, ite_eq_left h3]; omega)
    linarith
  · have hd : budget n - 3 ≤ Nat.log 2 ((n - 1) ^ 4) := by rw [budget, ite_eq_right h3]; omega
    have hf := Real.natLog_le_logb ((n - 1) ^ 4) 2
    have hm : Real.logb 2 ((n - 1 : ℕ) : ℝ) ≤ Real.logb 2 (n : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast (show 0 < n - 1 by omega))
        (by exact_mod_cast (Nat.sub_le n 1))
    push_cast at hf
    rw [Real.logb_pow] at hf
    have hc : ((budget n - 3 : ℕ) : ℝ) ≤ (Nat.log 2 ((n - 1) ^ 4) : ℝ) := by exact_mod_cast hd
    norm_num at hf
    linarith

end TruthMines.Core.Complexity.DivisionFree.Brent
