module

public import TruthMines.StrongCancellation.Average

/-!
# An integer bound for strongly cancellative sets

On k chains of cardinality m the exponential factor is
(m^(m²)/(m−1)^((m−1)²))^(1/(4m)). This is at most
exp(1/4)√m. We retain all exponents in natural numbers
and allow sets of size zero or one.
-/

@[expose] public section

noncomputable section

namespace TruthMines.StrongCancellation

open Finset Real
open scoped Classical
open TruthMines.Core.InformationTheory

variable {m k : ℕ}

theorem cost_formula (hm : 2 ≤ m) :
    2*m*cost m = (m:ℝ)^2*log m - (m-1:ℝ)^2*log (m-1:ℝ) := by
  have hh : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0:ℝ) < m := by linarith
  have hu : 0 < (m:ℝ)-1 := by linarith
  rw [cost,corrected,area,show 1-1/(m:ℝ) = (m-1:ℝ)/m by field_simp]
  simp only [negMulLog_def,log_div one_ne_zero hp.ne',log_one,log_div hu.ne' hp.ne']
  field_simp
  ring

/-- Finite bound with no logarithms or asymptotic notation. -/
theorem strong_bound (hm : 2 ≤ m) (C : Finset (Fin k → Fin m)) (h : Strong C) :
    (C.card-1)^(4*m) * (m-1)^((m-1)^2*k) ≤ m^(m^2*k) := by
  by_cases hc : 2 ≤ C.card
  · have hh := (bound (m := fun _ : Fin k ↦ m) (fun _ ↦ hm) h hc).1
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
    have hu : 0 < m-1 := by omega
    have hv : 0 < C.card-1 := by omega
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_pow]
    rw [← log_le_log_iff (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow]
    push_cast [Nat.cast_sub (show 1 ≤ m by omega),Nat.cast_sub (show 1 ≤ C.card by omega)]
    have he := congrArg (fun z : ℝ ↦ k*z) (cost_formula hm)
    linarith only [he,mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*(m:ℝ) by positivity)]
  rw [show C.card-1 = 0 by omega,zero_pow (show 4*m ≠ 0 by omega),zero_mul]
  exact Nat.zero_le _


end TruthMines.StrongCancellation
