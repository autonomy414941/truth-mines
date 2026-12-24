module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# The classical subpower bound for the divisor function

For every positive exponent, the cardinality of the native divisor finset is
bounded by a constant times that power of the integer. The proof uses
Mathlib's exact prime-factor product for the divisor cardinality: only the
finitely many primes smaller than the exponent-dependent threshold need a
constant factor. This is the elementary divisor estimate used in Davenport,
*Analytic Methods for Diophantine Equations and Diophantine Inequalities*,
Chapter 3, equation (3.3).

The estimate previously lived in the degree-two Manin problem's tail
truncation module. Its statement is preserved there as a wrapper.
-/

@[expose] public section

open Finset

namespace TruthMines.Core.NumberTheory.Sieve

/-- For every `ε > 0`, the usual divisor count is uniformly `O_ε(n^ε)`
on the positive integers. -/
theorem card_divisors_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  let η := ε * Real.log 2
  have hη : 0 < η := mul_pos hε (Real.log_pos (by norm_num))
  let C₀ := 1 + 1 / η
  have hC₀ : 1 ≤ C₀ := by unfold C₀; linarith [div_nonneg zero_le_one hη.le]
  let P := ⌈(2 : ℝ) ^ (1 / ε)⌉₊
  let g (p : ℕ) : ℝ := if p ≤ P then C₀ else 1
  have hprime (p e : ℕ) (hp : p.Prime) :
      (e : ℝ) + 1 ≤ g p * ((p : ℝ) ^ e) ^ ε := by
    have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    by_cases h : p ≤ P
    · have hexp : Real.exp (η * (e : ℝ)) ≤ ((p : ℝ) ^ e) ^ ε := by
        rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (p : ℝ) ^ e), Real.log_pow]
        apply Real.exp_le_exp.mpr
        unfold η
        calc
          _ = ε * (Real.log 2) * (e : ℝ) := rfl
          _ ≤ ε * Real.log (p : ℝ) * e := by gcongr
          _ = _ := by ring
      have hlin := Real.add_one_le_exp (η * (e : ℝ))
      have he : (e : ℝ) ≤ Real.exp (η * e) / η := by
        rw [le_div_iff₀ hη]
        linarith
      have hE : 1 ≤ Real.exp (η * e) := by linarith [mul_nonneg hη.le (Nat.cast_nonneg (α := ℝ) e)]
      calc
        _ ≤ Real.exp (η * e) / η + Real.exp (η * e) := add_le_add he hE
        _ = C₀ * Real.exp (η * e) := by unfold C₀; ring
        _ ≤ _ := by simp only [g, ite_eq_left h]; exact mul_le_mul_of_nonneg_left hexp (by linarith)
    · have hpP : (2 : ℝ) ^ (1 / ε) ≤ p :=
        (Nat.le_ceil _).trans (by exact_mod_cast (lt_of_not_ge h).le)
      have hpow : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
        calc
          _ = ((2 : ℝ) ^ (1 / ε)) ^ ε := by
            rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel hε.ne', Real.rpow_one]
          _ ≤ _ := Real.rpow_le_rpow (by positivity) hpP hε.le
      have he : (e : ℝ) + 1 ≤ (2 : ℝ) ^ e := by exact_mod_cast (Nat.lt_two_pow_self (n := e))
      simp only [g, ite_eq_right h, one_mul]
      have hcomm : ((p : ℝ) ^ e) ^ ε = ((p : ℝ) ^ ε) ^ e := by
        rw [← Real.rpow_natCast (p : ℝ) e, ← Real.rpow_mul hp0.le, mul_comm,
          Real.rpow_mul hp0.le, Real.rpow_natCast]
      rw [hcomm]
      exact he.trans (pow_le_pow_left₀ (by norm_num) hpow e)
  refine ⟨C₀ ^ (P + 1), one_le_pow₀ hC₀, ?_⟩
  intro n hn
  have hn0 : n ≠ 0 := by omega
  have hprod : (∏ p ∈ n.primeFactors, g p) ≤ C₀ ^ (P + 1) := by
    have he : (∏ p ∈ n.primeFactors, g p) = ∏ _p ∈ n.primeFactors.filter (· ≤ P), C₀ := by
      rw [Finset.prod_filter]
    rw [he, prod_const]
    apply pow_le_pow_right₀ hC₀
    have hsub : n.primeFactors.filter (· ≤ P) ⊆ range (P + 1) := by
      intro p hp
      exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hp).2)
    simpa only [card_range] using card_le_card hsub
  have hfactor : (∏ p ∈ n.primeFactors, ((p : ℝ) ^ n.factorization p) ^ ε) = (n : ℝ) ^ ε := by
    rw [Real.finsetProd_rpow _ _ (fun _ _ ↦ by positivity)]
    congr 1
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn0).symm
  rw [Nat.card_divisors hn0, Nat.cast_prod]
  push_cast
  calc
    _ ≤ ∏ p ∈ n.primeFactors, g p * ((p : ℝ) ^ n.factorization p) ^ ε :=
      Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
        (fun p hp ↦ hprime p _ (Nat.prime_of_mem_primeFactors hp))
    _ = (∏ p ∈ n.primeFactors, g p) * (n : ℝ) ^ ε := by rw [prod_mul_distrib, hfactor]
    _ ≤ _ := mul_le_mul_of_nonneg_right hprod (by positivity)

end TruthMines.Core.NumberTheory.Sieve
