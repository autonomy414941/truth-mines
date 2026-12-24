module

public import TruthMines.Core.NumberTheory.Analytic.DirichletAFE.ApproximateFunctionalEquation
public import TruthMines.Core.NumberTheory.Analytic.PrimeExponentialSum.DivisorSquares
public import Mathlib.Algebra.BigOperators.Module

/-!
# Divisor energy of the square of a Dirichlet L-function

The coefficients are exactly the character times the ordinary divisor
function. Summation by parts converts the existing unsmoothed divisor-square
mean into the harmonic log-fourth-power energy.
-/

@[expose] public section

open Complex Finset

namespace TruthMines.Core.NumberTheory.Analytic.DirichletMoments

open DirichletAFE

/-- The native Dirichlet convolution square is the character times the
number of divisors (zero at zero). -/
theorem powerCoefficients_two {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    powerCoefficients χ 2 n = χ (n : ZMod q) * (n.divisors.card : ℂ) := by
  classical
  rw [powerCoefficients, pow_two, ArithmeticFunction.mul_apply]
  calc
    _ = ∑ _p ∈ n.divisorsAntidiagonal, χ (n : ZMod q) := by
      refine sum_congr rfl fun p hp => ?_
      have h := Nat.mem_divisorsAntidiagonal.mp hp
      have h1 : p.1 ≠ 0 := fun he => h.2 (by simpa [he] using h.1.symm)
      have h2 : p.2 ≠ 0 := fun he => h.2 (by simpa [he] using h.1.symm)
      rw [← χ.apply_eq_toArithmeticFunction_apply h1, ← χ.apply_eq_toArithmeticFunction_apply h2,
        ← map_mul, ← Nat.cast_mul, h.1]
    _ = _ := by
      rw [← Nat.map_div_right_divisors, Finset.sum_const, Finset.card_map, nsmul_eq_mul, mul_comm]

/-- The harmonic divisor-square mean is at most twice the fourth power of
the natural harmonic logarithm. This is uniform down to N = 1. -/
theorem harmonic_divisor_square_le {N : ℕ} (hN : 0 < N) :
    (∑ n ∈ Icc 1 N, (n.divisors.card : ℝ)^2 / n) ≤ 2 * (1 + Real.log N)^4 := by
  let f (n : ℕ) : ℝ := (n : ℝ)⁻¹
  let g (n : ℕ) : ℝ := (n.divisors.card : ℝ)^2
  let L : ℝ := 1 + Real.log N
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hL : 1 ≤ L := by unfold L; linarith [Real.log_nonneg hN']
  have hG (n : ℕ) : (∑ i ∈ range (n + 1), g i) = ∑ i ∈ Ioc 0 n, g i := by
    have hs : range (n+1) = insert 0 (Ioc 0 n) := by
      ext i
      simp only [mem_range, mem_insert, mem_Ioc]
      omega
    rw [hs, sum_insert (by simp)]
    simp [g]
  have hGle (n : ℕ) (hn : 0 < n) (hnN : n ≤ N) :
      (∑ i ∈ Ioc 0 n, g i) ≤ (n : ℝ) * L^3 := by
    refine (sum_card_divisors_sq_le n).trans ?_
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hlog : Real.log n ≤ Real.log N := Real.log_le_log (by positivity) (by exact_mod_cast hnN)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply pow_le_pow_left₀ (by linarith [Real.log_nonneg hn1])
    unfold L
    linarith
  have hab := sum_Ioc_by_parts f g hN
  simp only [smul_eq_mul, Nat.zero_add, hG] at hab
  have hsur : ∑ i ∈ Ioc 0 N, f i * g i =
      f N * (∑ i ∈ Ioc 0 N, g i) +
        ∑ i ∈ Ioc 0 (N-1), (f i - f (i+1)) * (∑ j ∈ Ioc 0 i, g j) := by
    simp only [Ioc_self, sum_empty, mul_zero, sub_zero] at hab
    rw [hab, sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    exact sum_congr rfl fun i _ => by ring
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  have hfirst : f N * (∑ i ∈ Ioc 0 N, g i) ≤ L^3 := by
    calc _ ≤ f N * ((N : ℝ) * L^3) := mul_le_mul_of_nonneg_left (hGle N hN le_rfl) (by unfold f; positivity)
      _ = _ := by unfold f; field_simp
  have hterm (i : ℕ) (hi : i ∈ Ioc 0 (N-1)) :
      (f i - f (i+1)) * (∑ j ∈ Ioc 0 i, g j) ≤ L^3 * (i : ℝ)⁻¹ := by
    have hi' := mem_Ioc.mp hi
    have hiN : i ≤ N := by omega
    have hi0 : (0 : ℝ) < i := by exact_mod_cast hi'.1
    have hi1 : (0 : ℝ) < (i : ℝ)+1 := by positivity
    have hd : 0 ≤ f i - f (i+1) := by
      unfold f
      push_cast
      exact sub_nonneg.mpr (inv_anti₀ hi0 (by linarith))
    calc _ ≤ (f i - f (i+1)) * ((i : ℝ)*L^3) := mul_le_mul_of_nonneg_left (hGle i hi'.1 hiN) hd
      _ = L^3 * ((i : ℝ)+1)⁻¹ := by unfold f; push_cast; field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (inv_anti₀ hi0 (by linarith)) (by positivity)
  have hset : Ioc 0 N = Icc 1 N := by ext i; simp only [mem_Ioc, mem_Icc]; omega
  have hsub : Ioc 0 (N-1) ⊆ Icc 1 N := by intro i hi; simp only [mem_Ioc, mem_Icc] at *; omega
  calc (∑ n ∈ Icc 1 N, (n.divisors.card : ℝ)^2 / n) =
      ∑ i ∈ Ioc 0 N, f i * g i := by
        rw [hset]
        exact sum_congr rfl fun i _ => by unfold f g; ring
    _ ≤ L^3 + L^3 * (∑ i ∈ Ioc 0 (N-1), (i : ℝ)⁻¹) := by
      rw [hsur, show L^3 * (∑ i ∈ Ioc 0 (N-1), (i : ℝ)⁻¹) =
        ∑ i ∈ Ioc 0 (N-1), L^3 * (i : ℝ)⁻¹ by rw [mul_sum]]
      exact add_le_add hfirst (sum_le_sum hterm)
    _ ≤ L^3 + L^3 * (∑ i ∈ Icc 1 N, (i : ℝ)⁻¹) := by
      have hmono : (∑ i ∈ Ioc 0 (N-1), (i : ℝ)⁻¹) ≤ ∑ i ∈ Icc 1 N, (i : ℝ)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hmono (by positivity : 0 ≤ L^3))
    _ ≤ L^3 + L^3 * L := by
      gcongr
      exact Sieve.sum_inv_le_log N hN
    _ ≤ 2 * L^4 := by
      have h := mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ L^3)
      nlinarith only [h]

end TruthMines.Core.NumberTheory.Analytic.DirichletMoments
