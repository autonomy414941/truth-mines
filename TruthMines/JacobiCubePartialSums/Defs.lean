import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Partial sums of Jacobi's cube identity

Jacobi's identity expands the cube of Euler's product as
`∏_{m ≥ 1} (1 - q^m)^3 = ∑_{k ≥ 0} (-1)^k (2k+1) q^{k(k+1)/2}` for `|q| < 1`.
In the variable `z = q^{1/2}` the partial sums are the polynomials
`p_n(z) = ∑_{k=0}^n (-1)^k (2k+1) z^{k(k+1)}`
of A. Vishnyakova's conjecture (AIM workshop on stability, hyperbolicity and zero localization of
functions, 2011, AimPL Conjecture 8.1).

This file defines `p_n` as a real polynomial, the full series
`P(z) = ∑_{k ≥ 0} (-1)^k (2k+1) z^{k(k+1)}` together with the termwise derivative series, and
records the evaluation formulas used later.
-/

set_option autoImplicit false

namespace TruthMines.JacobiCubePartialSums

open Polynomial Finset

/-- Vishnyakova's polynomial `p_n(z) = ∑_{k=0}^n (-1)^k (2k+1) z^{k(k+1)}`, the `n`-th partial sum
of Jacobi's cube identity in the variable `z = q^{1/2}`. -/
noncomputable def jacobiCubePartialSum (n : ℕ) : ℝ[X] :=
  ∑ k ∈ range (n + 1), C ((-1 : ℝ) ^ k * (2 * k + 1)) * X ^ (k * (k + 1))

/-- Absolute value of the `k`-th term of `p_n(z)`: `a_k(z) = (2k+1) z^{k(k+1)}`. -/
noncomputable def term (z : ℝ) (k : ℕ) : ℝ := (2 * k + 1) * z ^ (k * (k + 1))

/-- Absolute value of the `k`-th term of `z p_n'(z)`: `c_k(z) = k(k+1)(2k+1) z^{k(k+1)}`. -/
noncomputable def derivTerm (z : ℝ) (k : ℕ) : ℝ := ((k * (k + 1) : ℕ) : ℝ) * term z k

/-- The full series `P(z) = ∑_{k ≥ 0} (-1)^k (2k+1) z^{k(k+1)}`, which equals
`∏_{m ≥ 1} (1 - z^{2m})^3` for `|z| < 1` by Jacobi's identity (not needed here). -/
noncomputable def jacobiCubeSeries (z : ℝ) : ℝ := ∑' k : ℕ, (-1 : ℝ) ^ k * term z k

/-- The termwise derivative of `P`: `P'(z) = ∑_{k ≥ 0} (-1)^k (2k+1) k(k+1) z^{k(k+1)-1}`. -/
noncomputable def jacobiCubeSeriesDeriv (z : ℝ) : ℝ :=
  ∑' k : ℕ, (-1 : ℝ) ^ k * ((2 * k + 1) * (((k * (k + 1) : ℕ) : ℝ) * z ^ (k * (k + 1) - 1)))

lemma eval_jacobiCubePartialSum (n : ℕ) (z : ℝ) :
    (jacobiCubePartialSum n).eval z = ∑ k ∈ range (n + 1), (-1 : ℝ) ^ k * term z k := by
  simp [jacobiCubePartialSum, eval_finsetSum, term, mul_assoc]

lemma eval_derivative_jacobiCubePartialSum (n : ℕ) (z : ℝ) :
    (derivative (jacobiCubePartialSum n)).eval z = ∑ k ∈ range (n + 1),
      (-1 : ℝ) ^ k * ((2 * k + 1) * (((k * (k + 1) : ℕ) : ℝ) * z ^ (k * (k + 1) - 1))) := by
  simp only [jacobiCubePartialSum, derivative_sum, derivative_C_mul_X_pow, eval_finsetSum,
    eval_mul, eval_C, eval_pow, eval_X]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  ring

/-- `z · z^{m-1} = z^m` whenever the coefficient `m` in front does not vanish. -/
lemma natCast_mul_mul_pow_sub_one (m : ℕ) (z : ℝ) :
    z * ((m : ℝ) * z ^ (m - 1)) = (m : ℝ) * z ^ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [← Nat.sub_add_cancel hm, pow_succ]
    simp only [Nat.add_sub_cancel]
    ring

lemma mul_jacobiCubeSeriesDeriv_term (z : ℝ) (k : ℕ) :
    z * ((-1 : ℝ) ^ k * ((2 * k + 1) * (((k * (k + 1) : ℕ) : ℝ) * z ^ (k * (k + 1) - 1)))) =
      (-1 : ℝ) ^ k * derivTerm z k := by
  have := natCast_mul_mul_pow_sub_one (k * (k + 1)) z
  calc z * ((-1 : ℝ) ^ k * ((2 * k + 1) * (((k * (k + 1) : ℕ) : ℝ) * z ^ (k * (k + 1) - 1))))
      = (-1 : ℝ) ^ k * (2 * k + 1) *
          (z * (((k * (k + 1) : ℕ) : ℝ) * z ^ (k * (k + 1) - 1))) := by ring
    _ = (-1 : ℝ) ^ k * (2 * k + 1) * (((k * (k + 1) : ℕ) : ℝ) * z ^ (k * (k + 1))) := by rw [this]
    _ = (-1 : ℝ) ^ k * derivTerm z k := by simp only [derivTerm, term]; ring

lemma mul_eval_derivative_jacobiCubePartialSum (n : ℕ) (z : ℝ) :
    z * (derivative (jacobiCubePartialSum n)).eval z =
      ∑ k ∈ range (n + 1), (-1 : ℝ) ^ k * derivTerm z k := by
  rw [eval_derivative_jacobiCubePartialSum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => mul_jacobiCubeSeriesDeriv_term z k

lemma term_pos {z : ℝ} (hz : 0 < z) (k : ℕ) : 0 < term z k := by
  unfold term; positivity

lemma term_nonneg {z : ℝ} (hz : 0 ≤ z) (k : ℕ) : 0 ≤ term z k := by
  unfold term; positivity

lemma derivTerm_nonneg {z : ℝ} (hz : 0 ≤ z) (k : ℕ) : 0 ≤ derivTerm z k := by
  unfold derivTerm; have := term_nonneg hz k; positivity

lemma derivTerm_succ_pos {z : ℝ} (hz : 0 < z) (k : ℕ) : 0 < derivTerm z (k + 1) := by
  unfold derivTerm; have := term_pos hz (k + 1); positivity

@[simp] lemma derivTerm_zero (z : ℝ) : derivTerm z 0 = 0 := by simp [derivTerm]

@[simp] lemma term_zero (z : ℝ) : term z 0 = 1 := by simp [term]

lemma term_one (z : ℝ) : term z 1 = 3 * z ^ 2 := by norm_num [term]

lemma derivTerm_one (z : ℝ) : derivTerm z 1 = 6 * z ^ 2 := by norm_num [derivTerm, term]; ring

/-- For `0 ≤ z < 1` the terms `c_k(z)` are dominated by `6 k^3 z^k`, which is summable. -/
lemma derivTerm_le {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (k : ℕ) :
    derivTerm z k ≤ 6 * ((k : ℝ) ^ 3 * z ^ k) := by
  unfold derivTerm term
  have hpow : z ^ (k * (k + 1)) ≤ z ^ k :=
    pow_le_pow_of_le_one hz0 hz1 (Nat.le_mul_of_pos_right k (Nat.succ_pos k))
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  push_cast
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · simp
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hzk : 0 ≤ z ^ k := pow_nonneg hz0 k
  have h1 : (k : ℝ) ≤ k ^ 2 := by nlinarith
  have h2 : (k : ℝ) ^ 2 ≤ k ^ 3 := by nlinarith [sq_nonneg (k : ℝ)]
  have hcoef : (k : ℝ) * (k + 1) * (2 * k + 1) ≤ 6 * k ^ 3 := by nlinarith
  calc (k : ℝ) * (k + 1) * ((2 * k + 1) * z ^ (k * (k + 1)))
      = (k * (k + 1) * (2 * k + 1)) * z ^ (k * (k + 1)) := by ring
    _ ≤ (6 * k ^ 3) * z ^ k := by
        apply mul_le_mul hcoef hpow (pow_nonneg hz0 _) (by positivity)
    _ = 6 * ((k : ℝ) ^ 3 * z ^ k) := by ring

lemma summable_derivTerm {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) : Summable (derivTerm z) := by
  have hs : Summable fun k : ℕ => (k : ℝ) ^ 3 * z ^ k :=
    summable_pow_mul_geometric_of_norm_lt_one 3 (by rwa [Real.norm_of_nonneg hz0])
  exact Summable.of_nonneg_of_le (derivTerm_nonneg hz0) (derivTerm_le hz0 hz1.le)
    (hs.mul_left 6)

lemma summable_term {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) : Summable (term z) := by
  have hn : ‖z‖ < 1 := by rwa [Real.norm_of_nonneg hz0]
  have hs : Summable fun k : ℕ => 2 * ((k : ℝ) ^ 1 * z ^ k) + z ^ k :=
    ((summable_pow_mul_geometric_of_norm_lt_one 1 hn).mul_left 2).add
      (summable_geometric_of_lt_one hz0 hz1)
  refine Summable.of_nonneg_of_le (term_nonneg hz0) (fun k => ?_) hs
  have hpow : z ^ (k * (k + 1)) ≤ z ^ k :=
    pow_le_pow_of_le_one hz0 hz1.le (Nat.le_mul_of_pos_right k (Nat.succ_pos k))
  unfold term
  have : (0 : ℝ) ≤ 2 * k + 1 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hpow this]

lemma summable_alternating {f : ℕ → ℝ} (hf : Summable f) (hf0 : ∀ k, 0 ≤ f k) :
    Summable fun k => (-1 : ℝ) ^ k * f k := by
  refine Summable.of_norm ?_
  refine hf.congr fun k => ?_
  simp [abs_of_nonneg (hf0 k)]

end TruthMines.JacobiCubePartialSums
