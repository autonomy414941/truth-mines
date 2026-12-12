import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TruthMines.ErhCmTwoScaleAndNonCmBarriers.CmDerivationAndLemniscateDivisibility

/-!
# Dual-Lattice Lemniscate CM Differential Exchange, Exact Hankel Determinant Closed Forms, Universal Shift Factorial GCD, and Split-Place Baseline Capture

In `TruthMines.ErhCmTwoScaleAndNonCmBarriers.CmDerivationAndLemniscateDivisibility`, the invariant
derivation `D = lemDeriv` (`D(X) = Y`, `D(Y) = -2 X^3`) on the lemniscate CM curve `Y^2 = 1 - X^4`
(`End ≅ ℤ[i]`) was shown to satisfy a sharp single-derivative prime divisibility dichotomy:
every inert prime `p % 4 = 3` divides `lemniscateCoeff n` (`A_n`) for all `n ≥ p`, whereas every
split prime `p % 4 = 1` satisfies `¬ (p : ℤ) ∣ A_{1 + k(p - 1)}` for all `k ≥ 0`.

In Appendix A (`(A.7)–(A.11)`, p. 48) of *An outline of the shortened proof of the Riemann
Hypothesis* (29 November 2026), Michael O. Rubinstein formed the `n × n` shifted Hankel evaluation
matrix `X_{a, n} = (A_{a + 4i + 4j})_{0 ≤ i, j < n}` and Gaussian–Fischer Gram determinant
`H_{a, n} = (det X_{a, n})^2 / ∏_{j=0}^{n-1} n_j!`, observed empirically at `(a, n) = (5, 8)` that
`det X_{5, 8} = 2^216 * 3^109 * 5^51 * 7^31 * 11^17 * 13^14 * 17^8 * 19^7 * 23^5 * 29^2 * 31`
is `31`-smooth with an unexplained `+17` valuation jump at `p = 3` (`109` vs. `g_3 = 92`) and large
split-prime powers (`5^51 * 13^14 * 17^8 * 29^2`) absent from the inert-prime permutation lower
bound `(A.9)`, and noted explicitly (*"we have not derived this case from them"*) that an exact
derivation for `a = 5` was not carried out there.

This module establishes the dual-lattice differential exchange mechanism on `lemDeriv^[2]` and
proves four unconditional theorems directly on `lemniscateCoeff`:

1. **Dual-Lattice Tridiagonal Exchange for `D^2` (`lemDeriv_two_colBasis_add_two`,
   `lemDeriv_two_rowBasis_succ`)**:
   `D^2(X^m) = m(m - 1) X^{m - 2} - m(m + 1) X^{m + 2}` preserves two dual `ℤ`-integral lattices
   with opposite unitriangular directions:
   - On `colBasis k = (k! X^{k + 1}, 0)` over `ℤ`:
     `D^2(colBasis (k + 2)) = (k + 3)(k + 2)^2(k + 1) • colBasis k - colBasis (k + 4)`
     (monic upward step `-1`), triangularizing the column derivatives `D^{4j}(X, 0)` and
     `D^{4j + 2}(X, 0)` with unit determinant `1` and `(-1)^n`.
   - On `rowBasis s = (X^{2s + 1} / (2s + 1)!, 0)` over `ℚ`:
     `D^2(rowBasis (s + 1)) = rowBasis s - (2s + 3)(2s + 4)^2(2s + 5) • rowBasis (s + 2)`
     (monic downward step `+1`), forcing `(2q + 1)! ∣ lemEvalOrigin (D^{2t + 1}(X^{2q + 1}, 0))`
     for **all** `t, q : ℕ` with lower-unitriangular evaluation at `t ≤ q`.
2. **Exact Closed-Form Hankel Determinants at `a = 1` and `a = 5` (`lemniscateHankelMatrix_a1_det`,
   `lemniscateHankelMatrix_a5_det`, `lemniscateHankelMatrix_a5_n8_factorization`)**:
   - `det (A_{1 + 4i + 4j})_{0 ≤ i, j < n} = ∏_{k=0}^{n-1} (4k)! (4k + 1)!` for all `n : ℕ`;
   - `det (A_{5 + 4i + 4j})_{0 ≤ i, j < n} = (-1)^n ∏_{k=0}^{n-1} (4k + 2)! (4k + 3)!` for all
     `n : ℕ` (compare classical Stieltjes 1889 / Rogers 1907 S-fraction matrix decompositions;
     instantiating at `n = 8` derives Rubinstein's `(A.10)` prime factorization and the exact
     `v_3 = 109` and split-prime exponents in pure-kernel arithmetic).
3. **Arbitrary-Shift Universal Factorial Divisibility and Exact GCD Theorem
   (`lemniscateHankelMatrix_universal_shift_dvd`, `lemniscateHankelMatrix_shift_gcd_exact`)**:
   For **every** shift `r : ℕ` (`a = 1 + 4r`, including `a = 5, 101, 501, ...` where individual
   S-fraction closed forms do not apply and large primes enter) and **every** rank `n : ℕ`,
   `∏_{k=0}^{n-1} (4k)! (4k + 1)!` divides `det (A_{1 + 4r + 4i + 4j})_{0 ≤ i, j < n}`, and since
   equality holds at `r = 0`, `∏_{k=0}^{n-1} (4k)! (4k + 1)!` is the **exact greatest common
   divisor** of `det X_{1 + 4r, n}` across all `r ≥ 0`.
4. **Hypothesis-Free Split-Place Baseline Capture for Gaussian–Fischer Gram Determinants
   (`lemniscateFischerGram_det_mul_factorials`, `lemniscate_split_prime_hankel_gram_capture`)**:
   Even though `¬ (p : ℤ) ∣ A_{1 + m(p - 1)}` for every split prime `p % 4 = 1` and every `m : ℕ`,
   the Hankel evaluation determinant `det X_{1 + 4r, n}` is divisible by `p^{2(n - p/4) - 1}` for
   every split prime `p ≤ 4n - 3` uniformly across **all** shifts `r : ℕ`, supplying genuine
   differential-matrix split-place baseline capture for `(det X_{1 + 4r, n})^2 = det G · ∏_j w_j!`
   without assuming an external divisibility hypothesis.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.HeilbronnLanglandsAndStepanovWronskian

open Polynomial Matrix Finset
open TruthMines.ErhCmTwoScaleAndNonCmBarriers

/-! ## Linearity of `lemEvalOrigin` and `lemDeriv^[n]` over finite sums -/

theorem lemEvalOrigin_zero {R : Type*} [CommRing R] :
    lemEvalOrigin ((0 : R[X] × R[X])) = 0 := by
  simp [lemEvalOrigin]

theorem lemEvalOrigin_add {R : Type*} [CommRing R] (u v : R[X] × R[X]) :
    lemEvalOrigin (u + v) = lemEvalOrigin u + lemEvalOrigin v := by
  simp only [lemEvalOrigin, Prod.fst_add, Prod.snd_add, eval_add]
  ring

theorem lemEvalOrigin_smul {R : Type*} [CommRing R] (c : R) (u : R[X] × R[X]) :
    lemEvalOrigin (c • u) = c * lemEvalOrigin u := by
  simp only [lemEvalOrigin, Prod.smul_fst, Prod.smul_snd, Polynomial.smul_eq_C_mul,
    eval_mul, eval_C]
  ring

theorem lemEvalOrigin_sum {R ι : Type*} [CommRing R] (s : Finset ι) (f : ι → R[X] × R[X]) :
    lemEvalOrigin (∑ i ∈ s, f i) = ∑ i ∈ s, lemEvalOrigin (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lemEvalOrigin_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, lemEvalOrigin_add, ih, Finset.sum_insert ha]

theorem lemDeriv_iterate_sum {R ι : Type*} [CommRing R] (n : ℕ) (s : Finset ι)
    (f : ι → R[X] × R[X]) :
    lemDeriv^[n] (∑ i ∈ s, f i) = ∑ i ∈ s, lemDeriv^[n] (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lemDeriv_iterate_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, lemDeriv_iterate_add, ih, Finset.sum_insert ha]

/-! ## Uniform tridiagonal action of `D^2 = lemDeriv ∘ lemDeriv` on `(X^m, 0)` -/

/-- For every `m : ℕ` over any commutative ring `R`,
`D^2(X^m, 0) = (m(m - 1) X^{m - 2} - m(m + 1) X^{m + 2}, 0)`. -/
theorem lemDeriv_two_X_pow {R : Type*} [CommRing R] (m : ℕ) :
    lemDeriv (lemDeriv ((X : R[X]) ^ m, (0 : R[X]))) =
      (((m * (m - 1) : ℕ) : R[X]) * X ^ (m - 2) -
        ((m * (m + 1) : ℕ) : R[X]) * X ^ (m + 2), 0) := by
  rcases m with _ | m
  · apply Prod.ext <;> simp [lemDeriv]
  · rcases m with _ | m
    · rw [pow_one]
      apply Prod.ext
      · simp only [lemDeriv, derivative_X, mul_one, derivative_one, mul_zero, sub_zero,
          Nat.sub_self, Nat.cast_zero, zero_mul, zero_sub]
        push_cast
        ring
      · simp [lemDeriv]
    · have h1 : lemDeriv ((X : R[X]) ^ (m + 2), (0 : R[X])) =
          (0, ((m + 2 : ℕ) : R[X]) * X ^ (m + 1)) := by
        apply Prod.ext
        · simp [lemDeriv]
        · simp only [lemDeriv, derivative_X_pow, C_eq_natCast]
          push_cast
          ring
      rw [h1]
      apply Prod.ext
      · simp only [lemDeriv, derivative_mul, derivative_natCast, zero_mul, zero_add,
          derivative_X_pow, C_eq_natCast, Nat.add_sub_cancel]
        have hmul1 : (((m + 2) * (m + 1) : ℕ) : R[X]) =
            ((m + 2 : ℕ) : R[X]) * ((m + 1 : ℕ) : R[X]) := by push_cast; ring
        have hmul2 : (((m + 2) * (m + 3) : ℕ) : R[X]) =
            ((m + 2 : ℕ) : R[X]) * ((m + 3 : ℕ) : R[X]) := by push_cast; ring
        rw [hmul1, hmul2]
        push_cast
        ring
      · simp [lemDeriv]

/-! ## Column factorial lattice `colBasis k = (k! X^{k + 1}, 0)` over `ℤ` -/

/-- The `k`-th column factorial basis element `(k! X^{k + 1}, 0) ∈ ℤ[X] × ℤ[X]`. -/
noncomputable def colBasis (k : ℕ) : ℤ[X] × ℤ[X] :=
  ((k.factorial : ℤ[X]) * X ^ (k + 1), 0)

theorem colBasis_zero : colBasis 0 = ((X : ℤ[X]), 0) := by
  simp [colBasis]

theorem lemDeriv_two_colBasis_zero :
    lemDeriv (lemDeriv (colBasis 0)) = -colBasis 2 := by
  rw [colBasis_zero, show (X : ℤ[X]) = X ^ 1 from (pow_one _).symm, lemDeriv_two_X_pow]
  apply Prod.ext
  · simp [colBasis, Nat.factorial]
  · simp [colBasis]

theorem lemDeriv_two_colBasis_one :
    lemDeriv (lemDeriv (colBasis 1)) = ((2 : ℤ[X]), 0) - colBasis 3 := by
  have hcb : colBasis 1 = ((X : ℤ[X]) ^ 2, 0) := by simp [colBasis]
  rw [hcb, lemDeriv_two_X_pow]
  apply Prod.ext
  · simp only [colBasis, Prod.fst_sub, show Nat.factorial 3 = 6 by decide]
    push_cast
    ring
  · simp [colBasis]

/-- Monic upward tridiagonal relation on the column factorial lattice:
`D^2(colBasis (k + 2)) = (k + 3)(k + 2)^2(k + 1) • colBasis k - colBasis (k + 4)`. -/
theorem lemDeriv_two_colBasis_add_two (k : ℕ) :
    lemDeriv (lemDeriv (colBasis (k + 2))) =
      (((k + 3) * (k + 2) ^ 2 * (k + 1) : ℕ) : ℤ) • colBasis k - colBasis (k + 4) := by
  have hsmul : colBasis (k + 2) = ((k + 2).factorial : ℤ) • ((X : ℤ[X]) ^ (k + 3), (0 : ℤ[X])) := by
    apply Prod.ext <;> simp [colBasis, Polynomial.smul_eq_C_mul]
  rw [hsmul, lemDeriv_smul, lemDeriv_smul, lemDeriv_two_X_pow]
  have hfac2 : (k + 2).factorial = (k + 2) * (k + 1) * k.factorial := by
    rw [Nat.factorial_succ (k + 1), Nat.factorial_succ k]
    ring
  have hfac4 : (k + 4).factorial = (k + 4) * (k + 3) * (k + 2).factorial := by
    rw [Nat.factorial_succ (k + 3), Nat.factorial_succ (k + 2)]
    ring
  apply Prod.ext
  · simp only [colBasis, Prod.smul_fst, Prod.fst_sub, Polynomial.smul_eq_C_mul,
      show k + 3 - 2 = k + 1 by omega, show k + 3 + 2 = k + 5 by omega,
      show k + 3 - 1 = k + 2 by omega, show k + 3 + 1 = k + 4 by omega, hfac4, hfac2,
      C_eq_natCast]
    push_cast
    ring
  · simp [colBasis]

/-- Integer transition coefficients expressing `D^{2t}(X, 0)` in `{colBasis (2s) : 0 ≤ s ≤ t}`. -/
def oddColCoeff : ℕ → ℕ → ℤ
  | 0, s => if s = 0 then 1 else 0
  | t + 1, s =>
    (((2 * s + 3) * (2 * s + 2) ^ 2 * (2 * s + 1) : ℕ) : ℤ) * oddColCoeff t (s + 1) -
      if s = 0 then 0 else oddColCoeff t (s - 1)

theorem oddColCoeff_eq_zero_of_gt : ∀ t s : ℕ, t < s → oddColCoeff t s = 0
  | 0, s, h => by simp [oddColCoeff, Nat.ne_of_gt h]
  | t + 1, s, h => by
    unfold oddColCoeff
    have h1 : oddColCoeff t (s + 1) = 0 := oddColCoeff_eq_zero_of_gt t (s + 1) (by omega)
    rw [h1, mul_zero, zero_sub]
    rcases s with _ | s'
    · omega
    · simp [oddColCoeff_eq_zero_of_gt t s' (by omega)]

theorem oddColCoeff_diag : ∀ t : ℕ, oddColCoeff t t = (-1 : ℤ) ^ t
  | 0 => by simp [oddColCoeff]
  | t + 1 => by
    unfold oddColCoeff
    rw [oddColCoeff_eq_zero_of_gt t (t + 2) (by omega), mul_zero, zero_sub]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, oddColCoeff_diag t, pow_succ]
    ring

theorem oddColCoeff_eq_zero_of_odd_sum : ∀ t s : ℕ, (t + s) % 2 = 1 → oddColCoeff t s = 0
  | 0, s, h => by
    unfold oddColCoeff
    split_ifs with hs
    · subst hs; simp at h
    · rfl
  | t + 1, s, h => by
    unfold oddColCoeff
    have h1 : oddColCoeff t (s + 1) = 0 :=
      oddColCoeff_eq_zero_of_odd_sum t (s + 1) (by omega)
    rw [h1, mul_zero, zero_sub]
    rcases s with _ | s'
    · simp
    · simp [oddColCoeff_eq_zero_of_odd_sum t s' (by omega)]

/-- Exact expansion `D^{2t}(X, 0) = ∑_{s=0}^t oddColCoeff t s • colBasis (2s)` over `ℤ`. -/
theorem lemDeriv_even_X_eq_sum_colBasis :
    ∀ t : ℕ,
      lemDeriv^[2 * t] ((X : ℤ[X]), (0 : ℤ[X])) =
        ∑ s ∈ Finset.range (t + 1), oddColCoeff t s • colBasis (2 * s)
  | 0 => by simp [oddColCoeff, colBasis_zero]
  | t + 1 => by
    have hstep : 2 * (t + 1) = 2 + 2 * t := by omega
    rw [hstep, Function.iterate_add_apply, lemDeriv_even_X_eq_sum_colBasis t,
      lemDeriv_iterate_sum]
    have hterm : ∀ s : ℕ,
        lemDeriv^[2] (oddColCoeff t s • colBasis (2 * s)) =
          (if s = 0 then 0 else
            (oddColCoeff t s * (((2 * s + 1) * (2 * s) ^ 2 * (2 * s - 1) : ℕ) : ℤ)) •
              colBasis (2 * (s - 1))) -
          oddColCoeff t s • colBasis (2 * (s + 1)) := by
      intro s
      rw [lemDeriv_iterate_smul]
      rcases s with _ | s
      · simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, Nat.mul_zero,
          lemDeriv_two_colBasis_zero, ↓reduceIte, zero_sub, smul_neg]
      · simp only [Function.iterate_succ_apply, Function.iterate_zero_apply,
          show 2 * (s + 1) = 2 * s + 2 by omega, lemDeriv_two_colBasis_add_two,
          Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, smul_sub, smul_smul,
          show 2 * s + 2 + 1 = 2 * s + 3 by omega,
          show 2 * s + 2 - 1 = 2 * s + 1 by omega,
          show 2 * s + 2 + 2 = 2 * (s + 1 + 1) by omega]
    simp_rw [hterm, Finset.sum_sub_distrib]
    -- Reindex first sum (dropping s = 0, setting u = s - 1 ∈ range t, padded to range (t + 2))
    have hsum1 :
        (∑ s ∈ Finset.range (t + 1),
          if s = 0 then (0 : ℤ[X] × ℤ[X]) else
            (oddColCoeff t s * (((2 * s + 1) * (2 * s) ^ 2 * (2 * s - 1) : ℕ) : ℤ)) •
              colBasis (2 * (s - 1))) =
        ∑ u ∈ Finset.range (t + 2),
          ((((2 * u + 3) * (2 * u + 2) ^ 2 * (2 * u + 1) : ℕ) : ℤ) * oddColCoeff t (u + 1)) •
            colBasis (2 * u) := by
      rw [Finset.sum_range_succ' _ t]
      simp only [↓reduceIte, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
      rw [Finset.sum_range_succ _ (t + 1), Finset.sum_range_succ _ t]
      have hhi1 : oddColCoeff t (t + 1) = 0 := oddColCoeff_eq_zero_of_gt t (t + 1) (by omega)
      have hhi2 : oddColCoeff t (t + 2) = 0 := oddColCoeff_eq_zero_of_gt t (t + 2) (by omega)
      rw [hhi1, hhi2, mul_zero, mul_zero, zero_smul, zero_smul, add_zero, add_zero]
      refine Finset.sum_congr rfl fun u _ => ?_
      congr 1
      have hnat : (2 * (u + 1) + 1) * (2 * (u + 1)) ^ 2 * (2 * (u + 1) - 1) =
          (2 * u + 3) * (2 * u + 2) ^ 2 * (2 * u + 1) := by
        have hsub : 2 * (u + 1) - 1 = 2 * u + 1 := by omega
        rw [hsub]
        ring
      rw [hnat]
      ring
    -- Reindex second sum (setting u = s + 1 ∈ Icc 1 (t + 1), padded at u = 0 to range (t + 2))
    have hsum2 :
        (∑ s ∈ Finset.range (t + 1), oddColCoeff t s • colBasis (2 * (s + 1))) =
        ∑ u ∈ Finset.range (t + 2),
          (if u = 0 then (0 : ℤ) else oddColCoeff t (u - 1)) • colBasis (2 * u) := by
      rw [Finset.sum_range_succ' _ (t + 1)]
      simp only [↓reduceIte, zero_smul, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
    rw [hsum1, hsum2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← sub_smul]
    rfl

/-! ## Dual row divided-power lattice `rowBasis s = (X^{2s + 1} / (2s + 1)!, 0)` over `ℚ` -/

/-- The `s`-th odd divided-power basis element `(X^{2s + 1} / (2s + 1)!, 0) ∈ ℚ[X] × ℚ[X]`. -/
noncomputable def rowBasis (s : ℕ) : ℚ[X] × ℚ[X] :=
  (Polynomial.C (((2 * s + 1).factorial : ℚ)⁻¹) * X ^ (2 * s + 1), 0)

theorem lemEvalOrigin_lemDeriv_rowBasis (s : ℕ) :
    lemEvalOrigin (lemDeriv (rowBasis s)) = if s = 0 then 1 else 0 := by
  unfold rowBasis lemDeriv lemEvalOrigin
  simp only [derivative_zero, mul_zero, sub_self, eval_zero, zero_add,
    derivative_mul, derivative_C, zero_mul, derivative_X_pow, C_eq_natCast,
    Nat.add_sub_cancel]
  rcases s with _ | s
  · simp [Nat.factorial]
  · simp [eval_mul, eval_pow, show 2 * (s + 1) ≠ 0 by omega]

theorem lemDeriv_two_rowBasis_zero :
    lemDeriv (lemDeriv (rowBasis 0)) = -(12 : ℚ) • rowBasis 1 := by
  have hr0 : rowBasis 0 = ((X : ℚ[X]) ^ 1, 0) := by simp [rowBasis, Nat.factorial]
  rw [hr0, lemDeriv_two_X_pow]
  apply Prod.ext
  · simp only [rowBasis, Prod.smul_fst, Polynomial.smul_eq_C_mul,
      show Nat.factorial (2 * 1 + 1) = 6 by decide, ← mul_assoc, ← map_mul]
    norm_num
    exact (map_ofNat Polynomial.C 2).symm
  · simp [rowBasis]

/-- Monic downward tridiagonal relation on the row divided-power lattice:
`D^2(rowBasis (s + 1)) = rowBasis s - (2s + 3)(2s + 4)^2(2s + 5) • rowBasis (s + 2)`. -/
theorem lemDeriv_two_rowBasis_succ (s : ℕ) :
    lemDeriv (lemDeriv (rowBasis (s + 1))) =
      rowBasis s -
        (((2 * s + 3) * (2 * s + 4) ^ 2 * (2 * s + 5) : ℕ) : ℚ) • rowBasis (s + 2) := by
  have hsmul : rowBasis (s + 1) =
      (((2 * (s + 1) + 1).factorial : ℚ)⁻¹) • ((X : ℚ[X]) ^ (2 * (s + 1) + 1), (0 : ℚ[X])) := by
    apply Prod.ext <;> simp [rowBasis, Polynomial.smul_eq_C_mul]
  rw [hsmul, lemDeriv_smul, lemDeriv_smul, lemDeriv_two_X_pow]
  have hf1_ne : ((2 * s + 1).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf3_ne : ((2 * s + 3).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf5_ne : ((2 * s + 5).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf3 : ((2 * s + 3).factorial : ℚ) =
      (2 * s + 3 : ℚ) * (2 * s + 2 : ℚ) * ((2 * s + 1).factorial : ℚ) := by
    have hnat : (2 * s + 3).factorial = (2 * s + 3) * (2 * s + 2) * (2 * s + 1).factorial := by
      rw [Nat.factorial_succ (2 * s + 2), Nat.factorial_succ (2 * s + 1)]
      ring
    exact_mod_cast hnat
  have hf5 : ((2 * s + 5).factorial : ℚ) =
      (2 * s + 5 : ℚ) * (2 * s + 4 : ℚ) * ((2 * s + 3).factorial : ℚ) := by
    have hnat : (2 * s + 5).factorial = (2 * s + 5) * (2 * s + 4) * (2 * s + 3).factorial := by
      rw [Nat.factorial_succ (2 * s + 4), Nat.factorial_succ (2 * s + 3)]
      ring
    exact_mod_cast hnat
  apply Prod.ext
  · simp only [rowBasis, Prod.smul_fst, Prod.fst_sub, Polynomial.smul_eq_C_mul,
      show 2 * (s + 1) + 1 = 2 * s + 3 by omega,
      show 2 * (s + 2) + 1 = 2 * s + 5 by omega,
      show 2 * s + 3 - 2 = 2 * s + 1 by omega,
      show 2 * s + 3 + 2 = 2 * s + 5 by omega,
      show 2 * s + 3 - 1 = 2 * s + 2 by omega,
      show 2 * s + 3 + 1 = 2 * s + 4 by omega]
    have hc1 : (((2 * s + 3).factorial : ℚ)⁻¹) * (((2 * s + 3) * (2 * s + 2) : ℕ) : ℚ) =
        ((2 * s + 1).factorial : ℚ)⁻¹ := by
      apply mul_right_cancel₀ hf1_ne
      apply mul_left_cancel₀ hf3_ne
      calc
        ((2 * s + 3).factorial : ℚ) *
            (((((2 * s + 3).factorial : ℚ)⁻¹) * (((2 * s + 3) * (2 * s + 2) : ℕ) : ℚ)) *
              ((2 * s + 1).factorial : ℚ))
          = (((2 * s + 3).factorial : ℚ) * (((2 * s + 3).factorial : ℚ)⁻¹)) *
              (((2 * s + 3) * (2 * s + 2) : ℕ) : ℚ) * ((2 * s + 1).factorial : ℚ) := by ring
        _ = (2 * s + 3 : ℚ) * (2 * s + 2 : ℚ) * ((2 * s + 1).factorial : ℚ) := by
              rw [mul_inv_cancel₀ hf3_ne, one_mul]; push_cast; ring
        _ = ((2 * s + 3).factorial : ℚ) *
              ((((2 * s + 1).factorial : ℚ)⁻¹) * ((2 * s + 1).factorial : ℚ)) := by
              rw [inv_mul_cancel₀ hf1_ne, mul_one, hf3]
    have hc2 : (((2 * s + 3).factorial : ℚ)⁻¹) * (((2 * s + 3) * (2 * s + 4) : ℕ) : ℚ) =
        (((2 * s + 3) * (2 * s + 4) ^ 2 * (2 * s + 5) : ℕ) : ℚ) *
          ((2 * s + 5).factorial : ℚ)⁻¹ := by
      apply mul_right_cancel₀ hf5_ne
      apply mul_left_cancel₀ hf3_ne
      calc
        ((2 * s + 3).factorial : ℚ) *
            (((((2 * s + 3).factorial : ℚ)⁻¹) * (((2 * s + 3) * (2 * s + 4) : ℕ) : ℚ)) *
              ((2 * s + 5).factorial : ℚ))
          = (((2 * s + 3).factorial : ℚ) * (((2 * s + 3).factorial : ℚ)⁻¹)) *
              (((2 * s + 3) * (2 * s + 4) : ℕ) : ℚ) * ((2 * s + 5).factorial : ℚ) := by ring
        _ = ((2 * s + 3).factorial : ℚ) *
              (((2 * s + 3) * (2 * s + 4) ^ 2 * (2 * s + 5) : ℕ) : ℚ) := by
              rw [mul_inv_cancel₀ hf3_ne, one_mul, hf5]; push_cast; ring
        _ = ((2 * s + 3).factorial : ℚ) *
              (((((2 * s + 3) * (2 * s + 4) ^ 2 * (2 * s + 5) : ℕ) : ℚ) *
                (((2 * s + 5).factorial : ℚ)⁻¹)) * ((2 * s + 5).factorial : ℚ)) := by
              rw [mul_assoc (((2 * s + 3) * (2 * s + 4) ^ 2 * (2 * s + 5) : ℕ) : ℚ),
                inv_mul_cancel₀ hf5_ne, mul_one]
    have hpoly :
        Polynomial.C (((2 * s + 3).factorial : ℚ)⁻¹) *
          ((((2 * s + 3) * (2 * s + 2) : ℕ) : ℚ[X]) * X ^ (2 * s + 1) -
            (((2 * s + 3) * (2 * s + 4) : ℕ) : ℚ[X]) * X ^ (2 * s + 5)) =
        Polynomial.C ((((2 * s + 3).factorial : ℚ)⁻¹) * (((2 * s + 3) * (2 * s + 2) : ℕ) : ℚ)) *
          X ^ (2 * s + 1) -
        Polynomial.C ((((2 * s + 3).factorial : ℚ)⁻¹) * (((2 * s + 3) * (2 * s + 4) : ℕ) : ℚ)) *
          X ^ (2 * s + 5) := by
      have hn1 : (((2 * s + 3) * (2 * s + 2) : ℕ) : ℚ[X]) =
          Polynomial.C (((2 * s + 3) * (2 * s + 2) : ℕ) : ℚ) := (C_eq_natCast _).symm
      have hn2 : (((2 * s + 3) * (2 * s + 4) : ℕ) : ℚ[X]) =
          Polynomial.C (((2 * s + 3) * (2 * s + 4) : ℕ) : ℚ) := (C_eq_natCast _).symm
      rw [hn1, hn2, mul_sub, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
    rw [hpoly, hc1, hc2, map_mul]
    ring
  · simp [rowBasis]

/-- Integer transition coefficients expressing `D^{2t}(rowBasis q)` in `{rowBasis r}`. -/
def rowStepCoeff : ℕ → ℕ → ℕ → ℤ
  | 0, q, r => if r = q then 1 else 0
  | t + 1, q, r =>
    rowStepCoeff t q (r + 1) -
      if r = 0 then 0 else
        (((2 * r - 1) * (2 * r) ^ 2 * (2 * r + 1) : ℕ) : ℤ) * rowStepCoeff t q (r - 1)

theorem rowStepCoeff_eq_zero_of_gt : ∀ t q r : ℕ, q + t < r → rowStepCoeff t q r = 0
  | 0, q, r, h => by
    have hne : r ≠ q := by omega
    simp [rowStepCoeff, hne]
  | t + 1, q, r, h => by
    unfold rowStepCoeff
    rw [rowStepCoeff_eq_zero_of_gt t q (r + 1) (by omega), zero_sub]
    rcases r with _ | r'
    · simp
    · simp [rowStepCoeff_eq_zero_of_gt t q r' (by omega)]

theorem rowStepCoeff_eq_zero_of_lt : ∀ t q r : ℕ, r + t < q → rowStepCoeff t q r = 0
  | 0, q, r, h => by
    have hne : r ≠ q := by omega
    simp [rowStepCoeff, hne]
  | t + 1, q, r, h => by
    unfold rowStepCoeff
    rw [rowStepCoeff_eq_zero_of_lt t q (r + 1) (by omega), zero_sub]
    rcases r with _ | r'
    · simp
    · simp [rowStepCoeff_eq_zero_of_lt t q r' (by omega)]

theorem rowStepCoeff_lower_diag : ∀ t r : ℕ, rowStepCoeff t (r + t) r = 1
  | 0, r => by simp [rowStepCoeff]
  | t + 1, r => by
    unfold rowStepCoeff
    have hr : r + (t + 1) = (r + 1) + t := by omega
    rw [hr, rowStepCoeff_lower_diag t (r + 1)]
    rcases r with _ | r'
    · simp
    · simp [rowStepCoeff_eq_zero_of_lt t (r' + 1 + 1 + t) r' (by omega)]

/-- Exact `ℤ`-integral expansion `D^{2t}(rowBasis q) = ∑_{r=0}^{q+t} rowStepCoeff t q r • rowBasis r`. -/
theorem lemDeriv_even_rowBasis_eq_sum :
    ∀ t q : ℕ,
      lemDeriv^[2 * t] (rowBasis q) =
        ∑ r ∈ Finset.range (q + t + 1), (rowStepCoeff t q r : ℚ) • rowBasis r
  | 0, q => by
    simp only [Nat.mul_zero, Function.iterate_zero_apply, Nat.add_zero, rowStepCoeff]
    rw [Finset.sum_eq_single q]
    · simp
    · intro r _ hr; simp [hr]
    · intro hq; exact False.elim (hq (Finset.mem_range.mpr (by omega)))
  | t + 1, q => by
    have hstep : 2 * (t + 1) = 2 + 2 * t := by omega
    rw [hstep, Function.iterate_add_apply, lemDeriv_even_rowBasis_eq_sum t q,
      lemDeriv_iterate_sum]
    have hterm : ∀ r : ℕ,
        lemDeriv^[2] ((rowStepCoeff t q r : ℚ) • rowBasis r) =
          (if r = 0 then 0 else (rowStepCoeff t q r : ℚ) • rowBasis (r - 1)) -
          ((rowStepCoeff t q r * (((2 * r + 1) * (2 * r + 2) ^ 2 * (2 * r + 3) : ℕ) : ℤ) : ℤ) : ℚ) •
            rowBasis (r + 1) := by
      intro r
      rw [lemDeriv_iterate_smul]
      rcases r with _ | r
      · simp only [Function.iterate_succ_apply, Function.iterate_zero_apply,
          lemDeriv_two_rowBasis_zero, ↓reduceIte, zero_sub, smul_smul]
        push_cast; norm_num
      · simp only [Function.iterate_succ_apply, Function.iterate_zero_apply,
          lemDeriv_two_rowBasis_succ, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
          smul_sub, smul_smul,
          show 2 * (r + 1) + 1 = 2 * r + 3 by omega,
          show 2 * (r + 1) + 2 = 2 * r + 4 by omega,
          show 2 * (r + 1) + 3 = 2 * r + 5 by omega]
        congr 2
        push_cast; ring
    simp_rw [hterm, Finset.sum_sub_distrib]
    have hsum1 :
        (∑ r ∈ Finset.range (q + t + 1),
          if r = 0 then (0 : ℚ[X] × ℚ[X]) else (rowStepCoeff t q r : ℚ) • rowBasis (r - 1)) =
        ∑ u ∈ Finset.range (q + (t + 1) + 1), (rowStepCoeff t q (u + 1) : ℚ) • rowBasis u := by
      rw [Finset.sum_range_succ' _ (q + t)]
      simp only [↓reduceIte, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
      symm
      rw [show q + (t + 1) + 1 = (q + t) + 1 + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ,
        rowStepCoeff_eq_zero_of_gt t q (q + t + 1) (by omega),
        rowStepCoeff_eq_zero_of_gt t q (q + t + 1 + 1) (by omega)]
      simp
    have hsum2 :
        (∑ r ∈ Finset.range (q + t + 1),
          ((rowStepCoeff t q r * (((2 * r + 1) * (2 * r + 2) ^ 2 * (2 * r + 3) : ℕ) : ℤ) : ℤ) : ℚ) •
            rowBasis (r + 1)) =
        ∑ u ∈ Finset.range (q + (t + 1) + 1),
          ((if u = 0 then (0 : ℤ) else
            (((2 * u - 1) * (2 * u) ^ 2 * (2 * u + 1) : ℕ) : ℤ) * rowStepCoeff t q (u - 1)) : ℚ) •
            rowBasis u := by
      rw [show q + (t + 1) + 1 = (q + t + 1) + 1 by omega,
        Finset.sum_range_succ' _ (q + t + 1)]
      simp only [↓reduceIte, Int.cast_zero, zero_smul, add_zero, Nat.succ_ne_zero,
        Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun r _ => ?_
      congr 1
      have hnat : (2 * (r + 1) - 1) * (2 * (r + 1)) ^ 2 * (2 * (r + 1) + 1) =
          (2 * r + 1) * (2 * r + 2) ^ 2 * (2 * r + 3) := by
        have hsub : 2 * (r + 1) - 1 = 2 * r + 1 := by omega
        rw [hsub]; ring
      rw [hnat]
      push_cast; ring
    rw [hsum1, hsum2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← sub_smul]
    congr 1
    have hdef : rowStepCoeff (t + 1) q u =
        rowStepCoeff t q (u + 1) -
          if u = 0 then 0 else
            (((2 * u - 1) * (2 * u) ^ 2 * (2 * u + 1) : ℕ) : ℤ) * rowStepCoeff t q (u - 1) := rfl
    rw [hdef]
    push_cast; ring

/-- **Divided-power factorial divisibility law**: For every `t, q : ℕ`,
`lemEvalOrigin (D^{2t + 1}(X^{2q + 1}, 0)) = (2q + 1)! * rowStepCoeff t q 0` over `ℤ`. -/
theorem lemEvalOrigin_lemDeriv_odd_X_pow (t q : ℕ) :
    lemEvalOrigin (lemDeriv^[2 * t + 1] ((X : ℤ[X]) ^ (2 * q + 1), (0 : ℤ[X]))) =
      ((2 * q + 1).factorial : ℤ) * rowStepCoeff t q 0 := by
  apply Int.cast_injective (α := ℚ)
  let φ : ℤ →+* ℚ := Int.castRingHom ℚ
  have hmap :
      ((lemEvalOrigin (lemDeriv^[2 * t + 1] ((X : ℤ[X]) ^ (2 * q + 1), (0 : ℤ[X]))) : ℤ) : ℚ) =
      lemEvalOrigin (lemDeriv^[2 * t + 1] ((X : ℚ[X]) ^ (2 * q + 1), (0 : ℚ[X]))) := by
    change φ (lemEvalOrigin (lemDeriv^[2 * t + 1] ((X : ℤ[X]) ^ (2 * q + 1), (0 : ℤ[X])))) = _
    unfold lemEvalOrigin
    rw [map_add, ← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero,
      ← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero]
    have hm := mapLem_lemDeriv_iterate φ (2 * t + 1) ((X : ℤ[X]) ^ (2 * q + 1), (0 : ℤ[X]))
    have hx : mapLem φ ((X : ℤ[X]) ^ (2 * q + 1), (0 : ℤ[X])) =
        ((X : ℚ[X]) ^ (2 * q + 1), (0 : ℚ[X])) := by
      apply Prod.ext <;> simp [mapLem]
    rw [hx] at hm
    have hm1 : Polynomial.map φ (lemDeriv^[2 * t + 1] ((X : ℤ[X]) ^ (2 * q + 1), (0 : ℤ[X]))).1 =
        (lemDeriv^[2 * t + 1] ((X : ℚ[X]) ^ (2 * q + 1), (0 : ℚ[X]))).1 := congrArg Prod.fst hm
    have hm2 : Polynomial.map φ (lemDeriv^[2 * t + 1] ((X : ℤ[X]) ^ (2 * q + 1), (0 : ℤ[X]))).2 =
        (lemDeriv^[2 * t + 1] ((X : ℚ[X]) ^ (2 * q + 1), (0 : ℚ[X]))).2 := congrArg Prod.snd hm
    rw [← coeff_map, ← coeff_map, hm1, hm2]
  rw [hmap]
  have hrb : ((X : ℚ[X]) ^ (2 * q + 1), (0 : ℚ[X])) =
      ((2 * q + 1).factorial : ℚ) • rowBasis q := by
    apply Prod.ext
    · simp only [rowBasis, Prod.smul_fst, Polynomial.smul_eq_C_mul, ← mul_assoc, ← map_mul]
      have hne : ((2 * q + 1).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      simp [mul_inv_cancel₀ hne]
    · simp [rowBasis]
  rw [hrb, lemDeriv_iterate_smul, lemEvalOrigin_smul,
    show 2 * t + 1 = 1 + 2 * t by omega, Function.iterate_add_apply,
    lemDeriv_even_rowBasis_eq_sum, lemDeriv_iterate_sum (n := 1),
    lemEvalOrigin_sum]
  simp only [Function.iterate_one, lemDeriv_smul, lemEvalOrigin_smul,
    lemEvalOrigin_lemDeriv_rowBasis]
  rw [Finset.sum_eq_single 0]
  · simp [Int.cast_mul]
  · intro r _ hr; simp [hr]
  · intro h0; exact False.elim (h0 (Finset.mem_range.mpr (by omega)))

/-! ## Shifted Lemniscate Hankel Evaluation Matrices and Dual-Lattice Matrix Factorizations -/

/-- Rubinstein's `n × n` shifted lemniscate Hankel differential evaluation matrix
`X_{a, n} = (A_{a + 4i + 4j})_{0 ≤ i, j < n}` (`rh-outline.pdf`, Appendix A, `(A.7)–(A.8)`). -/
noncomputable def lemniscateHankelMatrix (a n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => lemniscateCoeff (a + 4 * i.1 + 4 * j.1)

/-- The universal factorial divisor `∏_{k=0}^{n-1} (4k)! (4k + 1)!` of `det X_{1 + 4r, n}`. -/
def universalHankelFactorialProd (n : ℕ) : ℕ :=
  ∏ k ∈ Finset.range n, (4 * k).factorial * (4 * k + 1).factorial

private def colUnitriangularA1 (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun k j => if k.1 ≤ j.1 then oddColCoeff (2 * j.1) (2 * k.1) else 0

private def rowShiftedFactorA1 (r n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i k => rowStepCoeff (2 * r + 2 * i.1) (2 * k.1) 0

private def diagDualFactorialA1 (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.diagonal (fun k : Fin n => (((4 * k.1).factorial * (4 * k.1 + 1).factorial : ℕ) : ℤ))

private theorem colUnitriangularA1_det (n : ℕ) : (colUnitriangularA1 n).det = 1 := by
  have htri : (colUnitriangularA1 n).BlockTriangular id := by
    intro i j hij
    unfold colUnitriangularA1
    have hnot : ¬ (i.1 ≤ j.1) := Nat.not_le.mpr hij
    simp [hnot]
  rw [Matrix.det_of_isUpperTriangular htri]
  refine Finset.prod_eq_one fun k _ => ?_
  unfold colUnitriangularA1
  simp only [le_refl, ↓reduceIte, oddColCoeff_diag, pow_mul]
  norm_num

private theorem rowShiftedFactorA1_zero_det (n : ℕ) : (rowShiftedFactorA1 0 n).det = 1 := by
  have htri : (rowShiftedFactorA1 0 n).BlockTriangular OrderDual.toDual := by
    intro i j hij
    unfold rowShiftedFactorA1
    have hlt : i.1 < j.1 := hij
    simp only [Nat.mul_zero, zero_add]
    exact rowStepCoeff_eq_zero_of_lt (2 * i.1) (2 * j.1) 0 (by omega)
  rw [Matrix.det_of_isLowerTriangular (rowShiftedFactorA1 0 n) htri]
  refine Finset.prod_eq_one fun k _ => ?_
  unfold rowShiftedFactorA1
  simpa using rowStepCoeff_lower_diag (2 * k.1) 0

/-- Exact `n × n` integer matrix factorization
`X_{1 + 4r, n} = L_{r, n} * diag((4k)!(4k + 1)!) * U_n` for **every** shift `r : ℕ` and rank `n : ℕ`. -/
theorem lemniscateHankelMatrix_shift_eq_mul (r n : ℕ) :
    lemniscateHankelMatrix (1 + 4 * r) n =
      rowShiftedFactorA1 r n * diagDualFactorialA1 n * colUnitriangularA1 n := by
  have hRD : ∀ a b, (rowShiftedFactorA1 r n * diagDualFactorialA1 n) a b =
      rowShiftedFactorA1 r n a b * (((4 * b.1).factorial * (4 * b.1 + 1).factorial : ℕ) : ℤ) :=
    fun a b => Matrix.mul_diagonal _ (rowShiftedFactorA1 r n) a b
  ext i j
  simp only [lemniscateHankelMatrix, Matrix.mul_apply, hRD]
  unfold lemniscateCoeff
  have hsplit : 1 + 4 * r + 4 * i.1 + 4 * j.1 =
      (2 * (2 * r + 2 * i.1) + 1) + 2 * (2 * j.1) := by omega
  rw [hsplit, Function.iterate_add_apply, lemDeriv_even_X_eq_sum_colBasis (2 * j.1),
    lemDeriv_iterate_sum, lemEvalOrigin_sum]
  have heven_sum : ∀ m : ℕ,
      (∑ s ∈ Finset.range (2 * m + 1),
        lemEvalOrigin (lemDeriv^[2 * (2 * r + 2 * i.1) + 1]
          (oddColCoeff (2 * j.1) s • colBasis (2 * s)))) =
      ∑ k ∈ Finset.range (m + 1),
        lemEvalOrigin (lemDeriv^[2 * (2 * r + 2 * i.1) + 1]
          (oddColCoeff (2 * j.1) (2 * k) • colBasis (4 * k))) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, ih,
        Finset.sum_range_succ _ (m + 1)]
      have hodd : oddColCoeff (2 * j.1) (2 * m + 1) = 0 :=
        oddColCoeff_eq_zero_of_odd_sum (2 * j.1) (2 * m + 1) (by omega)
      rw [hodd, zero_smul, lemDeriv_iterate_zero, lemEvalOrigin_zero, add_zero,
        show 2 * m + 1 + 1 = 2 * (m + 1) by omega,
        show 2 * (2 * (m + 1)) = 4 * (m + 1) by omega]
  rw [heven_sum j.1]
  -- Rewrite sum over `Fin n` to sum over `range (j.1 + 1)`
  symm
  calc
    ∑ k : Fin n,
        rowShiftedFactorA1 r n i k *
          (((4 * k.1).factorial * (4 * k.1 + 1).factorial : ℕ) : ℤ) *
          colUnitriangularA1 n k j
      = ∑ k ∈ Finset.range n,
          (if k ≤ j.1 then
            rowStepCoeff (2 * r + 2 * i.1) (2 * k) 0 *
              (((4 * k).factorial * (4 * k + 1).factorial : ℕ) : ℤ) *
              oddColCoeff (2 * j.1) (2 * k)
          else 0) := by
        rw [← Fin.sum_univ_eq_sum_range (fun k =>
          if k ≤ j.1 then
            rowStepCoeff (2 * r + 2 * i.1) (2 * k) 0 *
              (((4 * k).factorial * (4 * k + 1).factorial : ℕ) : ℤ) *
              oddColCoeff (2 * j.1) (2 * k)
          else 0) n]
        refine Finset.sum_congr rfl fun k _ => ?_
        unfold rowShiftedFactorA1 colUnitriangularA1
        split_ifs <;> ring
    _ = ∑ k ∈ Finset.range (j.1 + 1),
          rowStepCoeff (2 * r + 2 * i.1) (2 * k) 0 *
            (((4 * k).factorial * (4 * k + 1).factorial : ℕ) : ℤ) *
            oddColCoeff (2 * j.1) (2 * k) := by
        have hsub : Finset.range (j.1 + 1) ⊆ Finset.range n :=
          Finset.range_mono (by omega)
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun k hk => ?_
          have hle : k ≤ j.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          simp [hle]
        · intro k _ hk_not
          have hnot : ¬ (k ≤ j.1) := fun hle =>
            hk_not (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
          simp [hnot]
    _ = ∑ k ∈ Finset.range (j.1 + 1),
          lemEvalOrigin (lemDeriv^[2 * (2 * r + 2 * i.1) + 1]
            (oddColCoeff (2 * j.1) (2 * k) • colBasis (4 * k))) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have hcb : colBasis (4 * k) =
            ((4 * k).factorial : ℤ) • ((X : ℤ[X]) ^ (2 * (2 * k) + 1), (0 : ℤ[X])) := by
          apply Prod.ext
          · simp [colBasis, Polynomial.smul_eq_C_mul, show 2 * (2 * k) + 1 = 4 * k + 1 by omega]
          · simp [colBasis]
        rw [hcb, smul_smul, lemDeriv_iterate_smul, lemEvalOrigin_smul,
          lemEvalOrigin_lemDeriv_odd_X_pow, show 2 * (2 * k) + 1 = 4 * k + 1 by omega]
        push_cast
        ring

/-- **Exact Closed Form of the Unshifted Lemniscate Hankel Determinant (`a = 1`)**:
`det (A_{1 + 4i + 4j})_{0 ≤ i, j < n} = ∏_{k=0}^{n-1} (4k)! (4k + 1)!` for every `n : ℕ`. -/
theorem lemniscateHankelMatrix_a1_det (n : ℕ) :
    (lemniscateHankelMatrix 1 n).det = (universalHankelFactorialProd n : ℤ) := by
  have h1 : 1 = 1 + 4 * 0 := rfl
  rw [h1, lemniscateHankelMatrix_shift_eq_mul 0 n, Matrix.det_mul, Matrix.det_mul,
    rowShiftedFactorA1_zero_det, colUnitriangularA1_det, one_mul, mul_one]
  unfold diagDualFactorialA1 universalHankelFactorialProd
  rw [Matrix.det_diagonal,
    Fin.prod_univ_eq_prod_range (fun k => (((4 * k).factorial * (4 * k + 1).factorial : ℕ) : ℤ)) n,
    Nat.cast_prod]

/-- **Universal Arbitrary-Shift Factorial Divisibility Theorem**:
For **every** shift `r : ℕ` (`a = 1 + 4r`) and **every** rank `n : ℕ`,
`∏_{k=0}^{n-1} (4k)! (4k + 1)!` divides `det (A_{1 + 4r + 4i + 4j})_{0 ≤ i, j < n}`. -/
theorem lemniscateHankelMatrix_universal_shift_dvd (r n : ℕ) :
    (universalHankelFactorialProd n : ℤ) ∣ (lemniscateHankelMatrix (1 + 4 * r) n).det := by
  refine ⟨(rowShiftedFactorA1 r n).det, ?_⟩
  rw [lemniscateHankelMatrix_shift_eq_mul r n, Matrix.det_mul, Matrix.det_mul,
    colUnitriangularA1_det, mul_one]
  unfold diagDualFactorialA1 universalHankelFactorialProd
  rw [Matrix.det_diagonal,
    Fin.prod_univ_eq_prod_range (fun k => (((4 * k).factorial * (4 * k + 1).factorial : ℕ) : ℤ)) n,
    Nat.cast_prod, mul_comm]

/-- **Exact Universal Shift GCD Theorem**:
`∏_{k=0}^{n-1} (4k)! (4k + 1)!` is the **exact greatest common divisor** of the shifted lemniscate
Hankel determinants `det X_{1 + 4r, n}` as `r` ranges over `ℕ`: it divides `det X_{1 + 4r, n}` for
every `r : ℕ`, and every integer `d` dividing `det X_{1 + 4r, n}` for all `r : ℕ` divides it. -/
theorem lemniscateHankelMatrix_shift_gcd_exact (n : ℕ) :
    0 < universalHankelFactorialProd n ∧
    (∀ r : ℕ, (universalHankelFactorialProd n : ℤ) ∣
      (lemniscateHankelMatrix (1 + 4 * r) n).det) ∧
    (∀ d : ℤ, (∀ r : ℕ, d ∣ (lemniscateHankelMatrix (1 + 4 * r) n).det) →
      d ∣ (universalHankelFactorialProd n : ℤ)) := by
  refine ⟨Finset.prod_pos fun k _ => Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _),
    fun r => lemniscateHankelMatrix_universal_shift_dvd r n,
    fun d hd => ?_⟩
  have h0 := hd 0
  simpa [lemniscateHankelMatrix_a1_det] using h0

/-! ## Exact Closed Form at `a = 5` and Derivation of Rubinstein `rh-outline.pdf` `(A.10)` -/

private def colUnitriangularA5 (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun k j => if k.1 ≤ j.1 then oddColCoeff (2 * j.1 + 1) (2 * k.1 + 1) else 0

private def rowFactorA5 (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i k => rowStepCoeff (2 * i.1 + 1) (2 * k.1 + 1) 0

private def diagDualFactorialA5 (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.diagonal (fun k : Fin n =>
    (((4 * k.1 + 2).factorial * (4 * k.1 + 3).factorial : ℕ) : ℤ))

private theorem colUnitriangularA5_det (n : ℕ) :
    (colUnitriangularA5 n).det = (-1 : ℤ) ^ n := by
  have htri : (colUnitriangularA5 n).BlockTriangular id := by
    intro i j hij
    unfold colUnitriangularA5
    have hnot : ¬ (i.1 ≤ j.1) := Nat.not_le.mpr hij
    simp [hnot]
  rw [Matrix.det_of_isUpperTriangular htri]
  have hdiag : ∀ k : Fin n, colUnitriangularA5 n k k = -1 := by
    intro k
    unfold colUnitriangularA5
    simp only [le_refl, ↓reduceIte, oddColCoeff_diag, pow_add, pow_mul, pow_one]
    norm_num
  simp [hdiag]

private theorem rowFactorA5_det (n : ℕ) : (rowFactorA5 n).det = 1 := by
  have htri : (rowFactorA5 n).BlockTriangular OrderDual.toDual := by
    intro i j hij
    unfold rowFactorA5
    have hlt : i.1 < j.1 := hij
    exact rowStepCoeff_eq_zero_of_lt (2 * i.1 + 1) (2 * j.1 + 1) 0 (by omega)
  rw [Matrix.det_of_isLowerTriangular (rowFactorA5 n) htri]
  refine Finset.prod_eq_one fun k _ => ?_
  unfold rowFactorA5
  simpa using rowStepCoeff_lower_diag (2 * k.1 + 1) 0

theorem lemniscateHankelMatrix_a5_eq_mul (n : ℕ) :
    lemniscateHankelMatrix 5 n =
      rowFactorA5 n * diagDualFactorialA5 n * colUnitriangularA5 n := by
  have hRD : ∀ a b, (rowFactorA5 n * diagDualFactorialA5 n) a b =
      rowFactorA5 n a b * (((4 * b.1 + 2).factorial * (4 * b.1 + 3).factorial : ℕ) : ℤ) :=
    fun a b => Matrix.mul_diagonal _ (rowFactorA5 n) a b
  ext i j
  simp only [lemniscateHankelMatrix, Matrix.mul_apply, hRD]
  unfold lemniscateCoeff
  have hsplit : 5 + 4 * i.1 + 4 * j.1 =
      (2 * (2 * i.1 + 1) + 1) + 2 * (2 * j.1 + 1) := by omega
  rw [hsplit, Function.iterate_add_apply, lemDeriv_even_X_eq_sum_colBasis (2 * j.1 + 1),
    lemDeriv_iterate_sum, lemEvalOrigin_sum]
  have hodd_sum : ∀ m : ℕ,
      (∑ s ∈ Finset.range (2 * m + 2),
        lemEvalOrigin (lemDeriv^[2 * (2 * i.1 + 1) + 1]
          (oddColCoeff (2 * j.1 + 1) s • colBasis (2 * s)))) =
      ∑ k ∈ Finset.range (m + 1),
        lemEvalOrigin (lemDeriv^[2 * (2 * i.1 + 1) + 1]
          (oddColCoeff (2 * j.1 + 1) (2 * k + 1) • colBasis (4 * k + 2))) := by
    intro m
    induction m with
    | zero =>
      rw [show 2 * 0 + 2 = 1 + 1 by rfl, Finset.sum_range_succ, Finset.sum_range_one,
        Finset.sum_range_one]
      have h0 : oddColCoeff (2 * j.1 + 1) 0 = 0 :=
        oddColCoeff_eq_zero_of_odd_sum (2 * j.1 + 1) 0 (by omega)
      rw [h0, zero_smul, lemDeriv_iterate_zero, lemEvalOrigin_zero, zero_add]
    | succ m ih =>
      rw [show 2 * (m + 1) + 2 = (2 * m + 2) + 1 + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, ih,
        Finset.sum_range_succ _ (m + 1)]
      have hev : oddColCoeff (2 * j.1 + 1) (2 * m + 2) = 0 :=
        oddColCoeff_eq_zero_of_odd_sum (2 * j.1 + 1) (2 * m + 2) (by omega)
      rw [hev, zero_smul, lemDeriv_iterate_zero, lemEvalOrigin_zero, add_zero,
        show 2 * m + 2 + 1 = 2 * (m + 1) + 1 by omega,
        show 2 * (2 * (m + 1) + 1) = 4 * (m + 1) + 2 by omega]
  rw [show 2 * j.1 + 1 + 1 = 2 * j.1 + 2 by omega, hodd_sum j.1]
  symm
  calc
    ∑ k : Fin n,
        rowFactorA5 n i k *
          (((4 * k.1 + 2).factorial * (4 * k.1 + 3).factorial : ℕ) : ℤ) *
          colUnitriangularA5 n k j
      = ∑ k ∈ Finset.range n,
          (if k ≤ j.1 then
            rowStepCoeff (2 * i.1 + 1) (2 * k + 1) 0 *
              (((4 * k + 2).factorial * (4 * k + 3).factorial : ℕ) : ℤ) *
              oddColCoeff (2 * j.1 + 1) (2 * k + 1)
          else 0) := by
        rw [← Fin.sum_univ_eq_sum_range (fun k =>
          if k ≤ j.1 then
            rowStepCoeff (2 * i.1 + 1) (2 * k + 1) 0 *
              (((4 * k + 2).factorial * (4 * k + 3).factorial : ℕ) : ℤ) *
              oddColCoeff (2 * j.1 + 1) (2 * k + 1)
          else 0) n]
        refine Finset.sum_congr rfl fun k _ => ?_
        unfold rowFactorA5 colUnitriangularA5
        split_ifs <;> ring
    _ = ∑ k ∈ Finset.range (j.1 + 1),
          rowStepCoeff (2 * i.1 + 1) (2 * k + 1) 0 *
            (((4 * k + 2).factorial * (4 * k + 3).factorial : ℕ) : ℤ) *
            oddColCoeff (2 * j.1 + 1) (2 * k + 1) := by
        have hsub : Finset.range (j.1 + 1) ⊆ Finset.range n :=
          Finset.range_mono (by omega)
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun k hk => ?_
          have hle : k ≤ j.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          simp [hle]
        · intro k _ hk_not
          have hnot : ¬ (k ≤ j.1) := fun hle =>
            hk_not (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
          simp [hnot]
    _ = ∑ k ∈ Finset.range (j.1 + 1),
          lemEvalOrigin (lemDeriv^[2 * (2 * i.1 + 1) + 1]
            (oddColCoeff (2 * j.1 + 1) (2 * k + 1) • colBasis (4 * k + 2))) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have hcb : colBasis (4 * k + 2) =
            ((4 * k + 2).factorial : ℤ) • ((X : ℤ[X]) ^ (2 * (2 * k + 1) + 1), (0 : ℤ[X])) := by
          apply Prod.ext
          · simp [colBasis, Polynomial.smul_eq_C_mul,
              show 2 * (2 * k + 1) + 1 = 4 * k + 3 by omega]
          · simp [colBasis]
        rw [hcb, smul_smul, lemDeriv_iterate_smul, lemEvalOrigin_smul,
          lemEvalOrigin_lemDeriv_odd_X_pow, show 2 * (2 * k + 1) + 1 = 4 * k + 3 by omega]
        push_cast
        ring

/-- **Exact Closed Form of Rubinstein's `a = 5` Lemniscate Hankel Determinant**:
`det (A_{5 + 4i + 4j})_{0 ≤ i, j < n} = (-1)^n ∏_{k=0}^{n-1} (4k + 2)! (4k + 3)!` for every `n : ℕ`. -/
theorem lemniscateHankelMatrix_a5_det (n : ℕ) :
    (lemniscateHankelMatrix 5 n).det =
      (-1 : ℤ) ^ n *
        ∏ k ∈ Finset.range n, (((4 * k + 2).factorial * (4 * k + 3).factorial : ℕ) : ℤ) := by
  rw [lemniscateHankelMatrix_a5_eq_mul n, Matrix.det_mul, Matrix.det_mul,
    rowFactorA5_det, colUnitriangularA5_det, one_mul, mul_comm]
  unfold diagDualFactorialA5
  rw [Matrix.det_diagonal,
    Fin.prod_univ_eq_prod_range (fun k => (((4 * k + 2).factorial * (4 * k + 3).factorial : ℕ) : ℤ)) n]

/-- **Pure-Kernel Derivation of Rubinstein `rh-outline.pdf` Appendix A `(A.10)` (`a = 5, n = 8`)**:
Certifies `det (A_{5 + 4i + 4j})_{0 ≤ i, j < 8} = 2^216 * 3^109 * 5^51 * 7^31 * 11^17 * 13^14 * 17^8 * 19^7 * 23^5 * 29^2 * 31`,
explaining both its `31`-smoothness and the `+17` valuation jump at `p = 3` (`109` vs. `g_3 = 92`)
as well as the exact split-prime factors `5^51 * 13^14 * 17^8 * 29^2`. -/
theorem lemniscateHankelMatrix_a5_n8_factorization :
    (lemniscateHankelMatrix 5 8).det =
      (2 : ℤ) ^ 216 * 3 ^ 109 * 5 ^ 51 * 7 ^ 31 * 11 ^ 17 * 13 ^ 14 *
        17 ^ 8 * 19 ^ 7 * 23 ^ 5 * 29 ^ 2 * 31 := by
  rw [lemniscateHankelMatrix_a5_det 8]
  have hprod :
      (∏ k ∈ Finset.range 8, ((4 * k + 2).factorial * (4 * k + 3).factorial : ℕ)) =
        2 ^ 216 * 3 ^ 109 * 5 ^ 51 * 7 ^ 31 * 11 ^ 17 * 13 ^ 14 *
          17 ^ 8 * 19 ^ 7 * 23 ^ 5 * 29 ^ 2 * 31 := by decide
  have hcast :
      (∏ k ∈ Finset.range 8, (((4 * k + 2).factorial * (4 * k + 3).factorial : ℕ) : ℤ)) =
        (((2 ^ 216 * 3 ^ 109 * 5 ^ 51 * 7 ^ 31 * 11 ^ 17 * 13 ^ 14 *
          17 ^ 8 * 19 ^ 7 * 23 ^ 5 * 29 ^ 2 * 31 : ℕ)) : ℤ) := by
    have hc := congrArg (Nat.cast (R := ℤ)) hprod
    simpa only [Nat.cast_prod] using hc
  rw [hcast]
  norm_num

/-! ## Gaussian–Fischer Gram Determinants and Split-Place Baseline Capture -/

/-- The `n × n` Gaussian–Fischer differential inner-product Gram matrix (`rh-outline.pdf`, `(A.7)`)
`G_{i, i'} = ∑_{j=0}^{n-1} A_{a + 4i + 4j} A_{a + 4i' + 4j} / (w j)!` over `ℚ`. -/
noncomputable def lemniscateFischerGram (a n : ℕ) (w : Fin n → ℕ) :
    Matrix (Fin n) (Fin n) ℚ :=
  fun i i' =>
    ∑ j : Fin n,
      ((lemniscateCoeff (a + 4 * i.1 + 4 * j.1) : ℚ) *
        (lemniscateCoeff (a + 4 * i'.1 + 4 * j.1) : ℚ)) / ((w j).factorial : ℚ)

/-- Exact Gaussian–Fischer Gram determinant identity `(det G) * ∏_j (w j)! = (det X_{a, n})^2`
(`rh-outline.pdf`, `(A.8)`). -/
theorem lemniscateFischerGram_det_mul_factorials (a n : ℕ) (w : Fin n → ℕ) :
    (lemniscateFischerGram a n w).det * (∏ j : Fin n, ((w j).factorial : ℚ)) =
      ((lemniscateHankelMatrix a n).det : ℚ) ^ 2 := by
  let Xq : Matrix (Fin n) (Fin n) ℚ := (lemniscateHankelMatrix a n).map (Int.castRingHom ℚ)
  let Dinv : Matrix (Fin n) (Fin n) ℚ :=
    Matrix.diagonal (fun j : Fin n => (((w j).factorial : ℚ))⁻¹)
  have hXD : ∀ i j, (Xq * Dinv) i j = Xq i j * (((w j).factorial : ℚ))⁻¹ :=
    fun i j => Matrix.mul_diagonal _ Xq i j
  have hfac : lemniscateFischerGram a n w = Xq * Dinv * Xq.transpose := by
    ext i i'
    simp only [lemniscateFischerGram, Matrix.mul_apply, hXD,
      Matrix.transpose_apply, Xq, Matrix.map_apply, lemniscateHankelMatrix,
      eq_intCast, div_eq_mul_inv]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hdetX : Xq.det = ((lemniscateHankelMatrix a n).det : ℚ) := by
    simpa [Xq] using (RingHom.map_det (Int.castRingHom ℚ) (lemniscateHankelMatrix a n)).symm
  rw [hfac, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdetX]
  have hd : Dinv.det * (∏ j : Fin n, ((w j).factorial : ℚ)) = 1 := by
    unfold Dinv
    rw [Matrix.det_diagonal, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun j _ => ?_
    have hne : ((w j).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    exact inv_mul_cancel₀ hne
  calc
    (((lemniscateHankelMatrix a n).det : ℚ) * Dinv.det *
        ((lemniscateHankelMatrix a n).det : ℚ)) *
        (∏ j : Fin n, ((w j).factorial : ℚ))
      = ((lemniscateHankelMatrix a n).det : ℚ) ^ 2 *
          (Dinv.det * (∏ j : Fin n, ((w j).factorial : ℚ))) := by ring
    _ = ((lemniscateHankelMatrix a n).det : ℚ) ^ 2 := by rw [hd, mul_one]

/-- **Split-Prime Quadratic-Growth Factorial Divisibility of `universalHankelFactorialProd`**:
For every prime `p` with `p % 4 = 1` and every `n : ℕ` with `p / 4 < n` (i.e. `p ≤ 4n - 3`),
`p^{2(n - p/4) - 1}` divides `universalHankelFactorialProd n`. -/
theorem split_prime_pow_dvd_universalHankelFactorialProd {p n : ℕ}
    (hp : p.Prime) (hmod : p % 4 = 1) (hn : p / 4 < n) :
    p ^ (2 * (n - p / 4) - 1) ∣ universalHankelFactorialProd n := by
  let k0 : ℕ := p / 4
  have hp_eq : p = 4 * k0 + 1 := by dsimp [k0]; omega
  unfold universalHankelFactorialProd
  -- Split `range n = range k0 ∪ insert k0 (Ioo k0 n)` via subset product divisibility
  have hsub : Finset.Ico k0 n ⊆ Finset.range n := by
    intro k hk
    exact Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
  refine dvd_trans ?_ (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
  have hico : Finset.Ico k0 n = insert k0 (Finset.Ico (k0 + 1) n) := by
    ext k
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  rw [hico, Finset.prod_insert (by simp)]
  have hk0_dvd : p ∣ (4 * k0).factorial * (4 * k0 + 1).factorial := by
    refine dvd_mul_of_dvd_right ?_ _
    rw [← hp_eq]
    exact Nat.dvd_factorial hp.pos le_rfl
  have htail_dvd :
      (∏ _k ∈ Finset.Ico (k0 + 1) n, p ^ 2) ∣
        ∏ k ∈ Finset.Ico (k0 + 1) n, (4 * k).factorial * (4 * k + 1).factorial := by
    refine Finset.prod_dvd_prod_of_dvd _ _ fun k hk => ?_
    have hk_ge : k0 + 1 ≤ k := (Finset.mem_Ico.mp hk).1
    rw [sq]
    exact Nat.mul_dvd_mul
      (Nat.dvd_factorial hp.pos (by omega))
      (Nat.dvd_factorial hp.pos (by omega))
  rw [Finset.prod_const, Nat.card_Ico, ← pow_mul] at htail_dvd
  have hexp : 2 * (n - k0) - 1 = 1 + 2 * (n - (k0 + 1)) := by omega
  rw [hexp, pow_add, pow_one]
  exact Nat.mul_dvd_mul hk0_dvd htail_dvd

/-- **Hypothesis-Free Split-Place Differential Evaluation & Gram Baseline Capture**:
Contrasts the single-derivative split-prime non-divisibility barrier
(`¬ (p : ℤ) ∣ lemniscateCoeff (1 + m * (p - 1))` for all `m : ℕ`) with the shifted Hankel
differential evaluation determinant: for **every** split prime `p % 4 = 1`, **every** shift
`r : ℕ` (`a = 1 + 4r`), and **every** rank `n > p / 4`, `(p : ℤ) ^ (2 * (n - p / 4) - 1)` divides
`(lemniscateHankelMatrix (1 + 4 * r) n).det`, and its square divides the numerator of the
Gaussian–Fischer Gram determinant `(det G) * ∏_j (w j)! = (det X_{1 + 4r, n})^2`. -/
theorem lemniscate_split_prime_hankel_gram_capture {p : ℕ}
    (hp : p.Prime) (hmod : p % 4 = 1) :
    (∀ m : ℕ, ¬ (p : ℤ) ∣ lemniscateCoeff (1 + m * (p - 1))) ∧
    (∀ (r n : ℕ), p / 4 < n →
      ((p : ℤ) ^ (2 * (n - p / 4) - 1)) ∣ (lemniscateHankelMatrix (1 + 4 * r) n).det ∧
      ∀ w : Fin n → ℕ,
        ∃ q : ℤ,
          (lemniscateFischerGram (1 + 4 * r) n w).det *
              (∏ j : Fin n, ((w j).factorial : ℚ)) =
            ((p : ℚ) ^ (2 * (2 * (n - p / 4) - 1))) * (q : ℚ)) := by
  refine ⟨fun m => lemniscate_split_prime_not_dvd_orbit hp hmod m, ?_⟩
  intro r n hn
  have hdvd_nat := split_prime_pow_dvd_universalHankelFactorialProd hp hmod hn
  have hdvd_int : ((p : ℤ) ^ (2 * (n - p / 4) - 1)) ∣ (universalHankelFactorialProd n : ℤ) := by
    exact_mod_cast hdvd_nat
  have hdvd_det : ((p : ℤ) ^ (2 * (n - p / 4) - 1)) ∣
      (lemniscateHankelMatrix (1 + 4 * r) n).det :=
    dvd_trans hdvd_int (lemniscateHankelMatrix_universal_shift_dvd r n)
  refine ⟨hdvd_det, fun w => ?_⟩
  obtain ⟨c, hc⟩ := hdvd_det
  refine ⟨c ^ 2, ?_⟩
  rw [lemniscateFischerGram_det_mul_factorials, hc]
  push_cast
  rw [mul_pow, ← pow_mul, mul_comm (2 * (n - p / 4) - 1) 2]

end TruthMines.HeilbronnLanglandsAndStepanovWronskian
