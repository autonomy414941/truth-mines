# Brocard's Problem and Shifted Factorial-Power Diophantine Equations (1876 / 1913 / 1996 / 2006)

This package (`TruthMines.BrocardRamanujanFactorialSquares`) formalizes unconditional optimal-slope
linear cutoff bounds, full-factorial CRT ghost-root obstructions, Wilson–Euler moving-prime
exclusion laws, pure-kernel `n ≤ 1,000` verifications, odd-power `2`-adic cyclotomic concentration
laws, and square-shift cofactor/odd-core reductions for **Brocard's Problem / Ramanujan's
Factorial-Square Conjecture** (`n! + 1 = m^2`, Erdős Problem #398), **Dabrowski's Shifted
Factorial-Square Conjecture** (`n! + A = m^2`, 1996), and the **Luca–Berend–Harmse Shifted
Factorial-Power Finiteness Conjecture** (`n! + u^k = m^k`, Luca 2002; Berend–Harmse 2006; Erdős
Problem #399).

## Main Machine-Checked Results

1. **Unconditional Optimal-Slope Linear Cutoff `n < 2 A` for All Non-Square Dabrowski Shifts and
   Pure Square-Shift Equivalence (`DabrowskiNonSquareLinearBound.lean`,
   `OddPowerAndSquareShiftSlices.lean`, `Questions.lean`)**:
   * **Composite CRT Jacobi-reciprocity modulus
     (`exists_composite_jacobi_nonresidue_modulus_lt_two_mul`)**: exploits the fact that factorial
     divisibility `U ∣ n!` (`1 ≤ U ≤ n`) holds for **composite** moduli `U` as well as primes to
     bypass Dirichlet's theorem, Linnik's constant, and GRH completely (improving Dabrowski's 1996
     and Kihel–Luca's 2008 prime-nonresidue bound `n < p_{min}(A)`)—constructing for every odd
     squarefree `D ≥ 5` with `D % 4 = 1` and odd `s ≥ 1` an explicit odd modulus `1 ≤ U < 2 * s * D`
     coprime to `s * D` with `jacobiSym (D : ℤ) U = -1`.
   * **Universal linear cutoff & integer-slope optimality (`dabrowski_lt_two_mul_of_not_isSquare`,
     `dabrowski_linear_slope_two_optimal`)**: proves unconditionally that for **every** non-square
     `A : ℕ` (`¬ IsSquare A`), every solution `(n, m)` to `n! + A = m^2` satisfies `n < 2 * A`, and
     that integer slope `2` is best possible (`2! + 2 = 2^2` and `3! + 3 = 3^2` achieve `n = A`).
   * **Non-weakening reduction (`dabrowski_all_shifts_iff_square_shifts`)**: reduces Dabrowski's
     full conjecture (`∀ A ≥ 1`) equivalently to nonzero square shifts `A = u^2` (`u ≥ 1`).

2. **Full-Factorial CRT Ghost-Root Obstruction Against Divisor-Modular / Primorial Approaches
   (`GhostRootObstructionsAndWilsonSieve.lean`, `Questions.lean`)**:
   * **Companion `n! = m^2 + 1` resolution & coprime consecutive-factor split
     (`factorial_eq_sq_add_one_iff`, `brocard_iff_coprime_split_gap_one`,
     `prime_pow_unsplittable_of_brocard`)**: resolves `n! = m^2 + 1` completely for `n ≥ 1`
     (`(1, 0)` and `(2, 1)`) and establishes `4 Y (Y + 1) = n!` (`n ≥ 4`) with strict prime-power
     unsplittability.
   * **Full-factorial CRT ghost-root barrier (`exists_nontrivial_full_factorial_ghost_root`,
     `square_shift_local_solvable_all_moduli`)**: proves that for **every** `n ≥ 5`,
     `4 Y (Y + 1) ≡ 0 (mod n!)` admits a genuinely non-trivial ghost root `1 ≤ Y ≤ n! / 4 - 2`
     (`(2 Y + 1)^2 % n! = 1` with `3 ≤ 2 Y + 1 ≤ n! - 2`), ruling out purely divisor-modular or
     primorial-cycle (`p_n#`, cf. `arXiv:2606.23485v1`) elimination of any `n ≥ 5`, and proves
     simultaneous local solvability of `n! + u^2` modulo any finite list of moduli `L` once
     `n ≥ L.foldr max 0`.

3. **Wilson–Euler Moving-Prime Exclusion Law, Wilson-Prime Lock, and Pure-Kernel `n ≤ 1,000`
   Classification (`GhostRootObstructionsAndWilsonSieve.lean`, `Questions.lean`)**:
   * **Wilson-prime lock (`wilson_prime_lock_of_brocard`)**: `(n + 1).Prime ∧ n! + 1 = m^2 ⟹ (n + 1)^2 ∣ n! + 1`.
   * **Moving-prime Euler exclusion law (`not_factorial_add_eq_sq_of_shifted_prime_euler`)**:
     eliminates `(n, A)` in `O(k)` small modular operations modulo an odd prime `q = n + k` without
     evaluating `n!`.
   * **Pure-kernel `n ≤ 1,000` verification (`brocard_up_to_oneThousand_iff`,
     `brocard_all_iff_no_solution_gt_oneThousand`)**: proves
     `∀ n ≤ 1000, (∃ m, n! + 1 = m^2) ↔ n ∈ {4, 5, 7}` in pure Lean 4 kernel arithmetic (zero
     `native_decide`, bypassing direct evaluation of `2,568`-digit `1000!`), reducing
     `BrocardRamanujanConjecture` non-weakeningly to `n > 1,000`.

4. **Exact Legendre `2`-Adic Valuation, Odd-Power Cyclotomic `2`-Adic Concentration, and Dabrowski
   Square-Shift Cofactor & Odd-Core Slices (`OddPowerAndSquareShiftSlices.lean`, `Questions.lean`)**:
   * **Legendre binary-digit `2`-adic valuation (`two_pow_dvd_factorial_iff_le_sub_binaryDigitSum`)**:
     `2 ^ e ∣ n! ↔ e ≤ n - binaryDigitSum n`.
   * **Odd-power `2`-adic concentration & shift-free exponent ceilings
     (`odd_power_sub_two_adic_concentration_and_shift_free_bound`,
     `odd_power_add_two_adic_concentration_and_convexity_bound`,
     `barfield_ten_factorial_quartic_vs_odd_power_impossibility`)**: proves for all `n ≥ 2`, odd
     `p ≥ 3`, and odd `u ≥ 1` (unifying Erdős–Obláth `u = 1` with general odd shifts `u`) that
     `n! + u^p = m^p` forces `2^e ∣ n! ↔ 2^e ∣ (m - u)` and the `u`-independent bound
     `2 ^ (p * (n - binaryDigitSum n)) < n!` (with ceiling `p * (n - binaryDigitSum n) < k * n` when
     `n ≤ 2^k`), while `n! = m^p + u^p` (`m ≥ 1`) forces `2^e ∣ n! ↔ 2^e ∣ (m + u)` and
     `2 ^ (p * (n - binaryDigitSum n - 1) + 1) ≤ n!`. Contrasts Barfield's even-quartic Erdős #399
     witness `10! + 36^4 = 48^4` against complete impossibility of `10! ± u^p = m^p` across all odd
     `u ≥ 1` and odd `p ≥ 3`.
   * **Dabrowski square-shift cofactor slices, odd-core divisor equivalence, and `(2^k)!` exclusions
     (`dabrowski_square_shift_bounded_cofactor_finite`,
     `dabrowski_square_shift_finite_iff_balanced_cofactors`,
     `dabrowski_square_shift_odd_core_split_iff`,
     `not_dabrowski_two_pow_factorial_high_even_square_shift`)**: proves explicit cutoffs
     `n ≤ B * (B + 2 * u)` on `m - u ≤ B`, non-weakening reduction of `n! + u^2 = m^2` to
     near-balanced factorizations `K * u < m`, exact odd-core divisor-split equivalence for
     `n! + (2^r * u_zero)^2 = m^2` (`2 * r + 3 ≤ n - binaryDigitSum n`), and unconditional
     impossibility of `(2^k)! + u^2 = m^2` whenever `1 ≤ k` and `2 ^ (2 ^ (k - 1)) ∣ u`.

## References

* H. Brocard, *Question 166*, Nouv. Corresp. Math. 2 (1876), 287; *Question 1532*, Nouv. Ann. Math.
  (3) 4 (1885), 391.
* S. Ramanujan, *Question 469*, J. Indian Math. Soc. 5 (1913), 59.
* P. Erdős and R. Obláth, *Über diophantische Gleichungen der Form `n! = x^p ± y^p` und
  `n! ± m! = x^p`*, Acta Litt. Sci. Szeged 8 (1937), 241–255.
* R. M. Pollack and H. N. Shapiro, *The next to last case of a factorial Diophantine equation*,
  Comm. Pure Appl. Math. 26 (1973), 313–325.
* M. Overholt, *The Diophantine equation `n! + 1 = m^2`*, Bull. London Math. Soc. 25 (1993), 104.
* A. Dabrowski, *On the Diophantine equation `x! + A = y^2`*, Nieuw Arch. Wisk. (4) 14 (1996),
  321–324.
* B. C. Berndt and W. F. Galway, *On the Brocard–Ramanujan Diophantine equation `n! + 1 = m^2`*,
  Ramanujan J. 4 (2000), 41–42.
* F. Luca, *The Diophantine equation `P(x) = n!` and a result of M. Overholt*, Glas. Mat. Ser. III
  37(57) (2002), 269–273.
* D. Berend and J. E. Harmse, *On polynomial-factorial Diophantine equations*, Trans. Amer. Math.
  Soc. 358 (2006), 1741–1779.
* O. Kihel and F. Luca, *Variants of the Brocard–Ramanujan equation*, J. Théor. Nombres Bordeaux 20
  (2008), 353–363.
* L. V. Peixoto, *The Brocard Problem: Structural Invariants, `p`-Adic Density, and the Generative
  Sieve*, `https://arxiv.org/abs/2606.23485` (June 2026).
