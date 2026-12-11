# Brocard's Problem and the Ramanujan–Dabrowski–Erdős–Obláth Factorial Equations (1876 / 1913 / 1996)

This package (`TruthMines.BrocardRamanujanFactorialSquares`) formalizes unconditional linear cutoff
bounds, full-factorial CRT ghost-root obstructions, Wilson–Euler moving-prime exclusion laws, and
pure-kernel `n ≤ 1,000` verifications for **Brocard's Problem / Ramanujan's Factorial-Square
Conjecture** (`n! + 1 = m^2`, Erdős Problem #398), together with **Dabrowski's Shifted
Factorial-Square Conjecture** (`n! + A = m^2`) and the **Erdős–Obláth Higher-Power Factorial
Conjecture** (`n! ± 1 = m^p`).

## Main Machine-Checked Results

1. **Unconditional Explicit Linear Cutoff `n < 2 A` for All Non-Square Dabrowski Shifts and
   Pure Square-Shift Equivalence (`DabrowskiNonSquareLinearBound.lean`, `Questions.lean`)**:
   * **Composite CRT Jacobi-reciprocity modulus
     (`exists_composite_jacobi_nonresidue_modulus_lt_two_mul`)**: exploits the fact that factorial
     divisibility `U ∣ n!` (`1 ≤ U ≤ n`) holds for **composite** moduli `U` as well as primes to
     bypass Dirichlet's theorem, Linnik's constant, and GRH completely—constructing for every odd
     squarefree `D ≥ 5` with `D % 4 = 1` and odd `s ≥ 1` an explicit odd modulus `1 ≤ U < 2 * s * D`
     coprime to `s * D` with `jacobiSym (D : ℤ) U = -1`.
   * **Universal linear cutoff (`dabrowski_lt_two_mul_of_not_isSquare`)**: proves unconditionally
     that for **every** non-square `A : ℕ` (`¬ IsSquare A`), every solution `(n, m)` to
     `n! + A = m^2` satisfies `n < 2 * A`.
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
   * **Pure-kernel `n ≤ 1,000` verification (`brocard_up_to_oneThousand_iff`)**: proves
     `∀ n ≤ 1000, (∃ m, n! + 1 = m^2) ↔ n ∈ {4, 5, 7}` in pure Lean 4 kernel arithmetic (zero
     `native_decide`, bypassing direct evaluation of `2,568`-digit `1000!`).

## References

* H. Brocard, *Question 166*, Nouv. Corresp. Math. 2 (1876), 287; *Question 1532*, Nouv. Ann. Math.
  (3) 4 (1885), 391.
* S. Ramanujan, *Question 469*, J. Indian Math. Soc. 5 (1913), 59.
* P. Erdős and R. Obláth, *Über diophantische Gleichungen der Form `n! = x^p ± y^p` und
  `n! ± m! = x^p`*, Acta Litt. Sci. Szeged 8 (1937), 241–255.
* M. Overholt, *The Diophantine equation `n! + 1 = m^2`*, Bull. London Math. Soc. 25 (1993), 104.
* A. Dabrowski, *On the Diophantine equation `n! + A = y^2`*, Nieuw Arch. Wisk. (4) 14 (1996),
  321–324.
* B. C. Berndt and W. F. Galway, *On the Brocard–Ramanujan Diophantine equation `n! + 1 = m^2`*,
  Ramanujan J. 4 (2000), 41–42.
* L. V. Peixoto, *The Brocard Problem: Structural Invariants, `p`-Adic Density, and the Generative
  Sieve*, `https://arxiv.org/abs/2606.23485` (June 2026).
