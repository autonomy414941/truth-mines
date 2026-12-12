# Bunyakovsky's Conjecture (`TruthMines.BunyakovskyConjecture`)

Pure-kernel Lean 4 formalization of **Viktor Bunyakovsky's Conjecture (1857)**, its finite `(d + 1)`-point GCD admissibility criterion, classical obstruction families, unconditional linear and quadratic slices, and Bateman–Horn / sieve parity barriers.

## Modules

1. `Defs.lean` — Core definitions (`NoFixedPrimeDivisor`, `BunyakovskyAdmissible`, `InfinitelyManyPrimeValues`, `InfinitelyManyDistinctPrimeValues`, `BunyakovskyConjecture`), Gauss's lemma equivalence over `ℚ` (`bunyakovskyAdmissible_iff_rat`), eventual positivity (`eval_pos_of_large`), and equivalence of prime-value infinity and distinct-prime-value infinity (`infinitelyManyPrimeValues_iff_distinct`).
2. `GcdCriterionAndObstructions.lean` — Proof that `NoFixedPrimeDivisor f` is equivalent to `gcd_{0 ≤ k ≤ deg(f)} |f(k)| = 1` (`noFixedPrimeDivisor_iff_gcd_range_eq_one`), plus fixed-divisor obstructions (`X^2 + X + 2`, Fermat's Little Theorem family `X^p - X + p`) and Sophie Germain's reducibility obstruction `X^4 + 4`.
3. `LinearDirichletAndCyclotomicSlices.lean` — Unconditional degree-1 Bunyakovsky via Dirichlet's theorem (`dirichlet_linear_bunyakovsky`), integer shift invariance (`shiftPoly_admissible`), Landau's fourth problem `X^2 + 1` (`xSqPlusOnePoly_admissible`, `odd_prime_dvd_sq_add_one_modEq`), and Euler's `X^2 + X + 41` (`eulerPrimePoly_admissible`, `eulerPrimePoly_prime_lt_forty`).
4. `SieveParityAndBatemanHornBarriers.lean` — Bateman–Horn local root counts `ω_f(p)` and local Euler factor positivity (`batemanHorn_localFactor_pos`), `ω_f(p) ≤ deg(f)` (`localRootCount_le_natDegree`), the `P_2` semiprime threshold (`primeOmega_le_two_of_lt_cube`), and the abstract sieve parity-blindness barrier (`sieve_parity_barrier`).
5. `Questions.lean` — `#frontier` registrations for `OpenBunyakovskyConjecture`, `LandauFourthProblem`, and the settled theorems.
