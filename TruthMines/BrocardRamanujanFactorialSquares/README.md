# Brocard's Problem, Uniform-in-Shift Odd-Power `2`-Adic Bounds, Full-Factorial Ghost-Root Obstructions, and Dabrowski Square-Shift Slices

This package (`TruthMines.BrocardRamanujanFactorialSquares`) establishes four independent
pure-kernel Lean 4 advances on **Brocard's Problem / Ramanujan's Factorial-Square Conjecture**
(`n! + 1 = m^2`, Erdős Problem #398), **Dabrowski's Shifted Factorial-Square Conjecture**
(`n! + A = m^2`, 1996, reduced to `n! + u^2 = m^2`), and **Shifted Factorial-Power Equations**
(`n! ± u^k = m^k`, Erdős–Obláth 1937; Luca 2002; Berend–Harmse 2006; Erdős Problem #399), accompanied
by a self-contained pure-kernel formalization of the known non-square Dabrowski cutoffs needed to
make the square-shift equivalence axiom-free.

## Independent Contributions vs. Prior Literature

1. **Uniform-in-`u_zero` Odd-Power `2`-Adic Cyclotomic Concentration, Pure-Kernel Erdős–Obláth
   Quartic `1, 3 mod 4` Balance (`2^V T_3 < 4 g^4 T_1`), and All-`k ≥ 3` Fixed-Shift Reduction to
   `k = 2` Square Shifts (`OddPowerAndSquareShiftSlices.lean`, `Questions.lean`)**:
   * **Distinction between the Chebotarev density boundary and the unconditional status of
     fixed-shift `n! + u^k = m^k`**:
     - For any *fixed* shift `u ≥ 1` and any exponent `k` with an **odd prime divisor `p ∣ k`**
       (`P(X) = X^p - v^p = (X - v) Q(X)` of prime-divisor density
       `1/(p - 1) < (p - 1)/p = deg Q / deg P` outside primes dividing `p v`) — as well as any
       multiple of `8` (`X^4 + v^4` of root density `1/4 < 4/8`) — qualitative finiteness in `n` is
       settled unconditionally by D. Berend and J. E. Harmse's general polynomial criterion
       (*Trans. Amer. Math. Soc.* 358 (2006), Theorem 4.1 & Example 4.3,
       `doi:10.1090/S0002-9947-05-03780-3`).
     - At `k = 4`, `X^4 - u^4 = (X - u)(X + u)(X^2 + u^2)` hits the exact `1/2 = 2/4` boundary of
       Berend–Harmse's general polynomial density criterion, **but** fixed-`u` finiteness of
       `n! + u^4 = m^4` itself is **also settled unconditionally** by the `1, 3 mod 4` prime-part
       estimates of P. Erdős and R. Obláth (*Acta Litt. Sci. Szeged* 8 (1937), §§4–5, pp. 251–254,
       `https://www.renyi.hu/~p_erdos/1937-09.pdf#page=11`): putting `g = gcd(m, u) ≤ u` and
       `B = m^2 + u^2`, the primitive sum-of-squares cofactor `B / g^2 ∣ n!` divides `2 T_1`
       (`T_1, T_3` the `1, 3 mod 4` prime parts of `n!`), giving `√(n!) < B ≤ 2 g^2 T_1` and
       `2^V T_3 < 4 g^4 T_1`, while Erdős–Obláth's §5 floor estimates give
       `log(T_1 / T_3) ≤ (1/2 + o(1)) n`, forcing `4 log u ≥ 4 log g ≥ (log 2 - 1/2 - o(1)) n`.
     - Thus fixed-shift finiteness of `n! + u^k = m^k` is settled unconditionally across **every**
       `k ≥ 3`, leaving **`k = 2` (`DabrowskiShiftedFactorialSquareConjecture`: `n! + u^2 = m^2`)
       as the unique fixed-shift exponent `k ≥ 2` remaining open unconditionally**.
   * **Pure-kernel Erdős–Obláth quartic balance & all-`k ≥ 3` reduction
     (`factorial_eq_two_pow_mul_mod_four_parts`, `quartic_shifted_erdos_oblath_mod_four_balance`,
     `all_exponents_ge_three_fixed_shift_finite_of_odd_prime_and_quartic`,
     `all_exponents_shifted_power_finite_iff_square_shifts_of_odd_prime`)**:
     Proves in pure kernel for every solution to `n! + u^4 = m^4` (`u ≥ 1`) that
     `m^2 + u^2 ≤ 2 * (Nat.gcd m u)^2 * oneModFourPart n!` and
     `2 ^ (n - binaryDigitSum n) * threeModFourPart n! < 4 * (Nat.gcd m u)^4 * oneModFourPart n!`,
     and proves that combining `OddPrimeShiftedFactorialFinite` with
     `QuarticFixedShiftFactorialFinite` yields fixed-shift finiteness for all `k ≥ 3`.
   * **Uniform-in-`u_zero` `2`-adic cyclotomic concentration and exponential bounds
     (`odd_power_sub_two_adic_concentration_and_shift_free_bound`,
     `odd_power_general_shift_two_adic_deflated_bound`,
     `odd_power_add_two_adic_concentration_and_convexity_bound`,
     `barfield_ten_factorial_quartic_vs_odd_power_impossibility`)**: Whereas fixed-shift finiteness
     theorems fix `(k, u)` (allowing `g = gcd(m, u) ≤ u` or prime exclusions dividing `p u`), our
     `2`-adic cyclotomic parity analysis proves for **all** `n ≥ 2`, odd `p ≥ 3`, odd `u_zero ≥ 1`,
     and `r : ℕ` with `p * r < n - binaryDigitSum n` that `n! + (2^r * u_zero)^p = m^p` forces
     `2 ^ (n - binaryDigitSum n - (p - 1) * r) ∣ (m - 2^r * u_zero)` and the
     **`u_zero`-independent inequality** `2 ^ (p * (n - binaryDigitSum n) - p * (p - 1) * r) < n!`
     (recovering `2 ^ (p * (n - binaryDigitSum n)) < n!` at `r = 0`, and
     `2 ^ (p * (n - binaryDigitSum n - 1) + 1) ≤ n!` for `n! = m^p + u^p`). For any fixed `n ≥ 2`,
     this rules out infinitely many varying `(u, p)` pairs simultaneously — in particular, at
     Barfield's factorial `n = 10` (`10! + 36^4 = 48^4`, `gcd(48, 36) = 12`), `10! ± u^p = m^p` has
     **no** solution across all odd `u ≥ 1` and all odd `p ≥ 3`.

2. **Dabrowski Square-Shift Cofactor Slices, Exact Odd-Core Divisor Equivalence, and `(2^k)!`
   Infinite Exclusions (`OddPowerAndSquareShiftSlices.lean`, `Questions.lean`)**:
   * Proves explicit cutoffs `n ≤ B * (B + 2 * u)` on bounded lower-cofactor slices `m - u ≤ B`,
     non-weakening reduction of `n! + u^2 = m^2` to near-balanced factorizations `K * u < m`
     (`dabrowski_square_shift_finite_iff_balanced_cofactors`), exact odd-core divisor-split
     equivalence for `n! + (2^r * u_zero)^2 = m^2` when `2 * r + 3 ≤ n - binaryDigitSum n`
     (`dabrowski_square_shift_odd_core_split_iff`), and unconditional impossibility of
     `(2^k)! + u^2 = m^2` for every `k ≥ 1` and every `u` divisible by `2 ^ (2 ^ (k - 1))`
     (`not_dabrowski_two_pow_factorial_high_even_square_shift`).

3. **Non-Trivial Full-Factorial CRT Ghost-Root Obstruction Modulo Divisors of `n!`
   (`GhostRootObstructionsAndWilsonSieve.lean`, `Questions.lean`)**:
   * Proves complete resolution of `n! = m^2 + 1` (`(1, 0)` and `(2, 1)`), exact coprime
     consecutive-factor equivalence `4 Y (Y + 1) = n!` (`n ≥ 4`), and that for **every** `n ≥ 5`,
     `4 Y (Y + 1) ≡ 0 (mod n!)` admits a genuinely non-trivial ghost root `1 ≤ Y ≤ n! / 4 - 2`
     (`(2 Y + 1)^2 % n! = 1` with `3 ≤ 2 Y + 1 ≤ n! - 2`,
     `exists_nontrivial_full_factorial_ghost_root`), proving that no `n ≥ 5` can ever be eliminated
     solely by congruences modulo divisors `d ∣ n!` (in contrast to archimedean exact-product tests
     such as Peixoto's Algorithm 1, `arXiv:2606.23485v1` §7.2.1, or external primes `q > n` such as
     `11 ∣ p_6#` in Peixoto eq. (2)).

4. **Wilson-Prime Square-Divisibility Lock and Moving-Prime Euler Exclusion Law
   (`GhostRootObstructionsAndWilsonSieve.lean`, `Questions.lean`)**:
   * Proves the **Wilson-prime lock** `(n + 1).Prime ∧ n! + 1 = m^2 ⟹ (n + 1)^2 ∣ (n! + 1)`
     (`wilson_prime_lock_of_brocard`), the `O(k)` moving-prime Euler exclusion criterion at odd
     primes `q = n + k` (`not_factorial_add_eq_sq_of_shifted_prime_euler`), and a self-contained
     pure-kernel `n ≤ 1,000` verification (`brocard_up_to_oneThousand_iff`, zero `native_decide`).

5. **Self-Contained Non-Square Dabrowski Cutoffs Enabling `dabrowski_all_shifts_iff_square_shifts`
   (`DabrowskiNonSquareLinearBound.lean`, Prior-Work Attribution)**:
   * Formalizes in pure kernel `n < 2 * A` for all non-square `A` (due to Maohua Le, *Smarandache
     Notions J.* 9 (1998), 125–126, `https://fs.unm.edu/SNJ9.pdf#page=126`, via `n < 2 S(A) ≤ 2 A`)
     and folded Jacobi-reciprocity **prime-witness** extraction `exists_odd_prime_nonresidue_lt_deflated`
     (`D ≥ 5` odd squarefree, `D % 4 = 1` ⟹ odd prime `q` coprime to `s * D` with `(D / q) = -1` and
     `q * D.minFac ^ r < s * D` whenever `D.minFac ^ r ∣ s`), matching Theorem 2.1 of
     `mathdiscoveries/brocard-ramanujan-factorial` (`BrocardFactorial/RungeAndShifts.lean`, Zenodo
     `doi:10.5281/zenodo.24999794`; composite witnesses give no gain over prime witnesses) so that
     `dabrowski_all_shifts_iff_square_shifts` is self-contained.

## References

* H. Brocard, *Question 166*, Nouv. Corresp. Math. 2 (1876), 287; *Question 1532*, Nouv. Ann. Math.
  (3) 4 (1885), 391.
* S. Ramanujan, *Question 469*, J. Indian Math. Soc. 5 (1913), 59.
* P. Erdős and R. Obláth, *Über diophantische Gleichungen der Form `n! = x^p ± y^p` und
  `n! ± m! = x^p`*, Acta Litt. Sci. Szeged 8 (1937), 241–255
  (`https://www.renyi.hu/~p_erdos/1937-09.pdf#page=11`).
* R. M. Pollack and H. N. Shapiro, *The next to last case of a factorial Diophantine equation*,
  Comm. Pure Appl. Math. 26 (1973), 313–325.
* M. Overholt, *The Diophantine equation `n! + 1 = m^2`*, Bull. London Math. Soc. 25 (1993), 104.
* A. Dabrowski, *On the Diophantine equation `x! + A = y^2`*, Nieuw Arch. Wisk. (4) 14 (1996),
  321–324.
* M. Le, *On the Diophantine equation `n! + k = m^2`*, Smarandache Notions J. 9 (1998), 125–126
  (`https://fs.unm.edu/SNJ9.pdf#page=126`).
* B. C. Berndt and W. F. Galway, *On the Brocard–Ramanujan Diophantine equation `n! + 1 = m^2`*,
  Ramanujan J. 4 (2000), 41–42.
* F. Luca, *The Diophantine equation `P(x) = n!` and a result of M. Overholt*, Glas. Mat. Ser. III
  37(57) (2002), 269–273.
* D. Berend and J. E. Harmse, *On polynomial-factorial Diophantine equations*, Trans. Amer. Math.
  Soc. 358 (2006), 1741–1779 (`https://doi.org/10.1090/S0002-9947-05-03780-3`).
* O. Kihel and F. Luca, *Variants of the Brocard–Ramanujan equation*, J. Théor. Nombres Bordeaux 20
  (2008), 353–363.
* L. V. Peixoto, *The Brocard Problem: Structural Invariants, `p`-Adic Density, and the Generative
  Sieve*, `https://arxiv.org/abs/2606.23485` (June 2026).
* T. B. Hughes, *Brocard-Ramanujan Rising-Factorial Theory: 2-Adic Laurent Trichotomy, Linear
  Non-Square Cutoff, ABC Barrier, Local Solubility, and Sieve Regimes*,
  `https://mathdiscoveries.org/results/brocard-ramanujan-factorial`,
  `https://github.com/mathdiscoveries/brocard-ramanujan-factorial`, Zenodo
  `doi:10.5281/zenodo.24999794` / `doi:10.5281/zenodo.24999795` (December 2026).
