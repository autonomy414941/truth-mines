# Dujella's Pellian Unicity Conjecture for Three-Prime-Power Families and Baker-Free $D(-1)$-Quadruples

For an integer $k \ge 2$, **Dujella's unicity conjecture** (Problem 4.1 in Andrej Dujella's December 9, 2026 [*Open problems on Diophantine $m$-tuples and elliptic curves*](https://web.math.pmf.unizg.hr/~duje/pdf/open2.pdf); [MathOverflow #88929](https://mathoverflow.net/questions/88929/a-family-of-pellian-equations)) asserts that the Pellian equation

$$x^2 - (k^2 + 1) y^2 = k^2$$

admits at most one positive integer solution $(x, y)$ in the strict strip $0 < y < k - 1$ (between the trivial solution $(k, 0)$ and the universal boundary solution $(k^2 - k + 1, k - 1)$).

Prior published work established unicity for $k = p^m$ and $k = 2 p^m$ ([Filipin, Fujita, and Mignotte 2012](https://doi.org/10.1093/qmath/har013)), for $k = p q$ ([Srinivasan 2015, Theorem 1.4](https://hrcak.srce.hr/file/221043)), for $k = p^m q^n$ with distinct odd primes $p, q$ ([Le and Srinivasan 2023, Theorem 1.2](https://doi.org/10.3336/gm.58.1.04)), and for odd $k$ with $\omega(k) \le 3$ (Swiers 2026), leaving even parameters with $\omega(k) = 3$ open.

## Main Formally Verified Results

* **Full Unconditional Unicity for $k = 2 p^m q^n$ (`dujella_unicity_two_mul_two_odd_prime_powers`)**:
  For all distinct odd primes $p, q$ and all exponents $m, n \ge 1$ not both even ($k \neq 2 s^2$), `DujellaUnicityHolds (2 * (p : ℤ) ^ m * (q : ℤ) ^ n)` holds unconditionally over all integer solutions $(x, y)$ (primitive and imprimitive).
* **Universal Primitive Unicity for All $\omega(k) = 3$, Odd and Even (`primitive_dujella_unicity_three_prime_powers`, `primitive_dujella_unicity_even_three_primes`, `primitive_dujella_unicity_odd_three_primes`)**:
  For any three pairwise coprime prime powers $a, b, c$ — covering every even $k = 2^a p^m q^n$ ($a, m, n \ge 1$, including $k = 2 p^{2 m'} q^{2 n'}$ and $a \ge 2$) and every odd $k = p^m q^n r^\ell$ — there exists at most one coprime positive solution ($\gcd(x, y) = 1$) in $0 < y < k - 1$.
* **Unified Baker-Free Unicity Across $k \in \{2^a, p^m, 2 p^m, p^m q^n\}$ (`dujella_unicity_two_pow`, `no_exceptional_dujella_odd_prime_pow`, `dujella_unicity_two_mul_odd_prime_pow`, `dujella_unicity_two_odd_prime_powers`)**:
  Purely algebraic proofs of full unicity for the four families $k = 2^a$, $k = p^m$, $k = 2 p^m$, and $k = p^m q^n$ ($p, q$ distinct odd primes, arbitrary $a, m, n \ge 1$).
* **Elementary Baker-Free Non-Existence of $D(-1)$-Quadruples (`no_d_minus_one_quadruple_of_dujella_unicity`, `no_d_minus_one_quadruple_two_mul_two_odd_prime_powers`)**:
  For every integer $k \ge 2$, `DujellaUnicityHolds k` implies directly via elementary quadratic gaps that no ordered integers $1 < b < c < k^2 + 1$ form a $D(-1)$-quadruple $\{1, b, c, k^2 + 1\}$ with largest element $k^2 + 1$ (an elementary Baker-free corollary for this largest element; see [Matthews–Robertson–White, §17](https://hrcak.srce.hr/file/165540#page=24) for the earlier reduction and [Bonciocat–Cipu–Mignotte](https://doi.org/10.1112/jlms.12507) for general $D(-1)$-quadruple nonexistence).

## Architecture

| Module | Contents |
| --- | --- |
| [`Basic.lean`](Basic.lean) | `IsDujellaPellSolution`, `IsExceptionalDujellaSolution`, `DujellaUnicityHolds`, `k = 2 m^2` exceptional family, sharp small-norm exclusion `no_coprime_pell_small_norm` ($1 < |N| < 2 k$), and Pell cross-divisibility uniqueness `eq_of_dvd_cross_of_lt` |
| [`CompositionAndDescent.lean`](CompositionAndDescent.lean) | Primitive level reduction `ReducedDujellaSolution`, lower bound $2 k \le k_1^2$ with equality classification, Bézout exclusions `not_sq_dvd_sub_or_add` and `not_half_sq_dvd_sub_or_add`, elementary Pell composition GCD theorem `pell_compose_coprime`, fundamental strip descent `pell_fundamental_descent`, and conjugate cross-exclusion `not_dvd_cross_add_of_exceptional` |
| [`ThreeSplitExclusion.lean`](ThreeSplitExclusion.lean) | Odd prime-power and full $2$-adic sign splitting, split-preserving strip descent `descent_split_solution`, and the universal pure-integer three-split exclusion theorem `no_three_splits_coprime_factors` |
| [`ThreeSplitUnicity.lean`](ThreeSplitUnicity.lean) | Third-split construction `no_two_distinct_splits_prime_power_third` and universal primitive unicity `primitive_dujella_unicity_three_prime_powers` for all odd and even $\omega(k) = 3$ |
| [`ThreePrimeUnicity.lean`](ThreePrimeUnicity.lean) | Elementary divisor factorization over `ℤ`, full unicity for $2^a, p^m, 2 p^m, p^m q^n$, full unconditional unicity `dujella_unicity_two_mul_two_odd_prime_powers` for $k = 2 p^m q^n$ ($\neg(\mathrm{Even}\ m \land \mathrm{Even}\ n)$), and Baker-free $D(-1)$-quadruple exclusion |
| [`Questions.lean`](Questions.lean) | `#frontier` registrations of the four settled theorems and the two open next questions (`DujellaUnicityEvenThreePrimePowers` and `DujellaUnicityConjecture`) |
