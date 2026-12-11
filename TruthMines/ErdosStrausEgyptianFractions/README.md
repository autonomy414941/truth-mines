# The Erdős–Straus and Sierpiński–Schinzel Egyptian Fraction Conjectures (1948 / 1956)

This package (`TruthMines.ErdosStrausEgyptianFractions`) formalizes structural non-weakening prime
characterizations, sharp `4 ∣ K` Jacobi-reciprocity dichotomies on composite-modulus sieve families,
post-Mordell multiplicative prime-factor reductions to relative-density-zero Landau–Mordell primes,
and pure-kernel `2 ≤ n ≤ 100,000` verifications for the **Erdős–Straus Conjecture**
(`4 / n = 1 / x + 1 / y + 1 / z` for all `n ≥ 2`), together with the **Sierpiński (`5 / n`)** and
**Schinzel (`K / n`, `K ≥ 4`)** generalized three-unit-fraction conjectures.

## Main Machine-Checked Results

1. **General-`K` Two-Channel Prime Characterization, Sharp `4 ∣ K` Jacobi-Reciprocity Square
   Dichotomy on Trybushnyi's Sieve Family, and All-`K` Two-Channel Covering Impossibility
   (`GeneralNumeratorTrybushnyiBarriersAndSharpReductions.lean`, `Questions.lean`)**:
   * **Exact non-weakening two-channel prime decomposition
     (`isGeneralizedEgyptian_prime_iff_two_channels`)**: for every numerator `K ≥ 4` and every prime
     `p` with `¬ p ∣ K`, `IsGeneralizedEgyptian K p` holds **if and only if** `p` is covered either
     by the one-`p`-denominator First Channel `K A B C ∣ (B + C) p + A` or by Trybushnyi's
     (`arXiv:2611.14167v2`, Lemma 2.1) two-`p`-denominator Second Channel `(K a c d - 1) ∣ p c + a`
     (with no redundant `n ≥ (a + 1)(K a c d - 1)` side condition, upgrading Lemma 2.1's one-way
     construction to an exact two-channel characterization and subsuming generalized Type-I as the
     `c = 1` slice).
   * **Deterministic `4 ∣ K` Jacobi-reciprocity square barrier
     (`not_trybushnyiChannel_of_four_dvd_sq`, `not_firstChannel_of_four_dvd_coprime_sq`,
     `infinite_uncovered_squares_twoChannel_of_four_dvd`)**: upgrades Trybushnyi Proposition 9.1's
     abstract mutually-independent probabilistic square-sieve model to exact number theory by
     proving that whenever `4 ∣ K`, **no** Trybushnyi triple `(a, c, d)` ever covers **any**
     perfect square `s^2` (with zero coprimality hypothesis), and every Mordell mod-`840` class
     contains infinitely many squares escaping any finite two-channel covering system `(L₁, L₂)`.
   * **Sharpness modulo `4` and all-`K` finite covering impossibility
     (`trybushnyiChannel_sq_of_sq_add_one`, `trybushnyiChannel_sq_of_sq_add_two`,
     `trybushnyiChannel_sq_of_sq_add_self_add_one`,
     `no_finite_twoChannel_covering_system_of_four_le`)**: across all three non-`0 (mod 4)`
     numerator classes (`K = m^2 + 1`, `m^2 + 2`, `m^2 + m + 1` for `m ≥ 2`, starting at
     `K = 5, 6, 7`), Trybushnyi's channel explicitly covers coprime squares `s^2`; nevertheless, for
     every `K ≥ 4` (both `4 ∣ K` and `4 ∤ K`), infinitely many integers `n ≡ 1 (mod 840)` and
     `n ≡ 1 (mod 1260)` escape any finite two-channel covering system.

2. **Post-Mordell Multiplicative Prime-Factor Narrowing, Sierpiński `1259 / 1260` Resolution, and
   Pure-Kernel `2 ≤ n ≤ 100,000` Verification
   (`GeneralNumeratorTrybushnyiBarriersAndSharpReductions.lean`, `Questions.lean`)**:
   * **Non-modular multiplicative prime-factor reductions
     (`isErdosStraus_of_dvd_add_one_mod_four_eq_three`,
     `isErdosStraus_of_shifted_bilinear_divisor`,
     `isErdosStraus_of_quarter_add_three_dvd_mod_three_eq_two`,
     `erdosStraus_all_iff_strict_landau_mordell_primes`)**: resolves `IsErdosStraus p` whenever
     `p + 1` has any divisor `q ≡ 3 (mod 4)` or `(p + 3) / 4` has any divisor `q ≡ 2 (mod 3)`,
     shrinking `ErdosStrausConjecture` non-weakeningly to relative-density-zero (`o(π(N))`) strict
     Landau–Mordell primes `p > 100,000`.
   * **Sierpiński `1,259 / 1,260` resolution and `100,000` pure-kernel cutoffs
     (`sierpinski_of_mod_oneThousandTwoHundredSixty_ne_one`,
     `sierpinski_all_iff_primes_gt_hundredThousand_mod_oneThousandTwoHundredSixty`,
     `erdosStraus_up_to_hundredThousand`, `sierpinski_up_to_hundredThousand`)**: resolves all
     `n ≥ 2` with `n % 1260 ≠ 1` for `5 / n` (including `17 / 18` unit square classes modulo
     `1260`) and verifies both `4 / n` and `5 / n` for all `2 ≤ n ≤ 100,000` in pure Lean 4 kernel
     arithmetic (zero `native_decide`).

3. **Supporting Foundations (`PrimeReductionAndMordellClasses.lean`,
   `QuadraticResidueAndCoveringBarriers.lean`)**:
   * Bilinear divisor completion `four_mul_xyz_iff_bilinear_completion`, odd-prime and Mordell
     mod-`840` (`834 / 840`) reductions, and the master Jacobi reciprocity lemma
     `jacobiSym_neg_eq_neg_one_of_mul_sq_add_one` (`D s^2 + 1 = 4 M K ⟹ jacobiSym (-K) D = -1`).

## Relationship to External Formalizations

* **D. Trybushnyi (`arXiv:2611.14167v2`, `https://github.com/dimatr/erdos-straus-34-lean`, Dec
  2026)** formalizes in Lean 4.22.0 the analytic polymer-gas density upper bound
  `E_K(N) ≤ N exp(-c ((log N)^3 / K)^{1/4})` for `N ≥ 2^{2^{39}}` using Lemma 2.1's sufficient
  family `(K a c d - 1) ∣ n c + a` and Proposition 9.1's abstract mutually-independent square-sieve
  model. Our formalization is completely disjoint and complementary: we prove the exact two-channel
  `↔` prime characterization for all `K ≥ 4`, establish the deterministic `4 ∣ K` Jacobi-reciprocity
  square dichotomy on `(K a c d - 1) ∣ n c + a`, narrow `K = 4` non-weakeningly via non-modular
  multiplicative prime-factor criteria to relative-density-zero Landau–Mordell primes `> 100,000`,
  and certify `2 ≤ n ≤ 100,000` for both `K = 4` and `K = 5` in pure kernel.

## References

* P. Erdős, *On a Diophantine equation*, Mat. Lapok 1 (1950), 192–210.
* R. Obláth, *Sur l'équation diophantienne `4/n = 1/x_1 + 1/x_2 + 1/x_3`*, Math. Z. 52 (1950),
  345–384.
* W. Sierpiński, *Sur les décompositions de nombres rationnels en fractions primaires*, Mathesis 65
  (1956), 16–32.
* B. M. Stewart, *Sums of distinct divisors*, Amer. J. Math. 76 (1954) / *Theory of Numbers*,
  Macmillan, 1964.
* L. J. Mordell, *Diophantine Equations*, Academic Press, London, 1969, Chapter 30, pp. 287–290.
* C. Elsholtz and T. Tao, *Counting the number of solutions to the Erdős–Straus equation on unit
  fractions*, Forum of Mathematics, Pi 1 (2013), e3, 1–69 (`https://arxiv.org/abs/1107.1010`).
* S. E. Salez, *The Erdős–Straus conjecture: New modular equations and checking up to `N = 10^{17}`*,
  `https://arxiv.org/abs/1406.6307` (2014).
* C. Pomerance and A. Weingartner, *On the exceptional set in the Erdős–Straus conjecture*,
  `https://arxiv.org/abs/2511.16817` (2025).
* D. Trybushnyi, *The exponent `3/4` for the exceptional sets of the equations `K/n = 1/x+1/y+1/z`*,
  `https://arxiv.org/abs/2611.14167` (Dec 2026).
