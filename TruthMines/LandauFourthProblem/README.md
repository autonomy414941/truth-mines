# `TruthMines.LandauFourthProblem`

Pure-kernel Lean 4 formalization of non-weakening Gaussian/arithmetic reductions, physical-space
`SL₂(ℤ)` symmetric-matrix kernel repair, `2020–2026` greatest-prime-factor phase transitions, and
analytic/sieve obstructions for **Landau's fourth problem** (`1912` ICM: whether infinitely many
primes have the form $p = n^2 + 1$).

## Mathematical Scope and Advances

1. **Non-weakening `3/10`-density, Gaussian horizontal-line, and composite-modulus Gauss
   correspondence** ([`GaussianRootsAndGaussReciprocity.lean`](GaussianRootsAndGaussReciprocity.lean)):
   - Proves `four_not_dvd_landauQuadratic`, `landauQuadratic_not_isSquare_of_pos`, and
     `prime_dvd_landauQuadratic_eq_two_or_mod_four_eq_one`.
   - Establishes strict non-weakening `Set.Infinite` reductions of $p = n^2 + 1$ to $4m^2 + 1$
     (`infinite_landauPrimes_iff_infinite_evenQuarterPrimes`) and to the three mod-$5$ classes
     $m \bmod 5 \in \{0, 2, 3\}$, i.e. $n \equiv 0, 4, 6 \pmod{10}$
     (`infinite_landauPrimes_iff_infinite_decimalFilteredPrimes`), alongside the exact
     Gaussian-integer equivalence `Nat.Prime (n^2 + 1) ↔ Irreducible (⟨n, 1⟩ : GaussianInt)` along
     $\operatorname{Im}(z) = 1$ (`natPrime_landauQuadratic_iff_irreducible_gaussianHorizontalLine`).
   - Proves Chinese Remainder multiplicativity `quadRootCount_mul_of_coprime` for
     $\rho_h(m) = \#\{\nu \in \mathbb{Z}/m\mathbb{Z} : \nu^2 + h \equiv 0\}$, complete dyadic and
     odd-prime evaluation $\rho_1(p) = 1 + \chi_4(p)$ (`quadRootCount_one_odd_prime`), the forward
     Brahmagupta–Bezout modular reciprocity identity $\frac{\nu}{r^2+s^2} = \frac{r}{s(r^2+s^2)} -
     \frac{\bar{r}}{s}$ (`gaussReciprocityRoot_sq_add_one_and_exact_fraction`, Merikoski Lemma 17),
     and the full composite-modulus converse Gauss correspondence via Euclidean GCD in $\mathbb{Z}[i]$
     (`exists_coprime_sq_add_sq_of_dvd_sq_add_one`).
2. **`SL₂(ℤ)` symmetric-matrix Type II alignment and repair of Grimmelt–Merikoski Proposition 4.1**
   ([`SymmetricMatrixAndVeroneseKernel.lean`](SymmetricMatrixAndVeroneseKernel.lean)):
   - Formalizes `SL₂(R)` discriminant invariance, $\Gamma_0(a d)$ level preservation, and the full
     Type II lower-triangular unipotent pair alignment theorem (`typeTwoSymmetricPair_align`,
     Lemma 3.2 of Grimmelt and Merikoski, `arXiv:2505.00493v2`).
   - **Literature repair**: Refutes the quartic form $F_{\mathrm{GM}}(w_1, z_2) = u_2^2 - 2 u_1 u_3$
     printed in Proposition 4.1 (page 8) of `arXiv:2505.00493v2`, exhibiting an explicit $h = 1,
     q = 5$ counterexample (`misprintedHeegnerQuartic_counterexample`) and proving that $q \mid
     (u_2^2 - 2 u_1 u_3)$ fails whenever $q \nmid 2 u_1 u_3$. Proves that the corrected Veronese
     conic resultant $u_2^2 - 4 u_1 u_3$ satisfies the universal Bezout resultant identity
     $(a_0 d_0 - b_0 c_0)^5 (u_2^2 - 4 u_1 u_3) \in (L_1, L_2)$ over *every* commutative ring
     (`dvd_veroneseHeegnerQuartic_of_common_slTwo_coset`, dropping even the $\gcd(h, q^2)$
     squarefreeness requirement from the divisibility step), factors as
     $( \mathfrak{a}_1\mathfrak{c}_2 + \mathfrak{c}_1\mathfrak{a}_2 - 2\mathfrak{b}_1\mathfrak{b}_2 )^2 - 4h^2$,
     and obeys the sharp off-diagonal lower bound $u_2^2 - 4 u_1 u_3 \ge 4h + 1 > 0$ for all
     distinct positive-definite forms of discriminant $h > 0$
     (`veroneseHeegnerQuartic_zero_iff_and_sharp_offDiag_lower_bound`).
3. **Chebyshev–Hooley logarithmic budget and `2020–2026` greatest-prime-factor phase transitions**
   ([`ChebyshevHooleyAndExponentPhases.lean`](ChebyshevHooleyAndExponentPhases.lean)):
   - Proves the exact finite Chebyshev–Hooley prime-power logarithmic decomposition
     (`chebyshevHooley_window_log_decomposition`), the Fubini congruence-sieve identity
     (`chebyshevSmallPrimeMass_eq_prime_congruence_sum`), and the quantitative multiplicity lower
     bound (`chebyshevHooley_large_prime_witness_multiplicity`) guaranteeing $\ge \Delta / \log M$
     distinct witnesses $P^+(n^2 + h) > P$.
   - Formalizes the level-of-distribution and Type II phase-transition hierarchy across Merikoski
     (`arXiv:1908.08816v3`, $\varpi = 1.279$ at $\theta = 7/64$), Pascadi (`arXiv:2404.04239v3`,
     $\varpi = 1.3$, proving Type I reaches $1/2$ iff $\alpha \le 5/4$ and deriving the exact
     crossovers $228/203, 136/129, 146/121, 139/114$), and Grimmelt–Merikoski
     (`arXiv:2505.00493v2`, $\varpi = 1.312$), proving the **Spectral-Gap Cancellation Theorem**
     (`grimmeltMerikoski_spectral_gap_cancellation`) that rewrites their error exponents as
     $1 - (\frac{1}{2} - \delta_I)(1 - 2\theta)$ and $1 - \frac{2 - \alpha - 3\beta}{4}(1 - 2\theta)$
     so *any* positive spectral gap $\theta \in [0, 1/2)$ recovers the full $\theta = 0$ ranges.
4. **Machine-verified dispersion, linear-sieve, parity, and character-bias obstructions**
   ([`DispersionAndParityBarriers.lean`](DispersionAndParityBarriers.lean)):
   - **Bilinear Type II extinction**: Every unconditional, Selberg-conditional, or level-averaged
     (Merikoski Conjecture 1) bilinear Type II interval vanishes identically for $\alpha \ge 5/4$
     (`bilinearTypeTwo_extinction_at_five_quarters`), while diagonal-vs-$X^{1/2}$ dispersion caps
     any bilinear decomposition $P = M N$ below $\alpha = 3/2 < 2$
     (`diagonal_dispersion_three_halves_barrier`).
   - **Linear-sieve `4×` overshoot and `√31 / 4` ceiling**: Proves the universal factor-$4$
     overshoot at $\alpha = 1$, the pure Type I saturation wall $\varpi < \sqrt{3/2} \approx
     1.22474 < 5/4$, the PNT-constrained post-$5/4$ Harman–Buchstab ceiling
     $\varpi < \sqrt{31}/4 \approx 1.39194 < 7/5 < 2$, the zero-cost oracle ceiling
     $\varpi < \sqrt{33}/4 \approx 1.43614 < 3/2$, and the arithmetic comparison for Merikoski's
     stated `[1, 5/4]` upper estimate `0.679914` (`1.312` below `1`, `1.313` above `1`; note
     that `0.679914` is an upper bound rather than a lower bound, and Li `arXiv:2406.07575v2`
     obtains total `< 0.9993` at `1.317` using the same decomposition)
     (`linearSieve_factor_four_and_hard_ceilings`).
   - **Selberg parity and character-bias barriers**: Proves conditional level-$D$ divisor-sieve
     blindness equating the truncated weight of any prime $r > D$ and any $D$-rough semiprime
     $p q$ ($p, q > D$) (`roughSemiprime_divisor_sieve_blindness`), arbitrary-level Liouville-balanced congruence
     indistinguishability (`liouvilleParity_congruence_indistinguishability`), small-prime split
     exhaustion of the Chebyshev–Hooley budget (`smallPrime_split_exhaustion_barrier`), and inert
     prime root annihilation (`inertPrime_root_annihilation`).
5. **Frontier registration** ([`Questions.lean`](Questions.lean)):
   - Registers the open landmark question `LandauFourthProblemConjecture` and four settled
     `@[open_question]` theorems under `#frontier`.

## Primary References

- E. Landau, *Gelöste und ungelöste Probleme aus der Theorie der Primzahlverteilung und der
  Riemannschen Zetafunktion*, Proc. Fifth Internat. Congr. Math. (Cambridge, 1912), Vol. 1, 93–108.
- H. Iwaniec, *Almost-primes represented by quadratic polynomials*, Invent. Math. **47** (1978),
  171–188.
- J. Merikoski, *Largest prime factor of $n^2 + 1$*, J. Eur. Math. Soc. **25** (2023), 1253–1284
  (`arXiv:1908.08816v3`).
- A. Pascadi, *Large sieve inequalities for exceptional Maass forms and the greatest prime factor
  of $n^2 + 1$*, Forum Math. Pi **14** (2026), e8 (`arXiv:2404.04239v3`).
- J. Li, *Largest prime factor of $n^2 + 1$* (`arXiv:2406.07575v2`, Theorem 1.1 and Lemma 2.2).
- L. Grimmelt and J. Merikoski, *On the greatest prime factor and uniform equidistribution of
  quadratic polynomials*, `arXiv:2505.00493v2` (May 2025).

## Verification

All modules compile with `-DwarningAsError=true`, zero `sorry`, zero `native_decide`, narrow
`Mathlib.*` imports, and only Lean's three standard axioms (`propext`, `Classical.choice`,
`Quot.sound`):

```bash
python3 tools/verify_lean.py --compiled TruthMines/LandauFourthProblem/*.lean
python3 tools/check_records.py
python3 tools/check_submission.py TruthMines/LandauFourthProblem
```
