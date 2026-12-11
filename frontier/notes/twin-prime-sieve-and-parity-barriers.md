# Frontier Note: Twin Prime Equivalences, Polymath8b Simplex Phase Transitions, and Parity/Trace Barriers

- **Catalog ID**: `twin-prime-conjecture` (Twin Prime Conjecture / Bounded Gaps Between Primes)
- **Package**: `TruthMines/TwinPrimeSieveAndParityBarriers/`
- **Primary References**:
  - P. A. Clement, *Congruences for sets of primes*, Amer. Math. Monthly **56** (1949), 23–25.
  - J. Maynard, *Small gaps between primes*, Ann. of Math. (2) **181** (2015), 383–413.
  - D. H. J. Polymath (Polymath8b), *Variants of the Selberg sieve, and bounded intervals containing many primes*, Res. Math. Sci. **1**:12 (2014).
  - J. Stadlmann, *Bounded gaps between primes and smooth-modulus equidistribution* (`arXiv:2608.31126`, 2026), improving the unconditional gap bound from `246` (`H(50)`) to `240` (`H(49)`).

## Summary of Machine-Checked Results

1. **Exact Non-Weakening Arithmetic Equivalences & Narrow Admissible Tuples**:
   - Proves the Euler–Sundaram three-branch hyperbolic composite-grid equivalence (`twinPrimeConjecture_iff_hyperbolicGrid`) and Clement's single-divisibility congruence theorem (`clement_twin_prime_iff`, `twinPrimeConjecture_iff_clement_divisibility`).
   - Proves necessity of Hardy–Littlewood admissibility for infinite prime translates, sharp minimal diameters `H(2) = 2`, `H(3) = 6`, `H(4) = 8`, and `H(5) = 12` (`admissible_five_tuple_diameter_ge_twelve`), and pure-kernel certifications (`0 native_decide`) of narrow admissible `49`- and `50`-tuples of diameters `240` and `246`.
2. **Polymath8b Universal Simplex Ceiling and Exact Phase Transitions**:
   - Proves `maynardTaoRatio F ≤ d * Real.log d / (d - 1)` on the `d`-dimensional Lebesgue simplex `Δ_d` for every `d ≥ 2` and continuous `F` with `maynardTaoI d F > 0`.
   - Establishes the exact `↔` phase transitions `< 2 ↔ d ≤ 4` (Elliott–Halberstam barrier, explaining why `d = 5`, `H(5) = 12` is optimal on `Δ_d`), `< 4 ↔ d ≤ 50` (Bombieri–Vinogradov standard-simplex barrier across both `d = 49`, `H(49) = 240` and `d = 50`, `H(50) = 246`), and `< 8 ↔ d ≤ 2972` (`3`-prime Bombieri–Vinogradov barrier).
3. **Two-Dimensional Selberg Parity and Spectral-Trace Off-Diagonal Barriers**:
   - Proves two-dimensional Selberg squared-sieve indistinguishability against a nonnegative twin-free parity-inverted distribution, lower-sieve nonpositivity (`≤ 0`), and the exact factor-`2` upper-sieve parity loss.
   - Proves permutation-isospectral blindness of diagonal mass/energy to shift-`2` correlations and circularity of assuming a positive `shiftTwoCorrelation a X / X` trace limit on prime-supported weights.
