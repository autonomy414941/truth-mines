# Selberg $\Lambda^2$ Sieve and Maynard–Tao Multidimensional Sieve

Shared Track 8.2 foundation infrastructure under `TruthMines/Core/NumberTheory/Sieve/`, extending
Mathlib's `BoundingSieve` and `SelbergLinearForms` with:

1. **General multiplicative Selberg $\Lambda^2$ upper-bound sieve** (`SelbergSieve.lean`,
   Halberstam–Richert Ch. 3 & Theorem 5.7-type; Friedlander–Iwaniec *Opera de Cribro* Ch. 7),
   including exact diagonalization, optimal-weight lower bound and uniqueness on divisors
   `d ∣ P` with `d ≤ z`, the `3^ω(d)` remainder bound, and an unconditional Halberstam–Richert
   Theorem 5.7-type `k`-linear-form prime upper bound (free cutoff `z` and singular-series product
   truncated to primes `p ∣ E`).
2. **Maynard–Tao continuous variational problem and asymptotic lower bound**
   (`MaynardVariational.lean`, Maynard 2015, *Small gaps between primes*, Ann. of Math. 181,
   Proposition 4.3 and §7; eq. (7.1) defines the supremum, Proposition 4.3(2) gives `M_105 > 4`,
   Proposition 4.3(3) states the asymptotic logarithmic bound, and §7 proves it),
   consolidating the canonical simplex definitions (`standardSimplex`, `activeTubeUnion`,
   `measurableSet_activeTubeUnion`, `continuous_insertNth_left`, `standardSimplexEnergy`,
   `marginalFiberIntegral`, `standardMarginalEnergy`, `totalStandardMarginalEnergy`,
   `IsAdmissibleSimplexTest`, `standardMaynardConstant`, `bddAbove_standardMaynardSet`,
   `standardMaynardConstant_ge_of_coordSymmetric`) previously spread across
   `TruthMines/Results/TwinPrimeActiveTubeBounds/` and `TruthMines/Results/MaynardMultiBodySieve/`.
   Proves `standardMaynardConstant k > log(k + 1) - 2 log log(k + 1) - 2` explicitly for all
   `k + 1 ≥ 105` (distinguished from Maynard's Proposition 4.3(3) for sufficiently large `k` and
   Proposition 4.3(2)'s separate `M_105 > 4`; note that the RHS is negative for
   `105 ≤ k + 1 ≤ 212` and turns positive at `k + 1 = 213`), and `standardMaynardConstant k → +∞`.
3. **Maynard–Tao multidimensional sieve criterion and bounded prime gaps conditional on an
   explicit level-of-distribution hypothesis** (`MaynardTaoSieve.lean`). No Bombieri–Vinogradov or
   Elliott–Halberstam theorem is proved or assumed here: `HasLevelOfDistribution θ` is passed as an
   explicit `Prop` hypothesis to every theorem that invokes it (note that `main` separately
   provides `classical_bombieri_vinogradov_prime_count` in
   `TruthMines/Core/NumberTheory/Analytic/PrimeProgressions/PrimeCountingMean.lean` and the prime
   number theorem ratio `primes_ratio` in
   `TruthMines/Core/NumberTheory/Arith/Prime/PrimeCounting.lean`, enabling future unconditional
   and sharp-constant follow-ups).

## Key Declarations

### `SelbergLinearForms.lean` (additions/exports)

- `mobius_indicator`: Möbius divisor-sum indicator `∑_{d ∣ n} μ(d) = [n = 1]` in `ℝ`, reused by
  `Campana/EllipseSieve.lean` (via `export`), `SelbergSieve.lean`, and `MaynardTaoSieve.lean`.
- `sum_moebius_divisors_dvd_dvd`: exposed interval Möbius sum reused directly by `MaynardTaoSieve.lean`.
- `sum_tail_inv_mul_sqrt_le`: generalized telescoping tail bound `∑_{n=D+1}^M (n √n)⁻¹ ≤ 2 / √D`
  (with `sum_Icc_two_inv_mul_sqrt_le` derived directly from the `D = 1` case), reused by
  `MaynardTaoSieve.lean`.
- `prod_primeFactors_one_add_eq_sum_filter_squarefree`: general squarefree Euler-product expansion
  (via Mathlib's `Nat.sum_divisors_filter_squarefree`), used by
  `prod_primeFactors_one_add_div_eq_sum_filter_squarefree` and `MaynardTaoSieve.lean`.
- `siftedSum_le_mainSum_add_weighted`: weighted Selberg $\Lambda^2$ upper bound, from which
  `siftedSum_le_div_selbergSum_add` is derived directly (and reused by `SelbergSieve.lean`).
- `sum_inv_primeFactors_subset_le`: exposed public bound reused directly by `SelbergSieve.lean`.

### General Selberg Sieve (`SelbergSieve.lean`)

- `card_primeFactors_eq_omega`: `n.primeFactors.card = ω n` (shared with `MaynardTaoSieve.lean`).
- `selbergTransform`, `selbergDualWeight`, `selbergTransform_eq_mul_selbergDualWeight`,
  `mainSum_lambdaSquared_eq_sum_selbergDualWeight_sq`: exact Selberg $\Lambda^2$ diagonalization
  `BoundingSieve.mainSum (BoundingSieve.lambdaSquared w) = ∑ l ∈ s.prodPrimes.divisors, BoundingSieve.selbergTerms l * selbergDualWeight s w l ^ 2`.
- `selbergWeight_eq_sum_moebius_div_nu`, `sum_moebius_mul_selbergTransform_eq_apply_one`:
  Möbius inversion formulas connecting sieve weights and transformed weights.
- `mainSum_lambdaSquared_sub_inv_selbergSum_eq`, `inv_selbergSum_le_mainSum_lambdaSquared`,
  `mainSum_lambdaSquared_eq_inv_selbergSum_iff`: exact completion of squares, lower bound
  `(selbergSum s z)⁻¹ ≤ BoundingSieve.mainSum (BoundingSieve.lambdaSquared w)` for all weights
  with `w 1 = 1` and `w d = 0` for `z < d`, and iff characterization of the optimal weights
  `selbergWeight s z` **on divisors `d ∣ P` with `d ≤ z`** (changing a weight at a nondivisor
  below `z` preserves optimality).
- Reuses Mathlib's `Nat.card_pair_lcm_eq`, `Nat.finMulAntidiag_eq_piFinset_divisors_filter`,
  `Nat.disjoint_primeFactors`, `Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime`,
  `ArithmeticFunction.moebius_sq_eq_one_of_squarefree`,
  `ArithmeticFunction.IsMultiplicative.prodPrimeFactors_one_add_of_squarefree`, and
  `Nat.primeFactors_prod`.
- `siftedSum_le_div_selbergSum_add_three_pow_omega`, `siftedSum_le_div_selbergSum_add_of_rem_le`:
  general Selberg upper bounds with `3 ^ ω(d)` remainder weighting (reusing
  `SelbergLinearForms.siftedSum_le_div_selbergSum_add` and Mathlib's `Nat.card_pair_lcm_eq`).
- `log_pow_div_factorial_le_sum_pi_inv_prod`, `linearFormSolutionCount_le_of_lt`,
  `linearFormSolutionCount_eq_of_not_dvd`, `linearFormsPrimeCount_le_of_cutoff`: unconditional
  Halberstam–Richert Theorem 5.7-type Selberg upper bound for simultaneous prime values of `k ≥ 1`
  non-degenerate linear forms (free cutoff `z` and truncated product over `p ∣ E`).

### Maynard Variational Problem (`MaynardVariational.lean`)

- Canonical definitions shared with `TruthMines/Results/TwinPrimeActiveTubeBounds/` and
  `TruthMines/Results/MaynardMultiBodySieve/`: `dilatedSimplex`, `standardSimplex`, `deletedCoord`,
  `deletedSum`, `activeTubeSet`, `activeTubeUnion`, `measurableSet_activeTubeUnion`,
  `continuous_insertNth_left`, `simplexEnergy`, `standardSimplexEnergy`, `marginalFiberIntegral`,
  `truncatedMarginalEnergy`, `totalTruncatedMarginalEnergy`, `standardMarginalEnergy`,
  `totalStandardMarginalEnergy`, `IsAdmissibleSimplexTest` (`IntegrableOn F²`, `IntegrableOn F`,
  and `0 < simplexEnergy k scale F`, contrasted with Maynard's Riemann-integrable tests with
  nonzero marginal energies), `standardMaynardConstant`, `IsCoordSymmetric`, `swapInsertPerm`
  (via Mathlib's `finSuccEquiv'`), `insertNth_comp_swapInsertPerm`,
  `sq_setIntegral_le_mul_setIntegral_div`,
  `sq_intervalIntegral_le_mul_intervalIntegral_div`, `fubini_fiber_activeTubeSet`.
- Symmetry and upper-bound theorems: `marginalFiberIntegral_eq_zero_of_coordSymmetric`,
  `truncatedMarginalEnergy_eq_zero_of_coordSymmetric`,
  `standardMarginalEnergy_eq_zero_of_coordSymmetric`,
  `totalStandardMarginalEnergy_eq_mul_zero_of_coordSymmetric`, `bddAbove_standardMaynardSet`,
  `standardMaynardConstant_ge_of_coordSymmetric`.
- Continuous-test bridges: `isAdmissibleSimplexTest_of_continuousOn`,
  `marginalFiberIntegral_one_eq_setIntegral_Icc`, `standardMarginalEnergy_eq`,
  `continuousOn_marginalFiberIntegral`.
- `exists_continuousOn_standardSimplex_ratio_gt` and
  `standardMaynardConstant_gt_log_sub_two_log_log_sub_two`: for every `k` with `105 ≤ k + 1`,
  `Real.log (k + 1) - 2 * Real.log (Real.log (k + 1)) - 2 < standardMaynardConstant k`,
  attained by an explicit continuous coordinate-symmetric ramp-smoothed profile. (Maynard 2015
  Proposition 4.3(3) and §7 prove the logarithmic bound for sufficiently large `k`, and
  Proposition 4.3(2) separately proves `M_105 > 4`; this formalization establishes the explicit
  threshold `k + 1 ≥ 105`, noting that the RHS is negative for `105 ≤ k + 1 ≤ 212` and turns
  positive at `k + 1 = 213`, so the inequality is nontrivial for `k + 1 ≥ 213`.)
- `exists_continuousOn_standardSimplex_ratio_gt_bound` and
  `tendsto_standardMaynardConstant_atTop`: `Filter.Tendsto standardMaynardConstant Filter.atTop Filter.atTop`.

### Maynard–Tao Multidimensional Sieve (`MaynardTaoSieve.lean`)

- `IsAdmissibleTuple`, `linearFormSolutionCount_tuple_eq_card_image`,
  `linearFormSolutionCount_tuple_lt_of_isAdmissibleTuple`,
  `isAdmissibleTuple_of_primes_gt`, `exists_isAdmissibleTuple`.
- `maynardSupportFinset`, `maynardLambda`, `maynardY_eq_sum_maynardLambda`, `maynardWeight`,
  `maynardS1`, `maynardS2m`, `maynardS2`, `maynardSum`,
  `exists_prime_tuple_count_ge_of_maynardSum_pos` (pigeonhole criterion: assuming **`0 ≤ ρ`**,
  `0 < maynardSum` implies some `n ∈ (N, 2N]` with `n ≡ v₀ (mod W)` has at least `⌊ρ⌋₊ + 1` prime
  shifts `n + h m`; `0 ≤ ρ` is necessary, since a negative `ρ` can make `S(N, ρ) > 0` even when
  all eligible integers are composite, whereas zero weights give `S₁ = S₂ = 0`).
- Arithmetic helpers (reusing Mathlib's `primorial` / `D#`, `primorial_pos`,
  `UniqueFactorizationMonoid.radical`, `UniqueFactorizationMonoid.squarefree_radical`,
  `Nat.totient_eq_div_primeFactors_mul`, `ArithmeticFunction.cardDistinctFactors_prod`,
  `ArithmeticFunction.moebius_sq_eq_one_of_squarefree`, `Nat.card_pair_lcm_eq`,
  `Nat.finMulAntidiag_eq_piFinset_divisors_filter`, `Nat.card_finMulAntidiag_of_squarefree`,
  `Nat.sum_divisors_filter_squarefree`, `Finset.offDiag`, `Measure.restrict_pi_pi`,
  `integral_fintype_prod_eq_pow`, `integral_fintype_prod_eq_prod`,
  `Nat.chineseRemainderOfFinset`,
  `Finset.prod_dvd_of_coprime`, `Finset.prod_dvd_of_isRelPrime`, `Finset.prod_primes_dvd`,
  `Nat.Prime.dvd_primorial_iff`, `MeasureTheory.integrableOn_finset_iUnion`,
  `ArithmeticFunction.IsMultiplicative.map_prod`,
  `ArithmeticFunction.IsMultiplicative.map_prod_of_prime`,
  `ArithmeticFunction.IsMultiplicative.prodPrimeFactors`,
  `Finset.prod_le_prod₀`, `Finset.prod_le_one₀`,
  `Nat.factorization_eq_one_of_squarefree`, `Nat.factorization_lcm`,
  `Nat.squarefree_iff_factorization_le_one`, `Finset.squarefree_prod_of_pairwise_isCoprime`,
  `sum_Ioo_inv_sq_le`,
  `Continuous.finInsertNth` (in `MaynardVariational.lean`), `Nat.Ioc_filter_modEq_card`,
  `BetaSieve.prime_product_squarefree`, `SelbergLinearForms.sum_tail_inv_mul_sqrt_le`, and
  `SelbergSieve.card_primeFactors_eq_omega`): `g2`,
  `totient_eq_prod_primeFactors_of_squarefree`, `sum_divisors_g2_eq_totient`,
  `gt_of_prime_dvd_coprime_primorial`, `odd_of_coprime_primorial`,
  `self_div_totient_le_two_pow_omega`, `sum_sqfree_gt_one_inv_g2_sq_le`, `sum_sqfree_inv_g2_sq_le_two`,
  `sum_sqfree_inv_totient_sq_le_two`, `sum_sqfree_inv_g2_le_two_mul`,
  `sum_sqfree_self_div_totient_sq_le_two_mul`, `abs_sum_sqfree_inv_totient_sub_le`,
  `chebyshev_primes_Ioc_bounds` (via `TruthMines.Core.NumberTheory.ExplicitPrimeBounds.ChebyshevEffective`).
- Diagonal approximations and explicit off-diagonal/remainder bounds (distinguished from the exact
  Möbius inversion `maynardY_eq_sum_maynardLambda`): `maynardS1Main`, `maynardS1Diag`,
  `abs_maynardS1_sub_main_le`, `abs_maynardS1Main_sub_diag_le`, `maynardYm`, `maynardYm_eq_sum_y`,
  `maynardS2mMain`, `maynardS2mDiag`, `abs_maynardS2m_sub_main_le`,
  `abs_maynardS2m_sub_main_of_levelOfDistribution`, `abs_maynardS2mMain_sub_diag_le`,
  `maynardS2mDiag_lower_bound`.
- Explicit distribution hypothesis and main theorems:
  - `primeAPMaxErr` and `HasLevelOfDistribution θ` (defined directly via Core's
    `TruthMines.Core.NumberTheory.Arith.Prime.primeCountingResidueClass`; `HasLevelOfDistribution`
    is an explicit `Prop` hypothesis, never assumed as an axiom or hidden field).
  - `maynard_tao_criterion_of_levelOfDistribution`: given injective admissible `h : Fin (k + 1) → ℕ`,
    `0 < θ < 1`, `HasLevelOfDistribution θ`, `0 ≤ ρ`, `ContinuousOn F (standardSimplex (k + 1))`
    with `0 < standardSimplexEnergy (k + 1) F` (hence `IsAdmissibleSimplexTest (k + 1) 1 F`), and
    `4 * ρ / θ < totalStandardMarginalEnergy F / standardSimplexEnergy (k + 1) F`, for every `N₀`
    there exists `n ≥ N₀` with `⌊ρ⌋₊ + 1 ≤ {m | Nat.Prime (n + h m)}.card`. This is a **weaker
    constant variant** than Maynard's sharp `2 * ρ / θ` criterion (Maynard 2015, Proposition
    4.2), arising from the explicit dyadic Chebyshev bounds used in `chebyshev_primes_Ioc_bounds`
    rather than the Prime Number Theorem; it suffices for qualitative bounded gaps, while
    quantitative `H_1`-type records require the sharp constant `2 * ρ / θ`.
  - `exists_bounded_prime_gaps_of_levelOfDistribution`: under `0 < θ < 1` and
    `HasLevelOfDistribution θ`, for every `m : ℕ` there exists `H : ℕ` such that for every `N₀`,
    some `n ≥ N₀` satisfies `m + 1 ≤ (Finset.filter Nat.Prime (Finset.Icc n (n + H))).card`.
