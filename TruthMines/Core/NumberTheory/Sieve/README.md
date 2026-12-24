# TruthMines.Core.NumberTheory.Sieve

Shared sieve-theoretic infrastructure for **Track 8 (`analytic-sieve-lfunctions`), item 2** of
[FOUNDATIONS.md](../../FOUNDATIONS.md): the general multiplicative Selberg $\Lambda^2$ upper-bound
sieve and the Maynard–Tao multidimensional sieve lower-bound framework for admissible $k$-tuples.

All modules reside under namespace `TruthMines.Core.NumberTheory.Sieve`, depend only on standard
Lean 4 kernel axioms (`propext`, `Classical.choice`, `Quot.sound`), and avoid any GRH/ERH or
`PrimeProgressions` imports. Distribution-level hypotheses enter strictly as explicit theorem
arguments (`HasLevelOfDistribution θ`).

## Modules

| File | Lines | Scope |
| :--- | ---: | :--- |
| `DivisorHarmonicBounds.lean` | 177 | Existing harmonic and distinct-prime-factor sum bounds (`log_add_one_le_sum_inv`, `sum_inv_le_log`, `sum_inv_le_log_real`, `sum_pow_cardDistinctFactors_div_self_le_log_pow`, `sum_pow_cardDistinctFactors_le_self_mul_log_pow`). |
| `SelbergLinearForms.lean` | 1,394 | Existing `BoundingSieve` Selberg weights (`selbergSum`, `selbergWeight`, `one_le_selbergSum`, `abs_selbergWeight_le_one`, `siftedSum_le_div_selbergSum_add`) and linear-form sifting (`linearFormSolutionCount`, `linearFormsSiftedCount`, `linearFormsBoundingSieve`, `linearFormsPrimeCount_one_le_of_cutoff`, `twoLinearFormsPrimeCount_le`). Minimal visibility patch exposes `selbergWeight_one`, `selbergWeight_eq_zero_of_lt`, `sum_divisors_ite_dvd_nu_mul_selbergWeight`, `mainSum_lambdaSquared_selbergWeight`, `@[expose]` on `linearFormSolutionCount` / `linearFormsSiftedCount`, and adds `linearFormsBoundingSieve_totalMass`. |
| `SelbergSieve.lean` | 1,712 | General multiplicative Selberg $\Lambda^2$ diagonalization, quadratic optimality and uniqueness, $\tau_3$-weighted remainder bounds, and simultaneous $k$-linear-form upper bound. |
| `MaynardVariational.lean` | 1,495 | Maynard simplex geometry, continuous energies $I_k(F)$ and $J_k^{(m)}(F)$, variational supremum `maynardConstant`, Maynard's explicit lower bound $M_k > \log k - 2\log\log k - 2$ for $k \ge 105$, and $M_k \to \infty$. |
| `MaynardTaoSieve.lean` | 8,251 | Admissible $k$-tuples, multidimensional Möbius transform and $S_1$/$S_2^{(m)}$ diagonalization, explicit error bounds, discrete-to-Riemann-sum comparison via Chebyshev effective bounds, the Maynard–Tao criterion, and bounded prime gaps under explicit `HasLevelOfDistribution θ`. |

## Key Theorems

### General Multiplicative Selberg $\Lambda^2$ Sieve (`SelbergSieve.lean`)

Builds directly on Mathlib's `BoundingSieve` and `SelbergLinearForms` (reusing `abs_selbergWeight_le_one`,
`selbergSum`, and `selbergWeight`):

- `selbergTransform_eq_mul_selbergDualWeight`, `mainSum_lambdaSquared_eq_sum_selbergDualWeight_sq`:
  exact diagonalization
  `BoundingSieve.mainSum (BoundingSieve.lambdaSquared w) = ∑ l ∈ s.prodPrimes.divisors, BoundingSieve.selbergTerms l * selbergDualWeight s w l ^ 2`.
- `selbergWeight_eq_sum_moebius_div_nu`, `sum_moebius_mul_selbergTransform_eq_apply_one`:
  Möbius inversion formulas connecting sieve weights and transformed weights.
- `mainSum_lambdaSquared_sub_inv_selbergSum_eq`, `inv_selbergSum_le_mainSum_lambdaSquared`,
  `mainSum_lambdaSquared_eq_inv_selbergSum_iff`: exact completion of squares, lower bound
  `(selbergSum s z)⁻¹ ≤ BoundingSieve.mainSum (BoundingSieve.lambdaSquared w)` for all weights
  with `w 1 = 1` and `w d = 0` for `z < d`, and iff characterization of the unique optimal weights
  `selbergWeight s z`.
- `card_lcm_eq_eq_three_pow_omega`: `|{d₁, d₂ : [d₁, d₂] = d}| = 3 ^ ω(d)` for squarefree `d`.
- `siftedSum_le_mainSum_add_weighted`, `siftedSum_le_div_selbergSum_add_three_pow_omega`,
  `siftedSum_le_div_selbergSum_add_of_rem_le`: general Selberg upper bounds with `3 ^ ω(d)`
  remainder weighting.
- `log_pow_div_factorial_le_sum_pi_inv_prod`, `linearFormSolutionCount_le_of_lt`,
  `linearFormSolutionCount_eq_of_not_dvd`, `linearFormsPrimeCount_le_of_cutoff`: unconditional
  Selberg upper bound for simultaneous prime values of `k ≥ 1` non-degenerate linear forms.

### Maynard Variational Problem (`MaynardVariational.lean`)

- `maynardSimplex`, `isClosed_maynardSimplex`, `maynardSimplex_subset_unitCube`,
  `isCompact_maynardSimplex`, `measurableSet_maynardSimplex`, `insertNth_mem_maynardSimplex_iff`.
- `maynardEnergyI`, `maynardFiber`, `continuousOn_maynardFiber`, `maynardEnergyJ`,
  `totalMaynardEnergyJ`, `IsAdmissibleMaynardTest`, `maynardConstant`,
  `maynardEnergyJ_le_maynardEnergyI`, `bddAbove_maynardConstantSet`,
  `maynardConstant_ge_of_coordSymmetric`.
- `maynardConstant_gt_log_sub_two_log_log_sub_two`: for `105 ≤ k + 1`,
  `Real.log (k + 1) - 2 * Real.log (Real.log (k + 1)) - 2 < maynardConstant k`.
- `tendsto_maynardConstant_atTop`: `Filter.Tendsto maynardConstant Filter.atTop Filter.atTop`.

### Maynard–Tao Multidimensional Sieve (`MaynardTaoSieve.lean`)

- `IsAdmissibleTuple`, `linearFormSolutionCount_tuple_eq_card_image`,
  `linearFormSolutionCount_tuple_lt_of_isAdmissibleTuple`,
  `isAdmissibleTuple_of_primes_gt`, `exists_isAdmissibleTuple`.
- `maynardSupportFinset`, `maynardLambda`, `maynardY_eq_sum_maynardLambda`, `maynardWeight`,
  `maynardS1`, `maynardS2m`, `maynardS2`, `maynardSum`,
  `exists_prime_tuple_count_ge_of_maynardSum_pos` (pigeonhole criterion: `0 < maynardSum` implies
  some `n ∈ (N, 2N]` with `n ≡ v₀ (mod W)` has at least `⌊ρ⌋₊ + 1` prime shifts `n + h m`).
- Arithmetic helpers: `g2`, `sum_divisors_g2_eq_totient`, `primorial`,
  `self_div_totient_le_two_pow_omega`, `sum_tail_inv_mul_sqrt_le`,
  `sum_sqfree_gt_one_inv_g2_sq_le`, `sum_sqfree_inv_g2_sq_le_two`,
  `sum_sqfree_inv_totient_sq_le_two`, `sum_sqfree_inv_g2_le_two_mul`,
  `sum_sqfree_self_div_totient_sq_le_two_mul`, `abs_sum_sqfree_inv_totient_sub_le`,
  `chebyshev_primes_Ioc_bounds` (via `TruthMines.Core.NumberTheory.ExplicitPrimeBounds.ChebyshevEffective`).
- Exact diagonalizations and remainder bounds: `maynardS1Main`, `maynardS1Diag`,
  `abs_maynardS1_sub_main_le`, `abs_maynardS1Main_sub_diag_le`, `maynardYm`, `maynardYm_eq_sum_y`,
  `maynardS2mMain`, `maynardS2mDiag`, `abs_maynardS2m_sub_main_le`,
  `abs_maynardS2m_sub_main_of_levelOfDistribution`, `abs_maynardS2mMain_sub_diag_le`,
  `maynardS2mDiag_lower_bound`.
- Explicit distribution hypothesis and main theorems:
  - `HasLevelOfDistribution θ` (explicit `Prop` hypothesis; never assumed as an axiom or hidden field).
  - `maynard_tao_criterion_of_levelOfDistribution`: given injective admissible `h : Fin (k + 1) → ℕ`,
    `0 < θ < 1`, `HasLevelOfDistribution θ`, `0 ≤ ρ`, `IsAdmissibleMaynardTest (k + 1) F`, and
    `4 * ρ / θ < totalMaynardEnergyJ F / maynardEnergyI (k + 1) F`, for every `N₀` there exists
    `n ≥ N₀` with `⌊ρ⌋₊ + 1 ≤ {m | Nat.Prime (n + h m)}.card`. (The factor `4` reflects the explicit
    dyadic Chebyshev bounds used in `chebyshev_primes_Ioc_bounds` rather than the Prime Number Theorem.)
  - `exists_bounded_prime_gaps_of_levelOfDistribution`: under `0 < θ < 1` and
    `HasLevelOfDistribution θ`, for every `m : ℕ` there exists `H : ℕ` such that for every `N₀`,
    some `n ≥ N₀` satisfies `m + 1 ≤ (Finset.filter Nat.Prime (Finset.Icc n (n + H))).card`.
