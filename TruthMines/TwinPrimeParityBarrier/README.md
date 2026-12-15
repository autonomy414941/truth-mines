# Twin Prime Conjecture ($H_1 = 2$) and Parity-Barrier Arithmetic

## Overview & External Literature Context

This directory contains the dedicated campaign formalization targeting the **Twin Prime Conjecture** ($H_1 = 2$, `TwinPrimeConjecture`) and the exact arithmetic mechanisms governing Selberg's parity barrier at $k = 2$ (contrasted directly against the parity-accessible $k = 3$ admissible benchmark `tripleTuple = {0, 2, 6}`).

External literature benchmarks and inputs referenced in this formalization:
- **Selberg Parity Barrier & Chen Switching**: Selberg's parity obstruction for non-negative sieve weights on $k = 2$, and Chen's switching method ($p + 2 = P_2$).
- **GPY / Maynard–Tao / Polymath8b**: Goldston–Pintz–Yıldırım, Maynard, Tao, and Polymath8b (`arXiv:1407.4897`), establishing $H_1 \le 246$ unconditionally and $H_1 \le 6$ ($k = 3$) as the parity-barrier ceiling of non-negative multidimensional sieves under Elliott–Halberstam.
- **Vaughan's Identity & Linnik Dispersion**: Vaughan's exact four-term bilinear decomposition of the von Mangoldt function $\Lambda$ into Type-I and Type-II sums.
- **Pascadi's Variable-Exponent Linear Sieve**: Pascadi (`arXiv:2505.00653`, Theorem 5.4), providing level of distribution $\vartheta(t) = \min((1+t)/2, (2-3t)/2) \in [1/2, 5/8]$ on well-factorable weights without smooth-number constraints.
- **Chowla / Liouville Correlations**: Chowla's two-point conjecture $\sum_{n \le N} \lambda(n)\lambda(n+2) = o(N)$ and Matomäki–Radziwiłł–Tao averaged multiplicative correlation bounds.

All **18 Lean 4 modules** in this directory compile with zero `sorry`, zero `native_decide`, zero compiler warnings, and only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Because the top-level conditional reductions still depend on open analytic inputs (enumerated explicitly below), this campaign branch remains in **Draft** per `AGENTS.md` and `REVIEW.md`.

## Proved Structural Findings & Obstructions on the Rough-Sifted Vaughan Route

1. **Exact Möbius–Liouville Sign Collapse (`HyperbolaRoughLiouvilleDuality.lean`)**:
   - Because $\lambda$ is completely multiplicative and $\lambda(p) = -1 = \mu(p)$ on primes, **$\mu(e)\,\lambda(e m) = \mu^2(e)\,\lambda(m)$** holds unconditionally for all $e, m \ge 1$ (`moebius_mul_liouvilleSign_mul_eq`).
   - Expanding $\mathbf{1}_{\mathrm{IsRough}\,z\,k} = \sum_{e \mid k,\, P^+(e) < z} \mu(e)$ therefore collapses every alternating Möbius sign into non-negative squarefree indicators:
     $$\mathbf{1}_{\mathrm{IsRough}\,z\,k}\,\lambda(k) = \sum_{\substack{e \mid k \\ \mu^2(e) = 1,\; P^+(e) < z}} \lambda(k / e)$$
     (`rough_liouvilleSign_eq_sum_smoothSqfreeDivisors`). Because $\mu^2(e) \in \{0, 1\} \ge 0$, alternating-sign Rosser–Iwaniec truncations cannot drop smooth divisors $e > D$ from $\mathbf{1}_{\mathrm{IsRough}\,z\,(n+2)}\,\lambda(n + 2)$.

2. **Falsification of Two-Sided $|\mathcal{L}(N; N^{0.27})| \le (3/1000)\,W$ & Hard-Cutoff Long-Modulus Obstruction (`HyperbolaRoughLiouvilleDuality.lean`)**:
   - For $N + 2 < z^4$ ($\beta = 27 / 100$), $\sum_{p \in \mathcal{S}(z, D, N)} \lambda(p + 2) = -|\mathcal{T}| + |\mathcal{S}_{\Omega=2}| - |\mathcal{S}_{\Omega=3}|$ (`sum_siftedTwinCandidates_liouville_eq_semiprimes_sub_twins_sub_triprimes`).
   - In units of `twinSieveScale C₂ N = 2 C₂ N / (log N)^2`, the Hardy–Littlewood–Buchstab densities at $\beta = 27 / 100$ satisfy $w_1 = 1$, $w_2(0.27) = \ln(73/27) < 995/1000$ (`log_73_div_27_lt_995_div_1000`, true value $\approx 0.994623$), and $w_3(0.27) \ge 1/28 > 35/1000$ (`triprimeIntegrand_ge_25_div_21_on_subinterval`, true value $\approx 0.083399$), so
     $$-1 + \ln(73/27) - I_3(27/100) < -\frac{4}{100} < -\frac{3}{1000} < 0$$
     (`roughLiouvilleBuchstab27_lt_neg_four_div_100`, true limit $\approx -0.088777$).
   - Consequently (`hardCutoff_longModulus_obstruction_of_shortModulus_cancel`), if the short-modulus sum $S_{\mathrm{I}}(N; E_0)$ ($e \le E_0$) cancels to $|S_{\mathrm{I}}| \le (3/1000)\,W$, then:
     1. Two-sided $|\mathcal{L}| \le (3/1000)\,W$ is **violated** in the Hardy–Littlewood world by $> 13\times$ (and $> 29\times$ against the true constant $-0.0888$);
     2. The complementary $e > E_0$ sum **cannot** vanish to $o(W)$ and must carry $S_{\mathrm{II}} \le -(37/1000)\,W$; and
     3. The **one-sided** upper bound $\mathcal{L} \le +(3/1000)\,W$ required by `two_mul_twinPrimes_eq_sifted_sub_two_triprimes_sub_liouville` holds strictly with large slack.

3. **Dirichlet Hyperbola Duality & Bombieri–Vinogradov Factorability (`HyperbolaRoughLiouvilleDuality.lean`)**:
   - Reindexing $e \cdot m = k$ at cutoff $E_0$ splits $\mathbf{1}_{\mathrm{IsRough}\,z\,k}\,\lambda(k)$ identically into `hyperbolaRegimeI z E₀ k + hyperbolaRegimeII z E₀ k` (`rough_liouvilleSign_eq_hyperbolaRegimeI_add_regimeII`), where Regime I sums $\lambda(k / e)$ over short smooth $e \le E_0$ and Regime II sums $\lambda(m)$ over short quotients $1 \le m < k / E_0$ with squarefree `< z`-smooth $k / m$.
   - Every $z$-smooth integer $e > E_0$ ($2 \le z, 1 \le E_0$) possesses a divisor $d \mid e$ in $(E_0 / z, E_0]$ (`exists_divisor_in_bvWindow_of_smooth_gt`), placing $d \in (N^{0.22}, N^{0.49}]$ inside the Bombieri–Vinogradov range when $z = \lfloor N^{0.27} \rfloor$ and $E_0 = \lfloor N^{0.49} \rfloor$.

4. **Concrete `1`-Bounded Actual-Vaughan Normalization & Averaged Off-Diagonal Dispersion (`ActualVaughanOneSidedAssembly.lean`)**:
   - Eliminates abstract `1`-bounded existential weight hypotheses by normalizing actual `vaughanAlpha V₀ u` and `vaughanBeta U₀ v` via `vaughanBoxNormFactor`, proving `|vaughanNormAlpha| ≤ 1` and `|vaughanNormBeta| ≤ 1` unconditionally (`abs_vaughanNormAlpha_le_one`, `abs_vaughanNormBeta_le_one`), factoring the constant-log Type-II Vaughan bilinear sum on every residue fiber (`actualVaughan_bilinear_eq_boxNormFactor_mul`), and discharging the entire `vaughanBoxNormFactor`-weighted multi-box Type-II diagonal unconditionally whenever `θ_norm < (θ_U - θ_E) / 4` (`multiBox_normedDiagonal_eventually_lt_twinSieveScale`).
   - Replaces uniform pointwise progression hypotheses by the averaged off-diagonal dispersion `avgProgressionOffDiag` across ordered pairs `u₂ < u₁` in each short-modulus fiber (`abs_bilinearShiftedLiouville_le_diag_add_avgOffDiag`, `twinPrimeConjecture_of_oneSided_hyperbola_actualVaughan`).

## Scope Classification: Unconditional Lean 4 Theorems vs. Open Analytic Core

| Layer | Status in Lean 4 | Key Verified Declarations |
| :--- | :--- | :--- |
| **Exact Combinatorial, Multiplicative, Buchstab, Vaughan, Abel, Hyperbola & Multi-Box Diagonal Theorems** | **Unconditional** (no unproved analytic hypotheses) | `two_mul_twinPrimes_eq_sifted_sub_two_triprimes_sub_liouville`, `siftedTriprimeShifts_card_le_unrestrictedGlobalSwitchedSelberg`, `pascadiQuarterRoughNetBudget_unsplit54_gt_pos`, `moebius_mul_liouvilleSign_mul_eq`, `rough_liouvilleSign_eq_hyperbolaRegimeI_add_regimeII`, `roughLiouvilleBuchstab27_lt_neg_four_div_100`, `hardCutoff_longModulus_obstruction_of_shortModulus_cancel`, `exists_divisor_in_bvWindow_of_smooth_gt`, `vonMangoldt_eq_vaughan_four_terms`, `vonMangoldt_div_log_eq_unifiedTypeI_add_typeII`, `nonPrime_normVonMangoldt_eventually_lt_twinSieveScale`, `abs_sum_unifiedTypeI_oddSieveWeight_le_unweighted_ap`, `sum_shortModulusFiberSet_mass_le`, `shortModulus_residueFiber_eventually_ge_rpow_and_two`, `abs_vaughanNormAlpha_le_one`, `abs_vaughanNormBeta_le_one`, `actualVaughan_bilinear_eq_boxNormFactor_mul`, `abs_bilinearShiftedLiouville_le_diag_add_avgOffDiag`, `multiBox_normedDiagonal_eventually_lt_twinSieveScale` |
| **Remaining Open Analytic Core for `TwinPrimeConjecture`** | **Open / Conditional** (explicitly parameterized in `twinPrimeConjecture_of_oneSided_hyperbola_actualVaughan`) | (1) Polylogarithmic saving $(\log N)^{-A}$ ($A > 5$ due to raw Regime-I mass $\asymp N \asymp (\log N)^2 W$ and Vaughan log/divisor factors) in the averaged off-diagonal two-point Liouville progression correlation `avgProgressionOffDiag` + Type-I unweighted progression Liouville sums; (2) One-sided upper bound on Regime-II shifted friable prime sums + fine-box $1/\log(uv)$ discretization remainder (`E_oneSidedHyperbola`); (3) Formalized Pascadi quarter-rough linear-sieve lower bound and Chen-switched Selberg prime-distribution inputs (`hfreq`, `E_disc`, `E_switch`). |

## Module Architecture (18 Pure $H_1 = 2$ Modules)

1. **`Defs.lean`** — Canonical definitions of `nthPrime`, `primeGap`, `BoundedPrimeGapAtMost`, `TwinPrimeConjecture`, `IsAdmissibleTuple`, and `DHL`, with `boundedPrimeGapAtMost_one_two_iff_twinPrimeConjecture`, `twinTuple = {0, 2}`, and parity-ceiling reference `tripleTuple = {0, 2, 6}`.
2. **`LiouvilleParityBridge.lean`** — $z$-rough multiplicity cutoffs (`pow_bigOmega_le_of_isRough`), exact cube-rough Liouville parity identities (`gpy_sum_eq_liouville_sum_on_cubeRough`), and signed von Mangoldt prime-pair detection (`exists_prime_pair_of_signed_vonMangoldt`).
3. **`SignedPrimePowerBounds.lean`** — Unconditional proper-prime-power collision bounds (`nonPrimePairCollisionSum_le`) and signed-envelope prime-pair criteria.
4. **`BuchstabCollarIdentity.lean`** — Exact $z$-rough Buchstab semiprime collar decomposition and logarithmic parity-equilibrium antiderivatives (`collarAntideriv_half_sub_eq`).
5. **`SelbergCollarBridge.lean`** — Duplicate-free ordered semiprime slice bijections and $q$-dependent 2-form Selberg upper bounds (`twinCriticalCollarFinset_card_le_qDependentSelberg`).
6. **`CriticalCollarParityElimination.lean`** — Exact 3-way candidate partition (`siftedTwinCandidates_card_eq_twins_add_medium_add_orderedCollar`) and sub-factor-2 collar reductions.
7. **`QuarterRoughLiouvilleReduction.lean`** — Exact quarter-rough ($N + 2 < z^4$) identity $2|\mathcal{T}| = |\mathcal{S}| - 2|\mathcal{S}_{\Omega=3}| - \sum_{p \in \mathcal{S}} \lambda(p + 2)$ (`two_mul_twinPrimes_eq_sifted_sub_two_triprimes_sub_liouville`).
8. **`BilinearSpectralCancellation.lean`** — Cauchy–Schwarz Type-II off-diagonal 2-point affine Liouville dispersion (`abs_bilinearShiftedLiouville_lt_of_offDiagonal_saving`) and `ZMod M` DFT major/minor-arc bounds.
9. **`TriprimeSwitchingBounds.lean`** — Ordered triprime bijections and unrestricted-$z_0$ global Chen-switched Selberg upper bounds (`siftedTriprimeShifts_card_le_unrestrictedGlobalSwitchedSelberg`).
10. **`PascadiQuarterRoughBudget.lean`** — Certified Simpson fourth-order rational upper bound $I_3(27/100) \le 835/10000$ and positive net quarter-rough margin $> +13/1000$ at unsplit $\theta_{\mathrm{switch}} = 54/100$ (`pascadiQuarterRoughNetBudget_unsplit54_gt_pos`).
11. **`OffDiagonalLiouvilleCancellation.lean`** — Complete multiplicativity of `liouvilleSign`, exact progression reindexing of two-slope affine correlations (`sum_offDiag_affine_liouville_eq_progression_shift`), and zero-dilution-loss `ZMod (d * Q)` DFT bounds.
12. **`SiftedBilinearLiouvilleBridge.lean`** — Pure Type-II sifted factorizations of composite quarter-rough integers (`exists_typeII_factorization_of_quarterRough_not_prime`) and multi-box dispersion assembly.
13. **`VaughanBilinearLiouvilleBridge.lean`** — Exact four-term Vaughan identity (`vonMangoldt_eq_vaughan_four_terms`), zero-error odd-modulus fiber sifting (`sum_sieveWeight_bilinear_eq_bare_fibers`), and unconditional multi-box diagonal vanishing (`multiBox_diagonal_eventually_lt_twinSieveScale`).
14. **`VaughanSiftedDecomposition.lean`** — Exact sifted prime-vs-von-Mangoldt bridge, unconditional proper-prime-power vanishing (`nonPrime_normVonMangoldt_eventually_lt_twinSieveScale`), unified Type-I coprime slice reduction (`vonMangoldt_div_log_eq_unifiedTypeI_add_typeII`), and fine-box $1/\log(uv)$ decoupling.
15. **`TypeIProgressionAbelBridge.lean`** — Order-preserving Type-I CRT arithmetic-progression bijection (`typeISlice_eq_image_apIoc`) and factor-`1` monotone Abel summation eliminating `1 / log n` (`abs_sum_unifiedTypeI_oddSieveWeight_le_unweighted_ap`).
16. **`ConcreteVaughanFiberBoxes.lean`** — Sharp `ℕ` residue-fiber cardinality bounds, total short-modulus fiber mass $\le 2|U||V|(1 + \log E_0)$ (`sum_shortModulusFiberSet_mass_le`), unconditional coefficient caps (`abs_vaughanAlpha_le_divisors_card`, `abs_vaughanBeta_le_log`), and unconditional fiber width lower bounds (`shortModulus_residueFiber_eventually_ge_rpow_and_two`).
17. **`HyperbolaRoughLiouvilleDuality.lean`** — Möbius–Liouville sign collapse (`moebius_mul_liouvilleSign_mul_eq`), strict negativity of the quarter-rough Hardy–Littlewood–Buchstab Liouville constant (`roughLiouvilleBuchstab27_lt_neg_four_div_100`), hard-cutoff long-modulus obstruction & one-sided non-vacuity (`hardCutoff_longModulus_obstruction_of_shortModulus_cancel`), Dirichlet Hyperbola Duality (`rough_liouvilleSign_eq_hyperbolaRegimeI_add_regimeII`), and Bombieri–Vinogradov greedy factorability (`exists_divisor_in_bvWindow_of_smooth_gt`).
18. **`ActualVaughanOneSidedAssembly.lean`** — Concrete `1`-bounded normalized actual-Vaughan weights (`vaughanNormAlpha`, `vaughanNormBeta`, `actualVaughan_bilinear_eq_boxNormFactor_mul`), averaged off-diagonal progression dispersion (`avgProgressionOffDiag`, `abs_bilinearShiftedLiouville_le_diag_add_avgOffDiag`), unconditional normalized multi-box diagonal discharge (`multiBox_normedDiagonal_eventually_lt_twinSieveScale`), and non-vacuous one-sided assembly (`twinPrimeConjecture_of_oneSided_hyperbola_actualVaughan`).
