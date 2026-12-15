# Twin Prime Conjecture, Prime $k$-Tuples, and Parity-Barrier Mechanisms

## Overview & Literature Context

This directory serves as the dedicated flagship campaign workspace targeting the **Twin Prime Conjecture** ($H_1 = 2$), the **Dickson–Hardy–Littlewood Prime $k$-Tuples Conjecture** ($\mathrm{DHL}[k, j]$), and **parity-barrier-breaking mechanisms** for unconditional prime-gap bounds beyond both the classical Polymath8b benchmark ($H_1 \le 246$, `arXiv:1407.4897`) and Stadlmann's prime-in-AP benchmark ($H_1 \le 240$ at $\theta = 0.525$, `arXiv:2212.10867`), as well as the December 2026 external frontier:
- $H_1 \le 176$ — Song & Yue (`arXiv:2612.03693`);
- $H_1 \le 168$ — Song & Yue (`https://hexagonmath.org/pdf/2612.01611v1`, Section 3.5, Definition 3.30 / Theorem 3.31, p. 24) and Xinrui Li's conditional Lean formalization (`https://hexagonmath.org/pdf/2612.01881v1`, `Clrs17/PrimeGaps168`);
- $H_1 \le 158$ — Elliot Glazer (`https://github.com/elliotglazer/astra-6-3-math/tree/prime-gaps-v2.0.0/bounds/158`, unreviewed GitHub release `prime-gaps-v2.0.0`, $k = 35$, 146-page TeX/C++ computational certificate without Lean formalization).

By the Engelsma / Sutherland MIT Prime Gaps table (`https://math.mit.edu/~primegaps/`) and OEIS A008407 (`https://oeis.org/A008407`), the narrowest admissible $k$-tuples below $D(37) = 168$ have optimal diameters $D(36) = 162$ (`narrowTuple36Vec`), $D(35) = 158$ (`narrowTuple35Vec`), $D(34) = 156$ (`narrowTuple34Vec`), and $D(33) = 152$ (`narrowTuple33`), making $H_1 \le 162$ ($k = 36$) the first admissible threshold strictly below the peer-circulated `168` bound and $H_1 \le 156$ ($k = 34$) the first open admissible threshold strictly below `158`.

All **31 Lean 4 modules** in this directory compile with zero `sorry`, zero `native_decide`, zero warnings, and only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), paired with the dual-language (`Python Fraction` + `C++20 BigInt`) zero-float Dirichlet simplex certificate suite in `certificates/twin-prime-parity-barrier/`.

## Scope Classification: Proved Unconditional Theorems vs. Conditional Analytic Reductions

| Category | Status in Lean 4 | Representative Verified Declarations |
| :--- | :--- | :--- |
| **Exact Combinatorial, Algebraic, Variational, Divisor-Modulus, Selberg-Orthogonal & Vaughan/CRT/Abel Bounds** | **Unconditional** (no external hypotheses) | `siftedTwinCandidates_card_eq_twins_add_medium_add_orderedCollar`, `siftedTriprimeShifts_card_le_unrestrictedGlobalSwitchedSelberg`, `pascadiQuarterRoughNetBudget_unsplit54_gt_pos`, `vonMangoldt_eq_vaughan_four_terms`, `vonMangoldt_div_log_eq_unifiedTypeI_add_typeII`, `sum_sieveWeight_bilinear_eq_bare_fibers`, `nonPrime_normVonMangoldt_eventually_lt_twinSieveScale`, `multiBox_diagonal_eventually_lt_twinSieveScale`, `typeISlice_eq_image_apIoc`, `abs_sum_unifiedTypeI_oddSieveWeight_le_unweighted_ap`, `card_residueFiber_Ioc_bounds`, `sum_shortModulusFiberSet_mass_le`, `shortModulus_residueFiber_eventually_ge_rpow_and_two`, `abs_vaughanAlpha_le_divisors_card`, `abs_vaughanBeta_le_log`, `tiltedTwoSquareCost_sub_lorentz_eq`, `tiltedTwoSquareCost_outerPrime_coeff_ge`, `divisorExpr_tiltedProbe_global_gain_law`, `tiltedProbe_strictly_amplifies_untitled_saving`, `rationalTilt_gain_table`, `all_untitledOne_divisorExpr34_le_1017_div_1000`, `tiltedWitness79_83_beats_all_untitledOne`, `tupleLcm_eq_tupleProd_of_squarefree`, `totalModulusWellFormed_selbergOrthogonalExpr`, `squarefree_le_card_divisors_mul_totient`, `l1Norm_selbergOrthogonalExpr_le`, `tiltedCrtError_selberg_eventually_lt_sieveScale`, `standardMaynardConstant_ge_symPolyTrial` |
| **Top-Level Twin Prime & Prime-Gap Breakthrough Targets** (`H₁ = 2`, `H₁ ≤ 162`, `H₁ ≤ 158`, `H₁ ≤ 156`, `H₁ ≤ 152`) | **Conditional Reductions** (`TotalModulusWellFormed`, sub-scale `tiltedCrtError = o(N/(log N)^k)`, certified continuous tilted simplex excess `J_prime > I_ord` via `SymPoly{36,35,34}EnergyCert`, proper-prime-power vanishing `o(N/(log N)^2)`, short-modulus Type-II fiber width `hwidth` & mass `hmass`, Type-II diagonal budgets `o(N/(log N)^2)`, and Type-I `1/log n` Abel elimination are proved unconditionally inside; awaits formalization of Selberg/harmonic main-term convergence, prime-in-AP distribution, or unweighted progression Liouville/Chowla saving) | `twinPrimeConjecture_of_concrete_shortModulus_vaughan_fibers`, `boundedPrimeGapAtMost_of_highOrderSimplexProfile`, `boundedPrimeGapAtMost_of_selbergTiltedSimplex`, `boundedPrimeGapAtMost_162_of_certifiedSelbergSimplex36`, `boundedPrimeGapAtMost_158_of_certifiedSelbergSimplex35`, `boundedPrimeGapAtMost_156_of_certifiedSelbergSimplex34` |

## Comparison with Song–Yue (`2612.01611v1`, p. 24) and Glazer (`bounds/158`), plus Universal `{79, 83}` `DivisorExpr` Separation

- **Song & Yue (`hexagon:2612.01611v1`, Section 3.5, Definition 3.30 / Theorem 3.31, p. 24 — Prime-Side Residual Square)**:
  - Subtracts a non-negative prime-weighted residual square $R_{x, k} := \langle A - B^{(k)}, A - B^{(k)} \rangle_x \ge 0$ on the **prime side** ($\langle A, A \rangle_x \ge 2\langle A, B^{(k)} \rangle_x - \langle B^{(k)}, B^{(k)} \rangle_x$, corresponding to our Depth-0 decoupled minorant `DenseDivisibilityMinorantSieve.lean` with $V = 0$), while leaving the **ordinary denominator** $D_x = \langle A, A \rangle_{\mathrm{ord}}$ equal to $F^2$.
- **Glazer (`elliotglazer/astra-6-3-math`, tag `prime-gaps-v2.0.0`, `bounds/158/opening.tex` Eqs. `(1.2)`–`(1.3)` & `probes.tex` — Untitled Level-1 Ordinary Probe)**:
  - Decouples the ordinary denominator via $D_{1,0}(F, R, V) = (F - V R)^2 + (V F)^2$ ($R = F - U$) at $k = 35$, $Y = 0.286600$, $X = 0.262920$, $P_0 = 0.525858 < 6/11$, and pair-probe cap $\rho_{\mathrm{pair}} = 0.186$. Because $(u, w) = (1, 0)$ places the zero-loss tangency ray at $R = 0$ (where $V$ saves nothing), it incurs a universal $\frac{1}{2} F^2$ deadweight floor on the outer-shell complement $U = 0$ (`half_mul_sq_le_levelOne_at_null`).
- **Pythagorean Tilted Hyperbolic Two-Square Sieve & Exact `DivisorExpr` Separation Across Minimal Admissible Primes `{79, 83}` (`TiltedHyperbolicProbeSieve.lean`, `DivisorExprModulusBridge.lean`, `MinimalModulusSeparation79_83.lean`, `FullAdmissibleModulusSeparation34.lean`)**:
  - Rotating $(1, 0)$ to any unit-circle pair $(u, w)$ ($u^2 + w^2 = 1$) gives the exact degree-1 two-square identity
    $$\bigl((F - u V R)^2 + (V F - w V R)^2\bigr) - (F^2 - R^2) = (R - u V F)^2 + (V R - w V F)^2 \ge 0,$$
    which keeps **total modulus $\le L_F \cdot L_V$** (degree 1 in $V$), breaks the $\frac{1}{2} F^2$ outer-shell floor down to $\frac{1 - w}{2} F^2 \to 0$ (`tiltedTwoSquareCost_null_min_eq`), and increases ordinary saving whenever $\langle V F, V R \rangle_{\mathrm{ord}} > 0$ (`tiltedSaving_gt_untitled_at_rational_tilt`).
  - For `narrowTuple34Vec` ($k = 34$, diameter $156$), all primes $p \le 73$ collapse mod-$p$ shifts (`wheel73`), while **$p = 79$ is the minimal prime making all 34 shifts distinct modulo $p$** (`shifts34_mod_distinct_of_prime_ge_79`, single-band `1 - S_79` baseline ratio $79 / 78 \approx 1.012821$, `singleBand79_primeScore_and_ordinaryForm`).
  - Across **every** `DivisorExpr 34` triple `(EF, EU, EV)` with positive divisors coprime to `wheel73`, `Squarefree EF.combinedModulus`, `EU.combinedModulus ≤ 79`, `EV.combinedModulus ≤ 83`, and `EF.combinedModulus ≤ 6557 = 79 × 83` (covering both divisors of `6557` and single primes $89 \le q \le 6557$), the untitled Level-1 ($w = 0$) ratio is universally bounded by `1017 / 1000 = 1.017` (`all_untitledOne_divisorExpr34_le_1017_div_1000`, numerical supremum $\approx 1.016769$), whereas our concrete Pythagorean tilted witness `(u, w) = (3/5, -4/5)` achieves `17146555000 / 16759721823 ≈ 1.023081 > 1023 / 1000` (`tiltedWitness79_83_beats_all_untitledOne`). (Within the auxiliary `{157, 163}` four-state band model where `U'` depends on the `157` band state, `TiltedHyperbolicProbeSieve.lean` likewise proves Depth-0 $\le 46703575/46399392 \approx 1.006556$, untitled Level-1 $\le 1.0088$, and tilted witness $> 1.0118$.)

## Module Architecture & Proved Theorems

1. **`Defs.lean` — Canonical Prime-Gap, Twin-Prime, and $\mathrm{DHL}[k, j]$ Equivalences**
   - Defines `nthPrime`, `primeGap`, `BoundedPrimeGapAtMost m B` ($H_m \le B$), `TwinPrimeConjecture`, `IsAdmissibleTuple`, and `DHL k j`, with kernel-verified narrowest admissible tuples at $k \in \{2, 3, 33, 34, 35, 36\}$ (`boundedPrimeGapAtMost_162_of_dhl36`, `boundedPrimeGapAtMost_158_of_dhl35`, `boundedPrimeGapAtMost_156_of_dhl34`, `boundedPrimeGapAtMost_152_of_dhl33`).

2. **`LiouvilleParityBridge.lean` — One-Third Roughness Liouville Identities & Signed Bilinear Escape**
   - Exact $z$-rough multiplicity bounds (`pow_bigOmega_le_of_isRough`, `natPrime_of_isRough_lt_sq`) and Liouville parity identities (`gpy_sum_eq_liouville_sum_on_cubeRough`, `four_mul_primeIndicator_pair_eq_liouville_correlation`).

3. **`SignedPrimePowerBounds.lean` — Proper-Prime-Power Collision Bounds & Non-Negative Envelope Signed Splits**
   - Unconditional proper-prime-power collision bound (`nonPrimePairCollisionSum_le`) and bounded-envelope signed split criterion (`exists_prime_pair_of_nonneg_envelope_signed_split`).

4. **`BuchstabCollarIdentity.lean` — Type-I Obstruction, Critical Semiprime Collar & Parity Equilibrium**
   - Exact $z$-rough Buchstab semiprime partition (`primeIndicator_add_criticalCollar_eq_one_of_isRough`) and closed-form logarithmic collar equilibrium (`collarAntideriv_half_sub_eq`).

5. **`SelbergCollarBridge.lean` — Duplicate-Free Ordered Semiprime Slices & $q$-Dependent Cutoff Selberg Bounds**
   - Ordered semiprime bijection (`twinCriticalCollarFinset_card_eq_sum_orderedSlices`) and $q$-dependent 2-form Selberg bound (`twinCriticalCollarFinset_card_le_qDependentSelberg`) with $O(N / (\log N)^3)$ cumulative error.

6. **`CriticalCollarParityElimination.lean` — Exact 3-Way Partition & Macroscopic Hardy–Littlewood Scale**
   - Exact 3-way partition (`siftedTwinCandidates_card_eq_twins_add_medium_add_orderedCollar`) and macroscopic sub-factor-2 collar reduction (`twinPrimeConjecture_of_subFactorTwo_collar`).

7. **`QuarterRoughLiouvilleReduction.lean` — One-Quarter Roughness ($z^4$) Macroscopic Liouville–Triprime Reduction**
   - Exact $z^4$-rough identity $2|\mathcal{T}| = |\mathcal{S}| - 2|\mathcal{S}_{\Omega=3}| - \sum_{p \in \mathcal{S}} \lambda(p + 2)$ (`two_mul_twinPrimes_eq_sifted_sub_two_triprimes_sub_liouville`).

8. **`TriprimeSwitchingBounds.lean` — Ordered Triprime Bijection, Fiberwise & Unrestricted Global Chen-Switched Selberg Bounds**
   - Ordered triprime bijection (`siftedTriprimeShifts_card_eq_sum_orderedTriprimeSlices`), fiberwise switched Selberg bound (`siftedTriprimeShifts_card_le_sum_switchedTwoFormSelberg`), and unrestricted-$z_0$ global switched Selberg bound (`siftedTriprimeShifts_card_le_unrestrictedGlobalSwitchedSelberg`).

9. **`PascadiQuarterRoughBudget.lean` — Pascadi Well-Factorable Budget, Simpson Unsplit-`0.54` Positivity & Connected Bilinear Bridge**
   - Verifies Pascadi's (`arXiv:2505.00653`) well-factorable support slack, tightens $I_3(27/100) \le 835/10000$ via Simpson's fourth-order rational logarithm bound (`pascadiQuarterRoughNetBudget_unsplit54_gt_pos`: net margin $> +13/1000$ even at $\theta_{\mathrm{switch}} = 54/100$), and connects global switched Selberg and off-diagonal dispersion (`twinPrimeConjecture_of_connected_switchedSelberg_and_offDiagBilinear`).

10. **`BilinearSpectralCancellation.lean` — Linnik Bilinear Dispersion & `ZMod M` Spectral Cancellation**
    - Unconditional Cauchy–Schwarz Type-II off-diagonal 2-point affine Liouville reduction (`abs_bilinearShiftedLiouville_lt_of_offDiagonal_saving`) and scale-exact `ZMod M` DFT major/minor-arc bound (`norm_zmodShiftedCorrelation_sub_majorArc_le`).

11. **`DenseDivisibilityMinorantSieve.lean` — $r$-Fold Dense Divisibility, Two-Root LCM Transfer & Fixed-Wheel Minorant Recovery**
    - Unconditional recursive $r$-fold dense divisibility (`isDenselyDivisible_lcm_of_complementary_tails`), pointwise quadratic minorant recovery (`minorant_residual_square_recovery_ge`), and fixed-wheel prime-blind reduction (`boundedPrimeGapAtMost_of_primeBlind_recovered_minorant`).

12. **`PrimeBlindDivisorSieve.lean` — Prime-Blind Divisor-Summed Sieve Weights, Unit-CRT Prime Density & Unconditional CRT Evaluation**
    - Exact prime erasure (`tupleDivisorSum_eq_erasedDivisorSum_of_prime`), ordinary CRT bilinear evaluation (`abs_sum_wheelWindow_mul_tupleDivisorSum_sub_ordinaryBilinearForm_le`), unit-coprime CRT prime density (`unitCrtResidues`, `primeErasedDensity`), and automatic unit coprimality above tuple diameter (`unitCrtResidues_eq_crtResidues_of_admissible_gt_diam`).

13. **`LorentzProbedOneHitSieve.lean` — Decoupled One-Hit Criterion, Five-Variable Trade-Off Ceiling & Recursive Lorentz SOS Hierarchy**
    - Signed decoupled one-hit criterion (`exists_two_primes_of_decoupled_oneHit_excess`), exact 2-square and 5-variable 3-square `1/2`-deadweight ceilings (`half_mul_sq_le_levelOne_at_null`, `half_mul_sq_le_probedThreeSquare_of_nonneg_signedHit`), recursive `ProbeTree` $2^{-m} F^2$ null-cost elimination (`lorentzTreeCost_singleProbe_null_eq`), and fixed-wheel prime-gap reductions.

14. **`DivisorAlgebraCRT.lean` — Multiplicative `tupleDivisorSum` Algebra, `TotalModulusWellFormed` & Unconditional Degree-6 Depth-2 CRT Evaluation**
    - Exact ring closure of `tupleDivisorSum` under constants, linear combinations, and coordinatewise-LCM products, dimension-free total-modulus tracking (`TotalModulusWellFormed`), and explicit Depth-2 CRT evaluation (`abs_sum_wheelWindow_depthTwoLorentz_sub_main_le`).

15. **`ConcreteLorentzTrial34.lean` — Concrete Fixed-Wheel `(210, 167)` Trial Weights & Unconditional Finite-$N$ Separation at $k = 34$ ($H_1 \le 156$)**
    - Proves `concreteTrial34_depthTwo_lt_any_depthOne`: for every $N \ge 11048016$ and **every** oracle function `V_any : ℕ → ℝ`, the finite Depth-2 divisor sum over `wheelWindow 210 167 N` is strictly smaller than the finite Depth-1 cost of `V_any`.

16. **`OffDiagonalLiouvilleCancellation.lean` — Complete Multiplicativity, Off-Diagonal Affine Linearization & Zero-Dilution-Loss Progression DFT Bounds**
    - Eliminates the two-slope affine obstruction in $\sum_{v \in V} \lambda(u_1 v + h)\lambda(u_2 v + h)$ identically via progression reindexing (`sum_offDiag_affine_liouville_eq_progression_shift`) and proves zero-dilution-loss `ZMod (d * Q)` dual-fiber DFT bounds (`norm_zmodDualFiberShiftedCorrelation_sub_majorArc_le`).

17. **`MultiBandProductCRT.lean` — Arbitrary-Length Multi-Band Product CRT Isomorphism & 4-Band Pair-Correlated Separation at $k = 34$ ($H_1 \le 156$)**
    - Evaluates arbitrary-length multi-band divisor products (`abs_sum_wheelWindow_multiBandLinearProd_sub_le`) and arbitrary-depth inclusion-exclusion Lorentz probes (`abs_sum_wheelWindow_multiBandLorentzDepth_sub_le`), achieving a 28.50% ordinary cost reduction at $k = 34$ (`fourBandTrial34_depthTwo_lt_any_depthOne`).

18. **`TiltedHyperbolicProbeSieve.lean` — Pythagorean Tilted Hyperbolic Two-Square Sieve & `{157, 163}` Four-State Band Separation**
    - Proves the unit-circle tilted two-square identity (`tiltedTwoSquareCost_sub_lorentz_eq`), `(1 - w)/2` null-floor reduction at degree 1 in `V` (`tiltedTwoSquareCost_null_min_eq`), unconditional `wheelWindow` CRT evaluation (`abs_sum_wheelWindow_tiltedTwoSquare_sub_main_le`), and universal separation within the `{157, 163}` four-state band model (`twoBand34_tiltedOne_witness_beats_all_untitledOne_and_depthZero`).

19. **`GrowingMultiBandScaleBridge.lean` — Growing Multi-Band Mertens Scale Matching & `N`-Dependent Probed Sieve Reductions (`H₁ ≤ 162, 158, 156`)**
    - Proves exact factor-by-factor Mertens $(p - k)$ cancellation (`bandPrimeErasedFactor_eq_ordinary_mul_mertens`, `selbergScaleMatching_identity`), positive-correlation saving boost (`tiltedSaving_gt_untitled_at_rational_tilt`), and fixed-wheel (`W = 210`) growing tilted-probe reductions for $H_1 \le 162, 158, 156$.

20. **`SiftedBilinearLiouvilleBridge.lean` — Sifted Multi-Box Type-II Bilinear Dispersion & `N`-Dependent Progression Chowla Reduction**
    - Proves pure Type-II sifted factorization of composite quarter-rough integers (`exists_typeII_factorization_of_quarterRough_not_prime`) and multi-box dispersion bounds (`abs_sum_multiBox_bilinearShiftedLiouville_le_of_linearized_progression`).

21. **`DivisorExprModulusBridge.lean` — Exact Correspondence Between `DivisorExpr` Bilinear Forms and Finite Squarefree CRT Residue Averages**
    - Defines `DivisorExpr.combinedModulus := E.supp.lcm tupleLcm` and proves unconditionally (with no symmetry assumptions) that `W * ordinaryBilinearForm`, `W * tiltedOrdinaryForm`, `primeErasedBilinearForm`, and `primeErasedScoreForm` equal exact finite residue averages modulo any squarefree `M ≥ 1` coprime to `W` (`mul_tiltedOrdinaryForm_eq_mod_avg`, `primeErasedScoreForm_eq_unitMod_avg`).

22. **`MinimalModulusSeparation79_83.lean` — Primorial `wheel73`, Minimal Distinct-Shift Prime `p = 79`, and Exact CRT Product Sum Decomposition**
    - Certifies admissibility of `narrowTuple34Vec` modulo `wheel73 = ∏_{p ≤ 73} p` (`admissible_wheel73_narrowTuple34Vec`), classifies all squarefree `wheel73`-coprime moduli $\le 6557$ (`dvd_6557_or_prime_ge_89_of_squarefree_coprime_wheel73_le_6557`), proves shift injectivity modulo every prime $q \ge 79$ (`shifts34_mod_distinct_of_prime_ge_79`), and evaluates the `1 - S_79` baseline (`45 / 79` ordinary, `45 / 78` prime, ratio `79 / 78`, `singleBand79_primeScore_and_ordinaryForm`).

23. **`FullAdmissibleModulusSeparation34.lean` — Universal Dominance of Tilted `{79, 83}` Witness Over ALL Untitled `DivisorExpr 34` (`L_U ≤ 79, L_V ≤ 83, L_F ≤ 6557`)**
    - Proves `all_untitledOne_divisorExpr34_le_1017_div_1000` across all `6557` CRT states (`Case A`) and all single-prime outer moduli $89 \le q \le 6557$ (`Case B`), and proves `tiltedWitness79_83_beats_all_untitledOne` (`ratio = 17146555000 / 16759721823 > 1023 / 1000 > 1017 / 1000`).

24. **`SimplexTruncatedProbedSieve.lean` — Concrete `N`-Dependent Simplex-Truncated Möbius Profile Family & Unconditional Sub-Scale `tiltedCrtError`**
    - Constructs `simplexMobiusExpr` on `simplexDivisorSupport k W R` (`∏_i d_i ≤ R`, squarefree, coprime to `W`, so per-tuple `tupleLcm d = tupleProd d ≤ R` satisfies `DivisorExpr.TotalModulusWellFormed`, as distinct from the support-wide LCM `DivisorExpr.combinedModulus = supp.lcm tupleLcm`) with explicit symmetric polynomial outer/inner profiles (`concretePolySimplexProfile`) and physical 1-body + 2-body truncated-Möbius probes (`physicalProbeProfile`).
    - Proves `tupleLcm_eq_tupleProd_of_squarefree`, `totalModulusWellFormed_simplexMobiusExpr`, Dirichlet hyperbola cardinality `#simplexDivisorSupport k W R ≤ R (1 + log R)^k` (`card_simplexDivisorSupport_le`), and unconditional sub-scale CRT error `tiltedCrtError < ε * (N / (log N)^k)` whenever `2(Y + ρ_V) < 1` (`tiltedCrtError_simplex_eventually_lt_sieveScale`).

25. **`VaughanBilinearLiouvilleBridge.lean` — Exact Vaughan Identity, Odd-Modulus Multiplicative Sifting & Unconditional Diagonal Budget Vanishing**
    - Formalizes Vaughan's exact four-term identity in `ArithmeticFunction ℝ` (`vonMangoldt_eq_vaughan_four_terms`, `vaughanTypeII_apply_eq_strict_box`), exact zero-error odd-modulus sifting factorization of `e ∣ u * v + 2` into $\varphi(e)$ bare `bilinearCorrelation` fibers of `λ(u * v + 2)` (`sum_sieveWeight_bilinear_eq_bare_fibers`), and explicit Cauchy–Schwarz diagonal floor & sub-scale diagonal vanishing (`one_div_sqrt_card_le_savingFactor`, `multiBox_diagonal_eventually_lt_twinSieveScale`), discharging the diagonal budget unconditionally inside `twinPrimeConjecture_of_vaughan_offDiag_progression_liouville`.

26. **`VaughanSiftedDecomposition.lean` — Full Sifted `Λ(n) / log n` Vaughan Decomposition & Unconditional Proper-Prime-Power Discharge**
    - Proves the exact prime identity `sum_siftedTwinCandidates_liouville_eq_normVonMangoldt_sub_primePowers` and bounds the proper-prime-power remainder unconditionally by $\lfloor\sqrt{N}\rfloor \cdot \lfloor\log_2 N\rfloor = o(\mathrm{twinSieveScale}\ C_2\ N)$ (`abs_sum_nonPrime_normVonMangoldt_liouville_le`, `nonPrime_normVonMangoldt_eventually_lt_twinSieveScale`).
    - Merges both Vaughan Type-I convolutions into a single divisor sum over $1 \le d \le U_0 V_0$ (`vonMangoldt_div_log_eq_unifiedTypeI_add_typeII`), eliminates all non-coprime `(d, e)` slices (`typeISlice_eq_empty_of_not_coprime`), factors $\lambda(n + 2) = \lambda(e)\,\lambda((n + 2)/e)$ (`sum_unifiedTypeI_oddSieveWeight_eq_coprime_slices`), proves fine-box $1 / \log(u v)$ multiplicative decoupling (`abs_inv_log_mul_sub_inv_log_box_le`), and discharges both proper prime powers and Type-II diagonal budgets unconditionally inside `twinPrimeConjecture_of_decomposed_vaughan_progression_liouville`.

27. **`ExactTiltedProbeGainLaw.lean` — Closed-Form Global Variational Gain Law $\frac{2}{1 + \sqrt{1 - \rho^2}} = 1 + (w^*)^2$ for Tilted Divisor Probes**
    - Proves exact `DivisorExpr` quadratic ordinary saving (`ordinarySqForm_sub_tiltedOrdinaryForm_scale_eq`), unconditional ordinary Cauchy–Schwarz $2 |a_{FR}| \le a_{FF} + a_{RR}$ (`ordinaryProbe_cauchy_schwarz`), and the exact closed-form global supremum & attained maximizer across all $(u, w) \in S^1$ and $s \in \mathbb{R}$ (`divisorExpr_tiltedProbe_global_gain_law`, `tiltedProbe_strictly_amplifies_untitled_saving`, `rationalTilt_gain_table`: $+36\%$ gain $34/25$ at $(4/5, 3/5)$, $+64\%$ gain $41/25$ at $(3/5, 4/5)$) at zero extra probe modulus, plus subcritical-to-supercritical breakthrough transfer (`boundedPrimeGapAtMost_156_of_tiltedAmplifiedSimplex34`).

28. **`TypeIProgressionAbelBridge.lean` — Type-I CRT Arithmetic-Progression Bijection & Sharp Factor-`1` Monotone Abel Summation**
    - Proves zero-loss monotone non-negative Abel partial summation (`abs_sum_range_antitone_mul_le`, `abs_sum_subset_Ioc_antitone_mul_le`), exact order-preserving CRT bijection `typeISlice D N d e = (apIoc ((D+2)/e) ((N+2)/e) d (typeIResidue d e)).image (e * · - 2)` (`typeISlice_eq_image_apIoc`, `sum_typeISlice_eq_sum_apIoc`), and unconditional elimination of `1 / log n` reducing all Type-I Vaughan slices to pure unweighted single-variable Liouville partial sums in arithmetic progressions (`abs_sum_typeISlice_weighted_liouville_le_unweighted_ap`, `abs_sum_unifiedTypeI_oddSieveWeight_le_unweighted_ap`).


29. **`SelbergOrthogonalSimplexProfile.lean` — High-Order Boundary-Vanishing (`m ≥ k`) & Exact Finite Selberg Orthogonalization**
    - Proves the universal outer-shell quadratic tilt floor `tiltedTwoSquareCost u w F F V ≥ ((1 - w)/2) * F^2` (`tiltedTwoSquareCost_outerPrime_coeff_ge`) and single-coordinate dyadic boundary slack `≥ log(1/c) / (Y log N)` (`boundarySlack_outerSingleCoordTuple_ge`), explaining why degree-`1` boundary vanishing produces outer single-prime variance `≍ (log N)^{-3}` when `X < Y` and `ρ_V < Y`.
    - Upgrades polynomial profiles to order-`m` boundary vanishing `(1 - s₁ / θ)^m` (`m ≥ k`, `highOrderPolySimplexProfile`, `boundedPrimeGapAtMost_of_highOrderSimplexProfile`), and constructs the exact finite Selberg orthogonalization `selbergOrthogonalExpr W R N F_test`, proving `m ≤ τ(m) * φ(m)` on squarefree integers (`squarefree_le_card_divisors_mul_totient`), `2k`-dimensional Dirichlet hyperbola divisor multiplicity `≤ R (1 + log R)^{2k}` (`sum_prod_divisors_card_hyperbolicBox_le`), `l1Norm ≤ M_F * R * (1 + log R)^{3k}` (`l1Norm_selbergOrthogonalExpr_le`), and unconditional `tiltedCrtError = o(N / (log N)^k)` (`tiltedCrtError_selberg_eventually_lt_sieveScale`, `boundedPrimeGapAtMost_of_selbergTiltedSimplex`).

30. **`ContinuousTiltedSimplexFunctional.lean` (+ `certificates/twin-prime-parity-barrier/`) — Continuous Tilted Probed Simplex Functional & Certified Rational Excess (`k = 36, 35, 34`)**
    - Connects `selbergOrthogonalExpr` and `tiltedGainFactor` directly to `TruthMines.TwinPrimeActiveTubeBounds.Defs` and `TruthMines.MaynardMultiBodySieve.MultiBodyCorrelations` via the coordinate-symmetric polynomial simplex trial family `symPolyTrial` and dilated indicator lift `dilatedClampTrial` (`standardMaynardConstant_ge_symPolyTrial`, `simplexEnergy_dilatedClampTrial_eq`, `abs_dilatedClampTrial_le`).
    - Certifies explicit 19-term integer-numerator witnesses (`coeff_den = 10^8`) in dual zero-float Python `Fraction` and C++20 `BigInt` verifiers (`SymPoly36EnergyCert`: $M_{36} > 343/100$; `SymPoly35EnergyCert`: $M_{35} > 342/100$; `SymPoly34EnergyCert`: $M_{34} > 340/100$), proving subcritical untitled ($w = 0$) deficit and strictly positive continuous tilted excess (`continuousTiltedExcess_{36,35,34}_pos`) at Bombieri–Vinogradov & sub-scale-CRT rational exponents $X = Y = \rho_V = 249 / 1000$ ($X + Y = 498 / 1000 < 1 / 2$, $2(Y + \rho_V) = 996 / 1000 < 1$) and Pythagorean tilt $(4/5, 3/5)$ ($\rho = 15/17$, gain $34/25$), instantiating `boundedPrimeGapAtMost_{162,158,156}_of_certifiedSelbergSimplex{36,35,34}`.

31. **`ConcreteVaughanFiberBoxes.lean` — Concrete Short-Modulus Vaughan Type-II Residue Fibers & Unconditional Width/Mass Discharge**
    - Proves sharp unconditional `ℕ` residue-fiber cardinality bounds `(B - A) / e ≤ (residueFiber (Finset.Ioc A B) e r).card ≤ (B - A) / e + 1` (`card_residueFiber_Ioc_bounds`), pairwise residue-class disjointness (`sum_unitResiduesMod_card_residueFiber_le`), and short-modulus total fiber-product mass `≤ 2 |U| |V| (1 + log E₀)` for `E₀ ≤ |V|` (`sum_shortOddModuli_fiberProduct_Ioc_le`, `sum_shortModulusFiberSet_mass_le`).
    - Proves unconditional coefficient bounds `|vaughanAlpha V₀ u| ≤ τ(u)` and `|vaughanBeta U₀ v| ≤ log v`, proves `N^{(θ_U - θ_E)/2} ≤ |U_{e, r}|` and `2 ≤ |U_{e, r}|` whenever `0 ≤ θ_E < θ_U` (`shortModulus_residueFiber_eventually_ge_rpow_and_two`), and discharges `hmass`, `hwidth`, `2 ≤ |P_U|`, `1 ≤ |P_V|`, proper prime powers, and Type-II diagonal budgets unconditionally inside `twinPrimeConjecture_of_concrete_shortModulus_vaughan_fibers`.
