# Twin Prime Conjecture, Prime $k$-Tuples, and Parity-Barrier Mechanisms

## Overview

This directory serves as the dedicated flagship campaign workspace targeting the **Twin Prime Conjecture** ($H_1 = 2$), the **Dickson–Hardy–Littlewood Prime $k$-Tuples Conjecture** ($\mathrm{DHL}[k, j]$), and **parity-barrier-breaking mechanisms** for unconditional prime-gap bounds beyond both the classical Polymath8b benchmark ($H_1 \le 246$) and the December 2026 external preprint frontier ($H_1 \le 176$, `arXiv:2612.03693`; $H_1 \le 168$, `hexagon:2612.01611v1` and conditional Lean `Clrs17/PrimeGaps168`; $H_1 \le 158$, `elliotglazer/prime-gaps` `bounds/158`, 146-page paper/C++ release without Lean formalization).

All 13 Lean 4 modules in this directory compile with zero `sorry`, zero `native_decide`, zero warnings, and only standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope Classification: Proved Unconditional Theorems vs. Conditional Analytic Reductions

| Category | Status in Lean 4 | Representative Verified Declarations |
| :--- | :--- | :--- |
| **Exact Combinatorial, Algebraic & Analytic Identities / Bounds** | **Unconditional** (no external hypotheses) | `siftedTwinCandidates_card_eq_twins_add_medium_add_orderedCollar`, `twinCriticalCollarFinset_card_le_qDependentSelberg`, `siftedTriprimeShifts_card_le_globalSwitchedSelberg`, `pascadiQuarterRoughNetBudget_eps_gt_pos`, `bilinearShiftedLiouville_sq_le_of_bounded_weights`, `norm_zmodShiftedCorrelation_sub_majorArc_le`, `isDenselyDivisible_lcm_of_complementary_tails`, `minorant_residual_square_recovery_ge`, `tupleDivisorSum_eq_erasedDivisorSum_of_prime`, `abs_sum_wheelWindow_mul_tupleDivisorSum_sub_ordinaryBilinearForm_le`, `lorentzTreeCost_sub_signedHit_eq`, `half_mul_sq_le_levelOne_at_null`, `lorentzTreeCost_singleProbe_null_eq`, `depthTwo_strictly_separates_all_levelOne_probes` |
| **Top-Level Twin Prime & Prime-Gap Breakthrough Targets** (`H₁ = 2`, `H₁ ≤ 156`, `H₁ ≤ 152`) | **Conditional Reductions** (awaiting formalization of the underlying prime-distribution / bilinear off-diagonal input) | `twinPrimeConjecture_of_subFactorTwo_collar`, `twinPrimeConjecture_of_normalized_pascadi_triprime_liouville`, `twinPrimeConjecture_of_macroScale_bilinear_quarterRough`, `boundedPrimeGapAtMost_of_primeBlind_lorentzOneHit`, `boundedPrimeGapAtMost_156_of_primeBlind_lorentz34` |

## Module Architecture & Proved Theorems

1. **`Defs.lean` — Canonical Prime-Gap, Twin-Prime, and $\mathrm{DHL}[k, j]$ Equivalences**
   - Defines `nthPrime`, `primeGap`, `BoundedPrimeGapAtMost m B` ($H_m \le B$), `TwinPrimeConjecture` (definitionally identical to `TruthMines.TwinPrimeActiveTubeBounds.TwinPrimeConjecture`), `IsAdmissibleTuple`, and `DHL k j`.
   - **`boundedPrimeGapAtMost_one_two_iff_twinPrimeConjecture`** & **`boundedPrimeGapAtMost_of_dhl`** (Polymath8b §3 transfer), plus kernel-verified admissibility for explicit narrowest tuples matching OEIS A008407 optimal diameters at $k \in \{2, 3, 33, 34, 35, 36\}$ (`boundedPrimeGapAtMost_162_of_dhl36`, `boundedPrimeGapAtMost_158_of_dhl35`, `boundedPrimeGapAtMost_156_of_dhl34`, `boundedPrimeGapAtMost_152_of_dhl33`).

2. **`LiouvilleParityBridge.lean` — One-Third Roughness Liouville Identities & Signed Bilinear Escape**
   - **`pow_bigOmega_le_of_isRough` & `natPrime_of_isRough_lt_sq`**: Exact multiplicity bound $z^{\Omega(m)} \le m$ on $z$-rough integers and automatic primality below $z^2$.
   - **`two_mul_primeIndicator_eq_one_sub_liouville`, `gpy_sum_eq_liouville_sum_on_cubeRough`, `four_mul_primeIndicator_pair_eq_liouville_correlation`, & `exists_prime_pair_of_signed_vonMangoldt`**.

3. **`SignedPrimePowerBounds.lean` — Proper-Prime-Power Collision Bounds & Non-Negative Envelope Signed Splits**
   - **`properPrimePowersUpTo_card_le` & `nonPrimePairCollisionSum_le`**: Unconditionally bounds proper-prime-power collisions on $[0, N]$ by $2 B \lfloor\sqrt{M}\rfloor \lfloor\log_2 M\rfloor (\log M)^2$.
   - **`exists_prime_pair_of_nonneg_envelope_signed_split`**: Decomposing a bounded non-negative target envelope $0 \le w(n) \le B_0$ into $w(n) = w_{\mathrm{struct}}(n) - w_{\mathrm{osc}}(n)$ pays **only** the $B_0$ proper-prime-power collision penalty independent of $\|w_{\mathrm{struct}}\|_\infty$.

4. **`BuchstabCollarIdentity.lean` — Type-I Obstruction, Critical Semiprime Collar & Parity Equilibrium**
   - **`shortDivisorSum_eq_at_one_of_isRough`**, **`primeIndicator_add_criticalCollar_eq_one_of_isRough`**, and **`hasDerivAt_collarAntideriv` / `collarAntideriv_half_sub_eq`**.

5. **`SelbergCollarBridge.lean` — Duplicate-Free Ordered Semiprime Slices & $q$-Dependent Cutoff Selberg Bounds**
   - **`eq_and_eq_of_ordered_prime_mul_eq` & `twinCriticalCollarFinset_card_eq_sum_orderedSlices`**: Exact duplicate-free ordered ($q \le k$) semiprime slice bijection.
   - **`orderedCollarTwinSliceFinset_card_le_shiftedOneFormSelberg`, `orderedCollarTwinSliceFinset_card_le_shiftedTwoFormSelberg`, & `twinCriticalCollarFinset_card_le_qDependentSelberg`**: Explicit $q$-dependent cutoff schedule `collarSliceCutoff Z q = max 1 ⌊Z / √q⌋₊` bounding cumulative 2-form error across all $q \in \texttt{collarPrimeRange}\ D\ N$ in closed form as $O(N / (\log N)^3) = o(N / (\log N)^2)$ at $Z = \lfloor\sqrt{N} / (\log N)^4\rfloor_+$.

6. **`CriticalCollarParityElimination.lean` — Exact 3-Way Partition & Macroscopic Hardy–Littlewood Scale**
   - **`siftedTwinCandidates_card_eq_twins_add_medium_add_orderedCollar`**: Exact 3-way disjoint cardinality partition on $(D, N]$.
   - **`eventually_add_two_lt_floor_rpow_add_one_cube`, `tendsto_twinSieveScale_atTop`, `eventually_macroScale_twinPrimes_card_ge`, `frequently_macroScale_twinPrimes_card_ge`, & `twinPrimeConjecture_of_subFactorTwo_collar`**: Fixes macroscopic parameters $\alpha \in (1/3, 1/2)$, $\beta \in (0, \alpha]$, $\eta > 0$, $C_2 > 0$ upfront on $(\lfloor N^\alpha \rfloor_+, N]$ against `twinSieveScale C₂ N = 2 C₂ N / (log N)^2`.

7. **`QuarterRoughLiouvilleReduction.lean` — One-Quarter Roughness ($z^4$) Macroscopic Liouville–Triprime Reduction**
   - **`quarterRough_partition_of_unity`, `two_mul_primeIndicator_add_two_mul_triprime_eq_one_sub_liouville`, & `two_mul_twinPrimes_eq_sifted_sub_two_triprimes_sub_liouville`**: Exact identity $2|\mathcal{T}| = |\mathcal{S}| - 2|\mathcal{S}_{\Omega=3}| - \sum_{p \in \mathcal{S}} \lambda(p + 2)$ for $N + 2 < z^4$.
   - **`eventually_add_two_lt_floor_rpow_pow_four` & `twinPrimeConjecture_of_macroScale_quarterRough_liouville`**: Conditional macroscopic reduction at fixed $\beta > 1/4$.

8. **`TriprimeSwitchingBounds.lean` — Ordered Triprime Bijection, Fiberwise & Global Chen-Switched Selberg Bounds**
   - **`eq_of_ordered_triprime_mul_eq` & `siftedTriprimeShifts_card_eq_sum_orderedTriprimeSlices`**: Unique factorization of ordered triprimes $z \le q_1 \le q_2 \le q_3$ and exact duplicate-free decomposition.
   - **`orderedTriprimeSliceFinset_card_le_switchedOneFormSelberg` & `siftedTriprimeShifts_card_le_sum_switchedTwoFormSelberg`**: Fiberwise per-$(q_1, q_2)$ Selberg upper bounds.
   - **`siftedTriprimeShifts_card_le_globalSwitchedSelberg`**: Global Chen-switched Selberg progression interchange across `orderedTriprimeTriples z D N` (`z₀ ≤ D`), expanding a global upper-bound sieve weight on $n = q_1 q_2 q_3 - 2$ into bilinear progression counts modulo $\mathrm{lcm}(d_1, d_2) \le z_0^2$ without short-fiber cutoff loss.

9. **`PascadiQuarterRoughBudget.lean` — Pascadi $\varepsilon$-Retreated Well-Factorable Budget & Normalized Bridge**
   - **`two_mul_le_pascadiWellExp` & `two_mul_le_pascadiWellExp_sub_eps`**: Unconditionally proves $2 t \le \vartheta(t) - \varepsilon$ across $t \le 27/100$ for all $\varepsilon \le 11/200$, verifying Pascadi's Theorem 5.4 $\varepsilon$-retreated support slack (`arXiv:2505.00653`) for fixed shift $a = -2$.
   - **`pascadiBuchstabDensity_27_100_ge`, `triprimeUpperDiff_27_100_le`, `pascadiQuarterRoughNetBudget_gt_pos`, & `pascadiQuarterRoughNetBudget_eps_gt_pos`**: Proves unconditionally that even after subtracting $4\varepsilon$ discretization/level-retreat loss and retreating the switched triprime level to $\theta_{\mathrm{switch}} - \varepsilon$, the net budget at $\beta = 27/100$ exceeds $1/200 > 0$ for all $\theta_{\mathrm{switch}} \ge 4/7$ and $\varepsilon \le 1/500$.
   - **`twinPrimeConjecture_of_normalized_pascadi_triprime_liouville`**: Conditional macroscopic reduction comparing candidate count, switched triprime count, discretization/switching remainders, and shifted Liouville sum on the same `twinSieveScale C₂ N` normalization.

10. **`BilinearSpectralCancellation.lean` — Linnik Bilinear Dispersion & `ZMod M` Spectral Cancellation**
    - **`bilinearCorrelation_sq_le_diagonal_add_offDiagonal`, `bilinearShiftedLiouville_sq_le_of_bounded_weights`, & `abs_bilinearShiftedLiouville_lt_of_offDiagonal_saving`**: Unconditional Cauchy–Schwarz Type-II dispersion separating diagonal and off-diagonal 2-point affine Liouville correlations.
    - **`exists_twinPrime_inWindow_of_bilinear_quarterRough_dispersion` & `twinPrimeConjecture_of_macroScale_bilinear_quarterRough`**: Conditional bridges calibrating the post-dispersion remainder explicitly against `twinSieveScale C₂ N`.
    - **`sum_zmodExp_eq`, `zmodShiftedCorrelation_eq_dft`, `sum_normSq_zmodDFT_eq`, & `norm_zmodShiftedCorrelation_sub_majorArc_le`**: Unconditional `ZMod M` additive-character orthogonality, DFT shift-correlation identity, Parseval identity, and major/minor-arc spectral bound.

11. **`DenseDivisibilityMinorantSieve.lean` — $r$-Fold Dense Divisibility, Two-Root LCM Transfer & Minorant Residual-Square Recovery**
    - **`isDenselyDivisible_mul_of_le`, `isDenselyDivisible_mul_of_pow_le`, `isDenselyDivisible_of_prime_pow_le_prefixProd`, `isDenselyDivisible_mul_smooth`, & `isDenselyDivisible_lcm_of_complementary_tails`**: Unconditional recursive $r$-fold $Y$-dense divisibility hierarchy $\mathcal{D}^{(r)}(Y)$ and two-root LCM transfer without assuming $\gcd(D, E) = 1$.
    - **`minorant_residual_square_recovery_ge`, `exists_two_primes_of_recovered_minorant_score`, & `boundedPrimeGapAtMost_of_primeBlind_recovered_minorant`**: Unconditional pointwise quadratic recovery inequality from $\sum P_i(A - B_{0,i})^2$ and prime-blind `wheelWindow` + `tupleDivisorSum` conditional reduction (ruling out post-hoc prime-peeking witnesses).

12. **`PrimeBlindDivisorSieve.lean` — Prime-Blind Divisor-Summed Sieve Weights, Exact Prime Erasure & Unconditional CRT Evaluation**
    - **`tupleDivisorSum_eq_erasedDivisorSum_of_prime`**: Unconditionally proves that when $d_{i_0} \le R < n + h_{i_0}$ and $n + h_{i_0}$ is prime, `tupleDivisorSum` collapses identically to the $(k - 1)$-coordinate marginal `erasedDivisorSum` on `erasedSupport i₀ 𝒟`, preventing sieve weights from peeking at prime locations.
    - **`abs_wheelWindow_dvd_card_sub_main_le_one` & `abs_sum_wheelWindow_mul_tupleDivisorSum_sub_ordinaryBilinearForm_le`**: Unconditionally evaluates ordinary bilinear divisor correlations on `wheelWindow W b₀ N = [N, 2N) ∩ (b₀ mod W)` via CRT (`card_crtResidues_le_one`) to `N * ordinaryBilinearForm` within explicit finite remainder $(\sum |\lambda_1|)(\sum |\lambda_2|)$, without assuming pairwise coordinate coprimality.
    - **`abs_sum_wheelWindow_prime_mul_tupleDivisorSum_sub_primeBilinearForm_le`**: Decomposes prime-weighted divisor correlations into the prime-free erased form `primeErasedBilinearForm` plus explicit arithmetic-progression discrepancies `primeSliceDiscrepancy`.

13. **`LorentzProbedOneHitSieve.lean` — Decoupled One-Hit Criterion, `1/2`-Deadweight Ceiling, and Recursive Lorentz SOS Hierarchy**
    - **`exists_two_primes_of_decoupled_oneHit_excess` & `probedThreeSquare_sub_signedHit_eq`**: Unconditional signed decoupled one-hit criterion and exact five-variable three-square identity.
    - **`levelOne_ge_quartic_ratio`, `half_mul_sq_le_levelOne_at_null`, & `sum_levelOne_cost_ge_quartic_envelope`**: Proves unconditionally that **no** level-1 scalar probe field $V$ (including an unrestricted pointwise oracle; cf. `elliotglazer/prime-gaps` `bounds/158`) can reduce the ordinary cost below $\frac{F^4}{F^2 + R^2}$, leaving at least $\frac{1}{2} F^2$ deadweight mass on the inner-sieve complement $U = 0$ ($R = \pm F$).
    - **`lorentzTreeCost_sub_signedHit_eq`, `lorentzTreeCost_singleProbe_null_eq`, & `depthTwo_strictly_separates_all_levelOne_probes`**: Unifies Maynard–Tao (depth `0`) and level-1 probed sieves (depth `1`) inside a recursive binary `ProbeTree` Lorentz sum-of-squares hierarchy; proves exponential $2^{-m} F^2$ elimination of the null-complement deadweight floor at depth $m$ using a single scalar probe without changing the prime-side modulus level, and proves a strict separation regime where depth `2` achieves positive excess while **all** level-1 probe pairs fail.
    - **`exists_two_primes_of_primeBlind_lorentzOneHit`, `boundedPrimeGapAtMost_of_primeBlind_lorentzOneHit`, & `boundedPrimeGapAtMost_156_of_primeBlind_lorentz34`**: Conditional prime-blind wheel-window reductions targeting the open $k = 34$, $H_1 \le 156$ frontier beyond `158`.
