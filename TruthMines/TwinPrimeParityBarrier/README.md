# Twin Prime Conjecture, Prime $k$-Tuples, and Parity-Barrier Mechanisms

## Overview

This directory serves as the dedicated flagship campaign workspace targeting the **Twin Prime Conjecture** ($H_1 = 2$), the **Dickson–Hardy–Littlewood Prime $k$-Tuples Conjecture** ($\mathrm{DHL}[k, j]$), and **parity-barrier-breaking mechanisms** for unconditional prime-gap bounds beyond both the classical Polymath8b benchmark ($H_1 \le 246$, `arXiv:1407.4897`) and the December 2026 external preprint frontier:
- $H_1 \le 176$ — Song & Yue (`arXiv:2612.03693`);
- $H_1 \le 168$ — Song & Yue (`hexagon:2612.01611v1`) and Xinrui Li's conditional Lean formalization (`hexagon:2612.01881v1`, `Clrs17/PrimeGaps168`);
- $H_1 \le 158$ — Glazer (`elliotglazer/prime-gaps`, `bounds/158`, $k = 35$, 146-page paper/C++ certificate without Lean formalization).

By OEIS A008407, the narrowest admissible $34$-tuple has optimal diameter $D(34) = 156$ (`narrowTuple34Vec`) and the narrowest admissible $33$-tuple has optimal diameter $D(33) = 152$ (`narrowTuple33`), making $H_1 \le 156$ ($k = 34$) the first open admissible prime-gap threshold strictly below $158$.

All **17 Lean 4 modules** in this directory compile with zero `sorry`, zero `native_decide`, zero warnings, and only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope Classification: Proved Unconditional Theorems vs. Conditional Analytic Reductions

| Category | Status in Lean 4 | Representative Verified Declarations |
| :--- | :--- | :--- |
| **Exact Combinatorial, Algebraic, Variational & CRT Bounds** | **Unconditional** (no external hypotheses) | `siftedTwinCandidates_card_eq_twins_add_medium_add_orderedCollar`, `twinCriticalCollarFinset_card_le_qDependentSelberg`, `siftedTriprimeShifts_card_le_unrestrictedGlobalSwitchedSelberg`, `pascadiQuarterRoughNetBudget_unsplit54_gt_pos`, `bilinearShiftedLiouville_sq_le_of_bounded_weights`, `norm_zmodShiftedCorrelation_sub_majorArc_le`, `primeSliceDiscrepancy_eq_zero_of_not_unitCrtResidues`, `unitCrtResidues_eq_crtResidues_of_admissible_gt_diam`, `probedThreeSquare_sub_half_signedHit_at_null_eq`, `half_mul_sq_le_probedThreeSquare_of_nonneg_signedHit`, `probedThreeSquare_sub_rho_signedHit_ge_at_null`, `lorentzTreeCost_singleProbe_null_eq`, `abs_sum_wheelWindow_depthTwoLorentz_sub_main_le`, `depthTwoOrdinaryLorentzForm_trial34_eq`, `concreteTrial34_depthTwo_lt_any_depthOne`, `primeErasedReturn_trial34_eq`, `offDiag_affine_liouville_eq_progression_shift`, `norm_zmodDualFiberShiftedCorrelation_sub_majorArc_le`, `abs_sum_wheelWindow_multiBandLinearProd_sub_le`, `abs_sum_wheelWindow_multiBandLorentzDepth_sub_le`, `fourBandTrial34_depthTwo_lt_any_depthOne` |
| **Top-Level Twin Prime & Prime-Gap Breakthrough Targets** (`H₁ = 2`, `H₁ ≤ 156`, `H₁ ≤ 152`) | **Conditional Reductions** (awaiting formalization of the underlying prime-distribution / bilinear off-diagonal input) | `twinPrimeConjecture_of_subFactorTwo_collar`, `twinPrimeConjecture_of_connected_switchedSelberg_and_offDiagBilinear`, `twinPrimeConjecture_of_macroScale_bilinear_quarterRough`, `boundedPrimeGapAtMost_of_primeBlind_lorentzOneHit`, `boundedPrimeGapAtMost_156_of_primeBlind_lorentz34`, `twinPrimeConjecture_of_linearized_progression_liouville_saving` |

## Source Mapping to External `bounds/158` (`elliotglazer/prime-gaps`) and Scope of Algebraic Separation

- **External `bounds/158` Architecture**:
  - `specification.tex`: Fixes $k = 35$, outer divisor level $Y = 0.286600$, inner level $X = 0.262920$ ($X_0 = 0.262938$, combined prime-side level $P_0 = X + X_0 = 0.525858 < 6/11$), fragment cap $\rho = 0.148250$, 4 coordinate-symmetric Legendre modes $\phi_a$ ($a \in \{0, 1, 2, 3\}$), piecewise-linear radial profiles $(F_a, U_a)$, and fragment-tail mask $\mathcal{B}$.
  - `signed.tex` & `comparison.tex`: Introduces the five-variable three-square decoupling identity (`probedThreeSquare_sub_signedHit_eq`) separating ordinary-side squared envelopes from the signed prime-hit return.
  - `probes.tex`: Constructs a level-1 truncated-Möbius probe $V = c_* + \sum_{i=1}^9 L_i + \sum_{1 \le i < j \le 9} H_i H_j$ on 9 log-prime bands (pair support $\rho_{\mathrm{pair}} \le 0.186$, keeping ordinary CRT modulus level $2(Y + \rho_{\mathrm{pair}}) = 0.9452 < 1$) evaluated by ordinary CRT (`PrimeBlindDivisorSieve.lean` / `DivisorAlgebraCRT.lean`).
  - `unmarked.tex`, `marked.tex`, & `conclusion.tex`: Evaluates the prime-side return at level $P_0 = 0.525858 < 6/11$ via Maynard (2015) / Stadlmann (2023) well-factorable and dense-divisibility Bombieri–Vinogradov theorems (`DenseDivisibilityMinorantSieve.lean` formalizes the $r$-fold dense-divisibility algebra $\mathcal{D}^{(r)}(Y)$ and two-root LCM transfer; the analytic dispersion/Kloosterman distribution input above $1/2$ remains conditional in Lean).
- **Two-Square vs. Five-Variable Three-Square Ceiling (`LorentzProbedOneHitSieve.lean`)**:
  - In the **two-square (`B = C = 0`) level-1 model** (`(F - V R)^2 + (V F)^2`), `half_mul_sq_le_levelOne_at_null` proves a universal $\frac{1}{2} F^2$ raw deadweight floor on the inner-sieve complement $U = 0$.
  - In the **general five-variable three-square model** (`probedThreeSquareCost F U B C V = ((F - B) - V(F - U))^2 + (V F - (C - B))^2 + B^2`), raw ordinary cost at $U = 0$ can reach $\frac{1}{3} F^2$ (`B = C = V = 1/3`), **but only by incurring a negative prime-side penalty** $\mathrm{signedPrimeHitScore} = -\frac{5}{9} F^2 < 0$ (`probedThreeSquare_oneThird_incurs_prime_penalty`).
  - `probedThreeSquare_sub_half_signedHit_at_null_eq` proves the exact three-square trade-off identity $D_3(F, 0, B, C, V) - \frac{1}{2} H_{\mathrm{hit}}(F, 0, B, C) \ge \frac{1}{2} F^2$ for **all** $(B, C, V) \in \mathbb{R}^3$: whenever $H_{\mathrm{hit}}(F, 0, B, C) \ge 0$ (including equal prime score $H_{\mathrm{hit}} = 0$), $D_3 \ge \frac{1}{2} F^2$ (`half_mul_sq_le_probedThreeSquare_of_nonneg_signedHit`); and for **all** unconstrained $(B, C, V) \in \mathbb{R}^3$ and every prime-to-ordinary weight $\rho \in [1/2, 1]$, $D_3 - \rho H_{\mathrm{hit}} \ge (1 - \rho) F^2$ (`probedThreeSquare_sub_rho_signedHit_ge_at_null`), strictly exceeding the depth-2 Lorentz null cost $\frac{1}{4} F^2$ whenever $\frac{1}{2} \le \rho < \frac{3}{4}$.
  - At depth $m = 2$, `singleProbeTree 2 V` expands to total polynomial degree $6$ (`((1 + V^2) F - 2 V R)^2 + 2(V F - V^2 R)^2 + (V^2 F)^2`, coordinate cap $R_F R_V^2$, requiring ordinary exponent $2(Y + 2\rho_V) < 1$, i.e. $\rho_V < \frac{1}{4} - \frac{Y}{2}$) with explicit finite `ℓ¹` CRT remainder proved in `DivisorAlgebraCRT.lean` and tested concretely on $k = 34$ in `ConcreteLorentzTrial34.lean`.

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
   - Ordered triprime bijection (`siftedTriprimeShifts_card_eq_sum_orderedTriprimeSlices`), fiberwise switched Selberg bound (`siftedTriprimeShifts_card_le_sum_switchedTwoFormSelberg`), bounded-cutoff global Selberg identity (`siftedTriprimeShifts_card_le_globalSwitchedSelberg`), and **unrestricted-$z_0$ global switched Selberg bound** (`siftedTriprimeShifts_card_le_unrestrictedGlobalSwitchedSelberg`, removing $z_0 \le D$ so $z_0^2$ reaches $N^{4/7 - \varepsilon}$ or $N^{5/8 - \varepsilon}$).

9. **`PascadiQuarterRoughBudget.lean` — Pascadi Well-Factorable Budget, Simpson Unsplit-`0.54` Positivity & Connected Bilinear Bridge**
   - **`two_mul_le_pascadiWellExp_sub_eps` & `pascadiBuchstabDensity_27_100_ge_632`**: Verifies Pascadi's (`arXiv:2505.00653`) $\varepsilon$-retreated well-factorable support slack and proves $S_{\mathrm{Pascadi}}(27/100) \ge 632/1000$.
   - **`log_le_simpson_rational`, `triprimeIntegrand_le_deriv_simpson`, `triprimeSimpsonDiff_27_100_le`, & `pascadiQuarterRoughNetBudget_unsplit54_gt_pos`**: Tightens the 2D triprime upper bound via Simpson's fourth-order rational logarithm bound to $I_3(27/100) \le 835/10000$, proving unconditionally that **even at the unsplit cutoff $\theta_{\mathrm{switch}} = 54/100 = 2 \cdot 0.27$ ($z_0 = D$)** (as well as $\frac{4}{7}, \frac{3}{5}, \frac{5}{8}$), the net Pascadi budget exceeds $+13/1000 > 0$.
   - **`twinPrimeConjecture_of_connected_switchedSelberg_and_offDiagBilinear`**: Connects `siftedTriprimeShifts_card_le_unrestrictedGlobalSwitchedSelberg`, `pascadiQuarterRoughNetBudget_unsplit54_gt_pos`, and Type-II bilinear off-diagonal dispersion (`abs_bilinearShiftedLiouville_lt_of_offDiagonal_saving`) end-to-end on `twinSieveScale C₂ N`.

10. **`BilinearSpectralCancellation.lean` — Linnik Bilinear Dispersion & `ZMod M` Spectral Cancellation**
    - Unconditional Cauchy–Schwarz Type-II off-diagonal 2-point affine Liouville reduction (`abs_bilinearShiftedLiouville_lt_of_offDiagonal_saving`) and scale-exact `ZMod M` DFT major/minor-arc bound (`norm_zmodShiftedCorrelation_sub_majorArc_le`).

11. **`DenseDivisibilityMinorantSieve.lean` — $r$-Fold Dense Divisibility, Two-Root LCM Transfer & Fixed-Wheel Minorant Recovery**
    - Unconditional recursive $r$-fold dense divisibility (`isDenselyDivisible_lcm_of_complementary_tails`), pointwise quadratic minorant recovery (`minorant_residual_square_recovery_ge`), and fixed-wheel prime-blind reduction (`boundedPrimeGapAtMost_of_primeBlind_recovered_minorant`).

12. **`PrimeBlindDivisorSieve.lean` — Prime-Blind Divisor-Summed Sieve Weights, Unit-CRT Prime Density & Unconditional CRT Evaluation**
    - Exact prime erasure (`tupleDivisorSum_eq_erasedDivisorSum_of_prime`), ordinary CRT bilinear evaluation (`abs_sum_wheelWindow_mul_tupleDivisorSum_sub_ordinaryBilinearForm_le`), **unit-coprime CRT prime density** (`unitCrtResidues`, `primeErasedDensity`), non-unit prime/discrepancy vanishing (`primeSliceDiscrepancy_eq_zero_of_not_unitCrtResidues`), and automatic unit coprimality for admissible wheels with above-diameter divisor primes (`unitCrtResidues_eq_crtResidues_of_admissible_gt_diam`).

13. **`LorentzProbedOneHitSieve.lean` — Decoupled One-Hit Criterion, Five-Variable Trade-Off Ceiling & Recursive Lorentz SOS Hierarchy**
    - Signed decoupled one-hit criterion (`exists_two_primes_of_decoupled_oneHit_excess`), exact 2-square and 5-variable 3-square ceilings (`half_mul_sq_le_levelOne_at_null`, `probedThreeSquare_sub_half_signedHit_at_null_eq`, `half_mul_sq_le_probedThreeSquare_of_nonneg_signedHit`, `probedThreeSquare_sub_rho_signedHit_ge_at_null`), recursive `ProbeTree` $2^{-m} F^2$ null-cost elimination (`lorentzTreeCost_singleProbe_null_eq`), exact Depth-2 sum-of-3-squares expansion (`lorentzTreeCost_singleProbe_two_eq`), and fixed-wheel prime-gap reductions (`boundedPrimeGapAtMost_of_primeBlind_lorentzOneHit`, `boundedPrimeGapAtMost_156_of_primeBlind_lorentz34`, where `W ≥ 1` and admissible `b₀` are fixed constants independent of `N`).

14. **`DivisorAlgebraCRT.lean` — Multiplicative `tupleDivisorSum` Algebra & Unconditional Degree-6 Depth-2 CRT Evaluation**
    - Proves exact ring closure of `tupleDivisorSum` under constants, linear combinations, and coordinatewise-LCM products (`tupleDivisorSum_mul_eq`, `sum_abs_lcmMulCoeff_le`), defines `depthTwoOrdinaryLorentzForm` directly on `ordinaryBilinearForm`, and proves `abs_sum_wheelWindow_depthTwoLorentz_sub_main_le` (coordinate cap $R_F R_V^2$, explicit closed-form degree-6 `ℓ¹` CRT remainder).

15. **`ConcreteLorentzTrial34.lean` — Concrete Fixed-Wheel `(W, b₀) = (210, 167)` Trial Weights & Unconditional Finite-$N$ Separation at $k = 34$ ($H_1 \le 156$)**
    - Instantiates `narrowTuple34Vec` ($k = 34$, diameter $156$) on the fixed small admissible wheel `W = 210, b₀ = 167` (`admissible_wheel210_narrowTuple34Vec`) with concrete prime-blind piecewise-linear outer/inner divisor weights (`trialF34`, `trialU34`) and short probe (`trialV34`) at primes `157, 163 > 156`.
    - Evaluates window cardinality (`abs_wheelWindow_210_167_card_sub_le_one`), unit-CRT per-shift prime-erased return (`primeErasedReturn_trial34_eq`: $1763/2808$ per shift, $29971/1404$ total across 34 shifts), Depth-0 (`275/326`), concrete Depth-1 (`19250/25591`), universal Depth-1 oracle floor (`74909/102364`), and degree-6 Depth-2 (`depthTwoOrdinaryLorentzForm_trial34_eq`: `72325/102364`), proving **`concreteTrial34_depthTwo_lt_any_depthOne`**: for every $N \ge 11048016$ and **every** function `V_any : ℕ → ℝ` (with zero assumptions on $P_{\mathrm{ret}}$), the finite Depth-2 divisor sum over `wheelWindow 210 167 N` is strictly smaller than the finite Depth-1 cost of `V_any`.

16. **`OffDiagonalLiouvilleCancellation.lean` — Complete Multiplicativity, Off-Diagonal Affine Linearization & Zero-Dilution-Loss Progression DFT Bounds**
    - Proves exact additivity `bigOmega_mul`, complete multiplicativity `liouvilleSign_mul`, prime-dilation anti-symmetry `liouvilleSign_prime_mul`, and disjoint prime-dilation zero-sum cancellation `sum_liouvilleSign_disjoint_prime_dilation_eq_zero`.
    - **`offDiag_affine_liouville_eq_progression_shift` & `sum_offDiag_affine_liouville_eq_progression_shift`**: Eliminates the two-slope affine obstruction in $\sum_{v \in V} \lambda(u_1 v + h)\lambda(u_2 v + h)$ ($1 \le u_2 \le u_1$) unconditionally, reducing it identically to a single-variable fixed-shift Chowla correlation $\sum_{m \in \mathcal{P}_{u_1,u_2,h}(V)} \lambda(m)\lambda(m + h(u_1 - u_2))$ along $m \equiv h u_2 \pmod{u_1 u_2}$.
    - **`norm_zmodDualFiberShiftedCorrelation_sub_majorArc_le` & `twinPrimeConjecture_of_linearized_progression_liouville_saving`**: Restricts both `ZMod (d * Q)` signals to their `mod d` residue fibers (eliminating the $\sqrt{d}$ progression-dilution loss from `norm_zmodShiftedCorrelation_sub_majorArc_le`) and connects linearized progression Chowla saving directly to `twinPrimeConjecture_of_connected_switchedSelberg_and_offDiagBilinear`.

17. **`MultiBandProductCRT.lean` — Arbitrary-Length Multi-Band Product CRT Isomorphism & 4-Band Pair-Correlated Separation at $k = 34$ ($H_1 \le 156$)**
    - **`crtResidues_singleCoordTuple_nonempty`, `wheelWindow_filter_singleCoord_eq`, & `abs_sum_wheelWindow_multiBandLinearProd_sub_le`**: Evaluates arbitrary-length multi-band divisor-sum products $\prod_{(p,\alpha) \in P} (1 + \alpha S_p(n))$ on `wheelWindow W b₀ N` in closed form via `Nat.chineseRemainder` wheel-absorption induction.
    - **`abs_sum_wheelWindow_multiBandLorentzDepth_sub_le`**: Evaluates the multi-band inclusion-exclusion probe $V_{\mathrm{IE}}(n) = \frac{1}{2}(1 - \prod_{p \in P_{\mathrm{in}}}(1 - S_p(n)))$ (containing all 1-body, 2-body, ..., $r$-body band terms) inside `singleProbeTree m` at **arbitrary depth $m \in \mathbb{N}$**.
    - **`fourBandTrial34_depth_coefficients` & `fourBandTrial34_depthTwo_lt_any_depthOne`**: Instantiates `P_in = [157, 163]` (with 2-body pair correlation $-S_{157} S_{163}$) and `P_out = [(167, -1/2), (173, -1/2)]` on `narrowTuple34Vec` ($k = 34$, $H_1 \le 156$, `(W, b₀) = (210, 167)`), reducing normalized ordinary cost by **28.50% below Maynard–Tao Depth-0** (`83485/115564` $\to$ `763804265/1478699162`) and proving unconditional finite-$N$ strict dominance (`N ≥ 16821699789`) over **every** arbitrary Depth-1 oracle function `V_any : ℕ → ℝ`.
