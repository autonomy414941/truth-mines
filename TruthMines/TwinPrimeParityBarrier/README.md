# Twin Prime Conjecture, Prime $k$-Tuples, and Parity-Barrier Mechanisms

## Overview

This directory serves as the dedicated flagship campaign workspace targeting the **Twin Prime Conjecture** ($H_1 = 2$), the **Dickson–Hardy–Littlewood Prime $k$-Tuples Conjecture** ($\mathrm{DHL}[k, j]$), and **parity-barrier-breaking mechanisms** for unconditional prime-gap bounds surpassing both Polymath8b ($H_1 \le 246$) and the December 2026 nonnegative-sieve frontier ($H_1 \le 176$, `arXiv:2612.03693`; $H_1 \le 168$, `hexagon:2612.01611v1`).

All Lean 4 modules in this directory compile with zero `sorry`, zero `native_decide`, zero warnings, and only standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Architecture & Proved Theorems

1. **`Defs.lean` — Canonical Prime-Gap, Twin-Prime, and $\mathrm{DHL}[k, j]$ Equivalences**
   - Defines `nthPrime`, `primeGap`, `BoundedPrimeGapAtMost m B` ($H_m \le B$), `TwinPrimeConjecture` (definitionally identical to `TruthMines.TwinPrimeActiveTubeBounds.TwinPrimeConjecture`), `IsAdmissibleTuple`, and `DHL k j`.
   - **`boundedPrimeGapAtMost_one_two_iff_twinPrimeConjecture`** & **`boundedPrimeGapAtMost_of_dhl`** (Polymath8b §3 transfer), plus kernel-verified admissibility for explicit tuples matching OEIS A008407 diameters at $k \in \{2, 3, 35, 36\}$ (`boundedPrimeGapAtMost_162_of_dhl36`, `boundedPrimeGapAtMost_158_of_dhl35`).

2. **`LiouvilleParityBridge.lean` — One-Third Roughness Liouville Identities & Signed Bilinear Escape**
   - **`pow_bigOmega_le_of_isRough` & `natPrime_of_isRough_lt_sq`**: Exact multiplicity bound $z^{\Omega(m)} \le m$ on $z$-rough integers and automatic primality below $z^2$.
   - **`two_mul_primeIndicator_eq_one_sub_liouville`, `gpy_sum_eq_liouville_sum_on_cubeRough`, `four_mul_primeIndicator_pair_eq_liouville_correlation`, & `exists_prime_pair_of_signed_vonMangoldt`**.

3. **`SignedPrimePowerBounds.lean` — Proper-Prime-Power Collision Bounds & Non-Negative Envelope Signed Splits**
   - **`properPrimePowersUpTo_card_le` & `nonPrimePairCollisionSum_le`**: Bounds proper-prime-power collisions on $[0, N]$ by $2 B \lfloor\sqrt{M}\rfloor \lfloor\log_2 M\rfloor (\log M)^2$.
   - **`exists_prime_pair_of_nonneg_envelope_signed_split`**: Decomposing a non-negative bounded target weight $0 \le w(n) \le B_0$ as $w(n) = w_{\mathrm{struct}}(n) - w_{\mathrm{osc}}(n)$ (where $w_{\mathrm{struct}}$ may be a spiky well-factorable or major-arc signed weight of higher distribution level $\theta > 1/2$ with $\|w_{\mathrm{struct}}\|_\infty \gg B_0$) pays **only** the $B_0$ prime-power collision penalty independent of $\|w_{\mathrm{struct}}\|_\infty$.

4. **`BuchstabCollarIdentity.lean` — Type-I Obstruction, Critical Semiprime Collar & Parity Equilibrium**
   - **`shortDivisorSum_eq_at_one_of_isRough`**, **`primeIndicator_add_criticalCollar_eq_one_of_isRough`**, and **`hasDerivAt_collarAntideriv` / `collarAntideriv_half_sub_eq`**.

5. **`SelbergCollarBridge.lean` — Duplicate-Free Ordered Semiprime Slices & $q$-Dependent Cutoff Selberg Bounds**
   - **`eq_and_eq_of_ordered_prime_mul_eq` & `twinCriticalCollarFinset_card_eq_sum_orderedSlices`**: Exact duplicate-free ordered ($q \le k$) semiprime slice bijection.
   - **`orderedCollarTwinSliceFinset_card_le_shiftedOneFormSelberg`, `orderedCollarTwinSliceFinset_card_le_shiftedTwoFormSelberg`, & `twinCriticalCollarFinset_card_le_qDependentSelberg`**: Explicit $q$-dependent Selberg cutoff schedule `collarSliceCutoff Z q = max 1 ⌊Z / √q⌋₊` bounding cumulative 2-form error across all $q \in \texttt{collarPrimeRange}\ D\ N$ in closed form as $O(N / (\log N)^3) = o(N / (\log N)^2)$ at $Z = \lfloor\sqrt{N} / (\log N)^4\rfloor_+$.

6. **`CriticalCollarParityElimination.lean` — Exact 3-Way Partition & Macroscopic Hardy–Littlewood Density**
   - **`siftedTwinCandidates_card_eq_twins_add_medium_add_orderedCollar`**: Exact 3-way disjoint cardinality partition on $(D, N]$.
   - **`eventually_add_two_lt_floor_rpow_add_one_cube`, `tendsto_twinSieveScale_atTop`, `eventually_macroScale_twinPrimes_card_ge`, `frequently_macroScale_twinPrimes_card_ge`, & `twinPrimeConjecture_of_subFactorTwo_collar`**: Fixes macroscopic parameters $\alpha \in (1/3, 1/2)$, $\beta \in (0, \alpha]$, $\eta > 0$, $C_2 > 0$ upfront on $(\lfloor N^\alpha \rfloor_+, N]$ with canonical scale `twinSieveScale C₂ N = 2 C₂ N / (log N)^2`, eliminating short-window degeneracies and proving quantitative $\gg N / (\log N)^2$ twin-prime multiplicity.

7. **`QuarterRoughLiouvilleReduction.lean` — One-Quarter Roughness ($z^4$) Macroscopic Liouville–Triprime Reduction**
   - **`quarterRough_partition_of_unity`, `two_mul_primeIndicator_add_two_mul_triprime_eq_one_sub_liouville`, & `two_mul_twinPrimes_eq_sifted_sub_two_triprimes_sub_liouville`**: Exact identity $2|\mathcal{T}| = |\mathcal{S}| - 2|\mathcal{S}_{\Omega=3}| - \sum_{p \in \mathcal{S}} \lambda(p + 2)$ for $N + 2 < z^4$.
   - **`eventually_add_two_lt_floor_rpow_pow_four` & `twinPrimeConjecture_of_macroScale_quarterRough_liouville`**: Fixed-$\beta > 1/4$ macroscopic scale reduction on $(\lfloor N^\beta \rfloor_+, N]$.

8. **`TriprimeSwitchingBounds.lean` — Duplicate-Free Ordered Triprime Bijection & Switched Selberg Bounds**
   - **`eq_of_ordered_triprime_mul_eq` & `siftedTriprimeShifts_card_eq_sum_orderedTriprimeSlices`**: Unique factorization of ordered triprimes $z \le q_1 \le q_2 \le q_3$ and exact duplicate-free decomposition of `siftedTriprimeShifts z D N`.
   - **`orderedTriprimeSliceFinset_card_le_switchedOneFormSelberg`, `orderedTriprimeSliceFinset_card_le_switchedTwoFormSelberg`, & `siftedTriprimeShifts_card_le_sum_switchedTwoFormSelberg`**: Chen-switched 1-form and 2-form (`det = -2`, `E = 2 q₁ q₂`) Selberg upper bounds with uniform local factor $\frac{q_1}{q_1 - 1}\frac{q_2}{q_2 - 1}$ and pair-dependent cutoffs.

9. **`PascadiQuarterRoughBudget.lean` — Pascadi Well-Factorable Variable-Level Buchstab Closed Form & Positive Net Budget**
   - **`two_mul_le_pascadiWellExp`**: Confirms $2 t \le \vartheta(t) = \min((1 + t)/2, (2 - 3t)/2)$ for all $t \le 2/7$, verifying $p_1 c \in \mathcal{D}_{\mathrm{well}}(x^{\vartheta(t_1)})$ in Pascadi (`arXiv:2505.00653`, Theorem 5.4) for fixed shift $a = -2$ **without** requiring triply-well-factorable weights.
   - **`hasDerivAt_pascadiLossLow`, `hasDerivAt_pascadiLossHigh`, `pascadiBuchstabDensity_27_100_ge`, `triprimeIntegrand_le_deriv_upper`, & `pascadiQuarterRoughNetBudget_gt_pos`**: Evaluates $S_{\mathrm{Pascadi}}(27/100) = \frac{1}{2}\log\frac{65^4}{2^8 \cdot 3^9} \ge \frac{618}{1000}$, reduces $I_3(27/100)$ to 1D with closed-form $(1 - u)$-canceling majorant $\le \frac{19}{54} - \frac{1}{2}\log\frac{46}{27} \le \frac{1800307}{21006918}$, and proves $S_{\mathrm{Pascadi}}(27/100) - \frac{4}{\theta_{\mathrm{switch}}} I_3(27/100) > \frac{18}{1000} > 0$ for all $\theta_{\mathrm{switch}} \ge 4/7$.

10. **`BilinearSpectralCancellation.lean` — Linnik Bilinear Dispersion & `ZMod M` Spectral Cancellation**
   - **`bilinearCorrelation_sq_le_diagonal_add_offDiagonal` & `bilinearShiftedLiouville_sq_le_of_bounded_weights`**: Exact Cauchy–Schwarz / Linnik Type-II bilinear dispersion bound separating diagonal and off-diagonal shifted Liouville correlations (`liouvilleOffDiagCorr`).
   - **`abs_bilinearShiftedLiouville_lt_of_offDiagonal_saving` & `exists_twinPrime_inWindow_of_bilinear_quarterRough_dispersion`**: Proves strict sub-trivial bound $< B_lpha B_eta |U| |V|$ from $1/|U|$ + off-diagonal cancellation and connects bilinear dispersion directly to `exists_twinPrime_inWindow_of_quarterRough_liouville_defect`.
   - **`sum_zmodExp_eq`, `zmodShiftedCorrelation_eq_dft`, `sum_normSq_zmodDFT_eq`, & `norm_zmodShiftedCorrelation_sub_majorArc_le`**: Exact additive-character orthogonality on `ZMod M`, DFT shift-correlation identity with `star`, Parseval energy conservation, and major/minor-arc sup-$	imes$-$L^2$ spectral bound without `Mathlib.Analysis.Fourier.ZMod` dependency.

11. **`DenseDivisibilityMinorantSieve.lean` — $r$-Fold Dense Divisibility, Two-Root LCM Transfer & Minorant Residual-Square Recovery**
   - **`isDenselyDivisible_mul_of_le`, `isDenselyDivisible_mul_of_pow_le`, `isDenselyDivisible_of_prime_pow_le_prefixProd`, & `isDenselyDivisible_mul_smooth`**: Formalizes the recursive $r$-fold $Y$-dense divisibility hierarchy $\mathcal{D}^{(r)}(Y)$, general power-bounded factor adjoining ($p^r \le Y N \implies p N \in \mathcal{D}^{(r)}(Y)$), prime-factor prefix criterion, and smooth pre-sieve closure $W Q \in \mathcal{D}^{(r)}(Y)$.
   - **`isDenselyDivisible_lcm_of_complementary_tails`**: Proves complementary two-root LCM transfer ($d \mid D, e \mid E, \mathrm{lcm}(d, e) \ge X \implies \mathrm{lcm}(d, e) \in \mathcal{D}^{(r)}(Y)$ whenever $A B \le X Y$) without assuming $\gcd(D, E) = 1$.
   - **`minorant_residual_square_recovery_ge`, `dhl_two_of_recovered_minorant_score`, `boundedPrimeGapAtMost_of_tuple_recovered_score`, `boundedPrimeGapAtMost_162_of_recovered_score36`, & `boundedPrimeGapAtMost_158_of_recovered_score35`**: Proves first-principles quadratic recovery from the discarded prime-minorant residual square $\sum P_i(A - B_{0,i})^2$ along any recovery profile $C_i$ (for signed minorants $arrho_i = P_i - b_i$, $P_i, b_i \ge 0$) and connects recovered score $> 1$ directly to $\mathrm{DHL}[k, 2]$ and unconditional prime-gap bounds $H_1 \le 162$ (`narrowTuple36`) and $H_1 \le 158$ (`narrowTuple35`).

## Distribution Regimes & Next Milestones

- **Fixed-Residue vs. CRT-Coherent Distribution & Role of ERH**:
  - Pascadi (`arXiv:2505.00653`, Theorems 1.3 & 5.4) applies to a **fixed nonzero shift** ($a = -2$ for Twin Primes), whereas general $k$-tuple sieves ($\mathrm{DHL}[k, 2]$) generate **CRT-coherent variable residue classes** $b(q) \pmod q$ handled via $r$-fold $Y$-densely divisible moduli $\mathcal{D}^{(r)}(Y)$ (`DenseDivisibilityMinorantSieve.lean`; cf. `arXiv:2309.00425`, `arXiv:2612.03693`, `hexagon:2612.01611v1`). Dedekind ERH (`TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis`) eliminates Siegel zeros and provides pointwise $O(x^{1/2}(\log qx)^2)$ uniformity, while surpassing $Q = x^{1/2}$ on average requires $r$-fold dense divisibility and bilinear/trilinear dispersion (`BilinearSpectralCancellation.lean`).
- **Next Target**:
  - Explicit piecewise-polynomial / split-budget variational minorant profiles (`A`, `B₀`, `C`) and interval-certified numerical integration for $k = 36$ ($H_1 \le 162$) and $k = 35$ ($H_1 \le 158$), alongside off-diagonal bilinear cancellation on shifted Liouville / critical collar sums.

