# Twin Prime Conjecture, Prime $k$-Tuples, and Parity-Barrier Mechanisms

## Overview

This directory serves as the dedicated flagship campaign workspace targeting the **Twin Prime Conjecture** ($H_1 = 2$), the **Dickson–Hardy–Littlewood Prime $k$-Tuples Conjecture** ($\mathrm{DHL}[k, j]$), and **parity-barrier-breaking mechanisms** for unconditional prime-gap bounds surpassing both the classical Polymath8b benchmark ($H_1 \le 246$) and the December 2026 nonnegative-sieve preprint frontier ($H_1 \le 176$, `arXiv:2612.03693`; $H_1 \le 168$, `hexagon:2612.01611v1`).

All seven Lean 4 modules in this directory compile with zero `sorry`, zero `native_decide`, zero warnings, and only standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Architecture & Proved Theorems

1. **`Defs.lean` — Canonical Prime-Gap, Twin-Prime, and $\mathrm{DHL}[k, j]$ Equivalences**
   - Defines `nthPrime`, `primeGap`, `BoundedPrimeGapAtMost m B` ($H_m \le B$), `TwinPrimeConjecture` (definitionally identical to `TruthMines.TwinPrimeActiveTubeBounds.TwinPrimeConjecture`), `IsAdmissibleTuple`, and `DHL k j`.
   - **`boundedPrimeGapAtMost_one_two_iff_twinPrimeConjecture`**: Proves $H_1 \le 2 \iff \mathrm{TwinPrimeConjecture}$.
   - **`boundedPrimeGapAtMost_of_dhl`**: Proves $\mathrm{DHL}[k, m + 1] \implies H_m \le B$ for admissible $k$-tuples of diameter $\le B$.
   - Verifies admissibility in the Lean kernel for explicit tuples matching OEIS A008407 narrowest diameters at $k = 2$ (`twinTuple`, diameter $2$), $k = 3$ (`tripleTuple`, diameter $6$), $k = 36$ (`narrowTuple36`, diameter $162 \implies$ `boundedPrimeGapAtMost_162_of_dhl36`), and $k = 35$ (`narrowTuple35`, diameter $158 \implies$ `boundedPrimeGapAtMost_158_of_dhl35`).

2. **`LiouvilleParityBridge.lean` — One-Third Roughness Liouville Identities & Signed Bilinear Escape**
   - **`pow_bigOmega_le_of_isRough` & `natPrime_of_isRough_lt_sq`**: Exact multiplicity bound $z^{\Omega(m)} \le m$ on $z$-rough integers and automatic primality below $z^2$.
   - **`two_mul_primeIndicator_eq_one_sub_liouville` & `gpy_sum_eq_liouville_sum_on_cubeRough`**: Exact identity $2\,\mathbf{1}_{\mathbb{P}}(m) = 1 - \lambda(m)$ on $z$-rough $m \in [2, z^3)$ and $k$-tuple linear GPY identity $2(\sum_{h \in H} \mathbf{1}_{\mathbb{P}}(n + h) - 1) = (|H| - 2) - \sum_{h \in H} \lambda(n + h)$.
   - **`four_mul_primeIndicator_pair_eq_liouville_correlation` & `exists_prime_pair_of_signed_vonMangoldt`**: Exact 2-point Liouville expansion and general signed-weight von Mangoldt prime-pair existence principle.

3. **`SignedPrimePowerBounds.lean` — Quantitative $\ell^\infty$ Proper-Prime-Power Collision Bounds**
   - **`properPrimePowersUpTo_card_le`**: Proves $|\{m \in [1, M] : \mathrm{IsPrimePow}\ m \land \neg\mathrm{Prime}\ m\}| \le \lfloor\sqrt{M}\rfloor \cdot \lfloor\log_2 M\rfloor$.
   - **`nonPrimePairCollisionSum_le` & `exists_prime_pair_of_linfty_signed_vonMangoldt`**: Proves unconditionally that for **every** $\ell^\infty$-bounded signed weight $|\nu(n)| \le B$ on $S \subseteq [0, N]$ ($M = N + \max(h_1, h_2) \ge 1$), the non-prime-pair collision sum is at most $2 B \lfloor\sqrt{M}\rfloor \lfloor\log_2 M\rfloor (\log M)^2$; hence any signed correlation exceeding this $O(B \sqrt{N} (\log N)^3)$ threshold forces a genuine prime pair $(n + h_1, n + h_2)$.

4. **`BuchstabCollarIdentity.lean` — Type-I Obstruction, Critical Semiprime Collar & Parity Equilibrium**
   - **`shortDivisorSum_eq_at_one_of_isRough`**: Every Type-I divisor sum supported on $d \le D$ equals $w(1)$ on $(D + 1)$-rough integers.
   - **`prime_of_mem_mediumDivisors_of_lt_sq`, `cofactor_prime_above_switch`, & `primeIndicator_add_criticalCollar_eq_one_of_isRough`**: Exact $(D + 1)$-rough semiprime collar partition $\mathbf{1}_{\mathbb{P}}(m) + \mathbf{1}_{\mathrm{Collar}(D)}(m) = 1$ on $[2, (D + 1)^3)$ and Buchstab cofactor primality above $m < d z^2$.
   - **`hasDerivAt_collarAntideriv` & `collarAntideriv_half_sub_eq`**: Proves $\frac{d}{dt}[2(\log t - \log(1 - t))] = \frac{2}{t(1 - t)}$ and evaluates its variation on $[\alpha, 1/2]$ as $2\log(1/\alpha - 1)$.

5. **`SelbergCollarBridge.lean` — Duplicate-Free Ordered Semiprime Slices & Shifted Selberg Bounds**
   - **`eq_and_eq_of_ordered_prime_mul_eq` & `twinCriticalCollarFinset_card_eq_sum_orderedSlices`**: Enforces canonical ordering $q \le k$ in `orderedCollarTwinSliceFinset q y` and proves the **exact duplicate-free equality** $|\texttt{twinCriticalCollarFinset}\ D\ N| = \sum_{q \in \texttt{collarPrimeRange}\ D\ N} |\texttt{orderedCollarTwinSliceFinset}\ q\ \lfloor(N + 2)/q\rfloor|$.
   - **`orderedCollarTwinSliceFinset_card_le_shiftedOneFormSelberg` & `orderedCollarTwinSliceFinset_card_le_shiftedTwoFormSelberg`**: Shifts $m = k + 1 - q \in [1, \lfloor y \rfloor_+ + 1 - q]$ to preserve the $q \le k$ cutoff (`⌊y⌋₊ + 1 - q` numerator) under both 1-form Brun–Titchmarsh (`linearFormsPrimeCount_one_le_of_cutoff`) and 2-form (`twoLinearFormsPrimeCount_le`, determinant $-2$) Selberg sieves, isolating the exact logarithmic and primality losses.

6. **`CriticalCollarParityElimination.lean` — Exact 3-Way Partition & Sub-Factor-of-2 Parity Elimination**
   - **`siftedTwinCandidates_card_eq_twins_add_medium_add_orderedCollar`**: Proves the exact 3-way disjoint cardinality identity on $(D, N]$ ($2 \le z \le D$, $N + 2 < (D + 1)^3$) decomposing $z$-rough shifted primes into twin primes, medium smallest-prime-factor slices $q \in [z, D]$, and ordered critical-collar semiprime slices $D < q \le k$.
   - **`exists_twinPrime_inWindow_of_subFactorTwo_collar`, `twinPrimeConjecture_of_subFactorTwo_collar`, & `boundedPrimeGapAtMost_one_two_of_subFactorTwo_collar`**: Connects `collarAntideriv_half_sub_eq` directly to the exact 3-way discrete partition, proving that any sub-factor-of-2 bound $(2 - \eta)\log(1/\alpha - 1) W + E_{\text{collar}}$ ($\eta > 0$) on the ordered critical-collar sum relative to the Jurkat–Richert net sifted density forces genuine twin primes in $(D, N]$ and implies `TwinPrimeConjecture` ($H_1 = 2$).

7. **`QuarterRoughLiouvilleReduction.lean` — One-Quarter Roughness ($z^4$) Liouville–Triprime Reduction ($\theta > 1/2$)**
   - **`quarterRough_partition_of_unity` & `two_mul_primeIndicator_add_two_mul_triprime_eq_one_sub_liouville`**: Proves $\mathbf{1}_{\mathbb{P}}(m) + \mathbf{1}_{\Omega=2}(m) + \mathbf{1}_{\Omega=3}(m) = 1$ and $2\,\mathbf{1}_{\mathbb{P}}(m) + 2\,\mathbf{1}_{\Omega=3}(m) = 1 - \lambda(m)$ on $z$-rough integers $m \in [2, z^4)$.
   - **`two_mul_twinPrimes_eq_sifted_sub_two_triprimes_sub_liouville` & `twinPrimeConjecture_of_quarterRough_liouville_defect`**: In the unconditional fixed-shift $\theta > 1/2$ window $\beta \in (1/4, \theta / 2)$ ($N + 2 < z^4$, e.g. $\theta = 5/8, \beta = 0.29$ where $|\mathcal{S}| - 2|\mathcal{S}_{\Omega=3}| > 0$), proves $2|\mathcal{T}(D, N)| = |\mathcal{S}(z, D, N)| - 2|\mathcal{S}_{\Omega=3}(z, D, N)| - \sum_{p \in \mathcal{S}} \lambda(p + 2)$ and reduces `TwinPrimeConjecture` ($H_1 = 2$) to any strict Liouville defect below $|\mathcal{S}| - 2|\mathcal{S}_{\Omega=3}|$.

## Prior Art & Next Analytical Milestones

- **Prior Art Context**:
  - Chen (1973), *Sci. Sinica* **16**:157–176 (switching method for $p + 2 \in P_2$); Iwaniec & Kowalski (2004), *Analytic Number Theory*, Ch. 11–12 (linear sieve parity barrier & factor-of-2 equilibrium); Pascadi (`arXiv:2505.00653`, exponent $5/8 - \varepsilon$ for primes and smooth numbers).
  - Polymath8b (*Res. Math. Sci.* **1**:12, 2014, $H_1 \le 246$); Stadlmann (`arXiv:2608.31126`, $H_1 \le 240$); Song & Yue (`arXiv:2612.03693`, $H_1 \le 176$; `hexagon:2612.01611v1`, $H_1 \le 168$).
- **Next Analytical Targets**:
  - Bilinear Type-II / Chen-switching cancellation across the ordered collar $\sum_{D < q \le \sqrt{N+2}} |\texttt{orderedCollarTwinSliceFinset}\ q\ \lfloor(N + 2)/q\rfloor|$ and signed bilinear correlations via `exists_prime_pair_of_linfty_signed_vonMangoldt`, plus unconditional $\mathrm{DHL}[36, 2] \implies H_1 \le 162$ / $\mathrm{DHL}[35, 2] \implies H_1 \le 158$ dispersion leveraging `TruthMines/Core/NumberTheory/ExtendedRiemannHypothesis`.
