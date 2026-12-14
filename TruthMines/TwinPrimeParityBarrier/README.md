# Twin Prime Conjecture, Prime $k$-Tuples, and Parity-Barrier Mechanisms

## Overview

This directory serves as the dedicated flagship campaign workspace targeting the **Twin Prime Conjecture** ($H_1 = 2$), the **Dickson–Hardy–Littlewood Prime $k$-Tuples Conjecture** ($\mathrm{DHL}[k, j]$), and **parity-barrier-breaking mechanisms** for unconditional prime-gap bounds surpassing both the classical Polymath8b benchmark ($H_1 \le 246$) and the December 2026 nonnegative-sieve preprint frontier ($H_1 \le 176$, `arXiv:2612.03693`; $H_1 \le 168$, `hexagon:2612.01611v1`).

All definitions and theorems in this directory are verified in Lean 4 with zero `sorry`, zero `native_decide`, and only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Nothing proved in the initial foundation claims to have already broken the parity barrier or resolved the Twin Prime Conjecture; rather, these four modules formalize the exact target statements, narrowest admissible tuple transfers below $168$, and the algebraic/analytic critical-collar decomposition isolating the factor-of-2 parity equilibrium.

## Module Architecture & Proved Theorems

1. **`Defs.lean` — Canonical Prime-Gap, Twin-Prime, and $\mathrm{DHL}[k, j]$ Equivalences**
   - Defines `nthPrime`, `primeGap`, `BoundedPrimeGapAtMost m B` ($H_m \le B$), `TwinPrimeConjecture`, `IsAdmissibleTuple`, and `DHL k j`.
   - **`boundedPrimeGapAtMost_one_two_iff_twinPrimeConjecture`**: Proves the exact equivalence $H_1 \le 2 \iff \mathrm{TwinPrimeConjecture}$.
   - **`boundedPrimeGapAtMost_of_dhl`**: Proves the general pigeonhole transfer $\mathrm{DHL}[k, m + 1] \implies H_m \le B$ for any admissible $k$-tuple of diameter $\le B$.
   - Certifies kernel-checked narrowest admissible tuples at $k = 2$ (`twinTuple`, diameter $2$), $k = 3$ (`tripleTuple`, diameter $6$), $k = 36$ (`narrowTuple36`, diameter $162 \implies$ `boundedPrimeGapAtMost_162_of_dhl36`), and $k = 35$ (`narrowTuple35`, diameter $158 \implies$ `boundedPrimeGapAtMost_158_of_dhl35`).

2. **`LiouvilleParityBridge.lean` — One-Third Roughness Liouville Identities & Signed Bilinear Escape**
   - **`pow_bigOmega_le_of_isRough` & `natPrime_of_isRough_lt_sq`**: Exact prime-multiplicity bounds $z^{\Omega(m)} \le m$ on $z$-rough integers and automatic primality below $z^2$.
   - **`two_mul_primeIndicator_eq_one_sub_liouville`**: On $z$-rough integers $m \in [2, z^3)$, proves $2\,\mathbf{1}_{\mathbb{P}}(m) = 1 - \lambda(m)$ with zero higher-multiplicity remainder.
   - **`gpy_sum_eq_liouville_sum_on_cubeRough`**: On simultaneously $z$-rough translates $n + h < z^3$ ($h \in H$), proves
     $$2\left(\sum_{h \in H} \mathbf{1}_{\mathbb{P}}(n + h) - 1\right) = (|H| - 2) - \sum_{h \in H} \lambda(n + h),$$
     exhibiting why the constant main term $|H| - 2$ vanishes identically at $k = 2$ (twin primes) while becoming strictly positive for $k \ge 3$.
   - **`four_mul_primeIndicator_pair_eq_liouville_correlation`**: Exact 2-point Liouville expansion $4\,\mathbf{1}_{\mathbb{P}}(n + h_1)\mathbf{1}_{\mathbb{P}}(n + h_2) = (1 - \lambda(n + h_1))(1 - \lambda(n + h_2))$ on $1/3$-rough pairs.
   - **`exists_prime_pair_of_signed_vonMangoldt`**: Proves that for **any arbitrary signed real weight** $\nu : \mathbb{N} \to \mathbb{R}$ (requiring no pointwise nonnegativity $\nu(n) \ge 0$), if $|\sum_{n \in S} \nu(n)\Lambda(n + h_1)\Lambda(n + h_2)|$ strictly exceeds the sparse proper-prime-power collision sum on $S$, then $S$ contains a genuine prime pair $(n + h_1, n + h_2)$.

3. **`BuchstabCollarIdentity.lean` — Type-I Obstruction, Critical Semiprime Collar & Parity Equilibrium**
   - **`shortDivisorSum_eq_at_one_of_isRough`**: Every linear divisor sum $\sum_{d \mid m, d \le D} w(d)$ supported on moduli $d \le D$ equals $w(1)$ on all $(D + 1)$-rough integers $m \ge 1$, proving algebraically that pure Type-I short-modulus data cannot separate $(D + 1)$-rough primes from $(D + 1)$-rough semiprimes.
   - **`prime_of_mem_mediumDivisors_of_lt_sq` & `cofactor_prime_above_switch`**: Primality of medium divisors $d \in [z, D]$ below $z^2$ and exact semiprime cofactor primality $m / d \in \mathbb{P}$ above the Buchstab switch $m < d z^2$.
   - **`primeIndicator_add_criticalCollar_eq_one_of_isRough` & `primeIndicator_ge_one_sub_medium_sub_criticalCollar`**: Defines the exact $(D + 1)$-rough semiprime collar `InCriticalCollar D m` ($m = q k$ with primes $D < q \le k$), proves $\mathbf{1}_{\mathbb{P}}(m) + \mathbf{1}_{\mathrm{Collar}(D)}(m) = 1$ on $(D + 1)$-rough $m \in [2, (D + 1)^3)$, and deduces the universal $z$-rough lower bound
     $$\mathbf{1}_{\mathbb{P}}(m) \ge 1 - |\{d \mid m : z \le d \le D\}| - \mathbf{1}_{\mathrm{Collar}(D)}(m)$$
     together with its shifted-prime sum **`shiftedPrimeCount_ge_sifted_sub_medium_sub_collar`**.
   - **`hasDerivAt_collarAntideriv` & `collarAntideriv_half_sub_eq`**: Proves $\frac{d}{dt}[2(\log t - \log(1 - t))] = \frac{2}{t(1 - t)}$ on $(0, 1)$ and evaluates its net variation on $[\alpha, 1/2]$ as $2\log(1/\alpha - 1)$, showing that a factor-of-2 linear-sieve upper bound on $\mathrm{Collar}(D)$ cancels the sifted main-term surplus identically to zero for every $\alpha \in (0, 1/2]$.

4. **`SelbergCollarBridge.lean` — Unconditional Selberg $\Lambda^2$ Bounds on Critical-Collar Slices**
   - Connects `InCriticalCollar D (p + 2)` directly to `TruthMines.Core.NumberTheory.Sieve.twoLinearFormsPrimeCount_le`.
   - **`collarTwinSliceFinset_card_le_selberg`**: Unconditionally bounds each odd-prime critical-collar slice $p + 2 = q k$ ($q \ge 3$ prime, $k \le y$) with explicit singular factor $(2q / (q - 1))^2$.
   - **`twinCriticalCollarFinset_card_le_sum_slices` & `twinCriticalCollarFinset_card_le_sum_selberg`**: Decomposes the entire twin-prime critical collar $\{p \le N : p \in \mathbb{P},\, p + 2 \in \mathrm{Collar}(D)\}$ across primes $q \in (D, \sqrt{N + 2}]$ and establishes its global unconditional Selberg $\Lambda^2$ upper bound.

## Prior Art & Campaign Roadmap

- **Prior Art Context (through December 2026)**:
  - Polymath8b (*Res. Math. Sci.* **1**:12, 2014): $H_1 \le 246$ ($k = 50$) unconditionally; $H_1 \le 6$ ($k = 3$) under GEH; Selberg parity construction showing nonnegative-weight linear/multidimensional sieves cannot reach $k = 2$.
  - 2026 smooth-dispersion refinements inside the nonnegative Maynard–Tao / Stadlmann framework: Stadlmann (`arXiv:2608.31126`, $H_1 \le 240$, $k = 49$), OpenAI ($H_1 \le 186$, $k = 40$), Sharifi ($H_1 \le 182$, $k = 39$), and Song & Yue (`arXiv:2612.03693`, $H_1 \le 176$, $k = 38$; `hexagon:2612.01611v1`, $H_1 \le 168$, $k = 37$). None crosses the parity barrier, and none is unconditionally formalized end-to-end in Lean without unproved analytic/dispersion hypotheses.
  - `TruthMines/TwinPrimeActiveTubeBounds` (PR #418): Negative result proving active-tube obstruction for shift-invariant Fourier-projected circle-method minor arcs.
  - `TruthMines/Core/NumberTheory/ExtendedRiemannHypothesis`: Unconditional proof of Dedekind-zeta ERH (`ERH.extended_riemann_hypothesis`, December 2026), yielding $q^{1/2}(\log qX)^2$ character-sum bounds in individual moduli (still encountering the $q \ge X^{1/2}$ summation barrier when summed naively with triangle inequality, making sign cancellation across moduli `q ∈ collarPrimeRange D N` essential).

- **Next Campaign Milestones**:
  1. **Shifted Bilinear Collar Cancellation Beyond Factor-of-2**: Analyze signed / Kloosterman / spectral cancellation across the prime–semiprime collar sum $\sum_{D < q \le \sqrt{N+2}} |\{p \le N : p + 2 = q k\}|$ and signed bilinear correlations $\sum_n \nu(n)\Lambda(n)\Lambda(n + 2)$ via `exists_prime_pair_of_signed_vonMangoldt`, testing whether sub-factor-of-2 upper bounds ($2 - \eta$, $\eta > 0$) or signed Type-I/II weights escape the parity equilibrium `collarAntideriv_half_sub_eq`.
  2. **Unconditional World-Record Prime-Gap Pipeline**: In parallel, evaluate whether combining Dedekind/Dirichlet ERH spectral control with smooth-factor dispersion extends effective level of distribution beyond $\theta + 2\varpi$ thresholds needed for $k \le 36$ (`narrowTuple36`, $H_1 \le 162$; `narrowTuple35`, $H_1 \le 158$; and downward toward $k = 2$).
