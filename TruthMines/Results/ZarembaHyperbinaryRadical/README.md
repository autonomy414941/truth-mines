# Seed-Reduced and Hyperbinary Radical Bounds for Zaremba's Conjecture

This package develops a machine-checked Lean 4 theory of **dyadic folding towers**, **bitwise and hyperbinary radicals**, and **top-seed residue reductions** for Zaremba's Conjecture on continued fractions with bounded partial quotients, expressed directly in terms of Mathlib's `GenContFract.of ((a : ℚ) / (q : ℚ))`.

## Mathematical background and prior art

Zaremba's strong conjecture (1972) predicts that for every integer $q \ge 2$, there exists an integer $1 \le a < q$ with $\gcd(a, q) = 1$ whose regular simple continued fraction expansion $a / q = [0; a_1, \dots, a_r]$ satisfies $a_i \le 5$ for all $1 \le i \le r$. Writing $K(q) := \min_{\gcd(a, q) = 1} \max_i a_i(a / q)$:

- **Density-one and large-constant analytic bounds.** Bourgain and Kontorovich (*Ann. of Math.* 180 (2014), 137–196) established bounded partial quotients ($M = 50$) for a density-$1$ set of denominators, refined to Zaremba's sharp constant $M = 5$ on density-$1$ denominators by Huang (*Geom. Funct. Anal.* 25 (2015), 860–909; `arXiv:1310.3772`). Recent analytic preprints address large unspecified absolute constants for primes (Shkredov, `arXiv:2603.14116v2`) and general denominators via $\mathrm{SL}_2(\mathbb{Z}/q\mathbb{Z})$ expansion (Zhang, `arXiv:2605.02518v2`), while small explicit bounds ($M \in \{3, 4, 5\}$) remain wide open.
- **Explicit deterministic families and Shulga's radical bound.** Niederreiter (*Monatsh. Math.* 101 (1986), 309–315) proved $K(2^n) \le 3$, $K(3^n) \le 3$, and $K(5^n) \le 4$; Yodphotong and Laohakosol (2002) proved $K(6^n) \le 5$; Komatsu (*Sarajevo J. Math.* 1(13) (2005), 9–13), Dubno (`arXiv:2310.11279`), Ayadi and Komatsu (*Exp. Math.* 33(4) (2024), 755–767; `doi:10.1080/10586458.2023.2293285`), and unrefereed December 2026 preprints on powers of $7$ (Hughes, `github.com/mathdiscoveries/zaremba-powers-of-7`; Correia, `doi:10.5281/zenodo.24867026`, covering odd parts $\le 45$) treat specific power and $2^n$-multiplied sequences via iterated continued-fraction folding.
- **The radical barrier.** For arbitrary integers $q \ge 2$ ($q \neq 2^n, 3^n$), Shulga (*Bull. London Math. Soc.* 56(8) (2024), 2615–2624; `arXiv:2310.09801`) proved the universal deterministic bound
  $$K(q) \le \operatorname{rad}(q) - 1, \qquad \operatorname{rad}(q) := \prod_{p \mid q} p,$$
  certifying $K(2^a 3^b) \le 5$, while giving $K(2^a 5^c) \le 9$, $K(3^b 5^c) \le 14$, $K(2^a 3^b 5^c) \le 29$, and exponential growth $\prod_{j=1}^k p_j - 1$ as the number of distinct prime factors increases.

## Main definitions and theorems

For every integer $q \ge 2$, consider all **dyadic folding tower factorizations**
$$q = d_0 \cdot \bigl(d_1 \cdot (\cdots (d_{N-1} \cdot d_N^2)^2 \cdots )^2\bigr)^2 = \Bigl(\prod_{i=0}^{N-1} d_i^{2^i}\Bigr) \cdot d_N^{2^N} \qquad (N \ge 0,\; d_0, \dots, d_{N-1} \ge 1,\; d_N \ge 2),$$
formalized recursively as `dyadicTowerVal ds seed = q`. We introduce three invariants strictly refining $\operatorname{rad}(q)$:

1. **Bitwise radical (`bitwiseRadical q`)**: writing $q = \prod_p p^{\alpha_p}$ with binary digits $\alpha_p = \sum_{i \ge 0} \alpha_{p, i} 2^i$ ($\alpha_{p, i} \in \{0, 1\}$),
   $$\operatorname{brad}(q) := \max_{i \ge 0} \prod_{p : \alpha_{p, i} = 1} p.$$
2. **Hyperbinary radical (`hyperbinaryRadical q`)**: allowing non-squarefree multipliers $d_i$ (redundant base-$2$ / hyperbinary exponent carries across binary bit positions),
   $$\operatorname{hrad}(q) := \min_{\substack{\text{dyadicTowerVal } ds\ d_N = q \\ d_N \ge 2,\; d_i \ge 1}} \max\bigl(d_N,\, \max_{0 \le i < N} d_i\bigr).$$
3. **Top-seed residue cost (`topSeedCost m`, $\sigma(m)$) and seed-reduced bound (`seedReducedBound q`, $\operatorname{srad}^*(q)$)**: because the top seed $d_N$ is never used as a folding bridge multiplier, closed-form seed fractions modulo $8$ reduce its cost from $d_N - 1$ by factors of $2$, $4$, and $8$:
   $$\sigma(m) := \begin{cases}
   3 & \text{if } m \le 4, \\
   5 & \text{if } m = 6, \\
   (m + 1) / 2 & \text{if } m \ge 5 \text{ is odd}, \\
   \max(3,\, m / 4 - 1) & \text{if } m \ge 8,\; m \equiv 0 \pmod 4, \\
   4 & \text{if } m = 10, \\
   \max(5,\, (m - 6) / 8) & \text{if } m \ge 14,\; m \equiv 6 \pmod 8, \\
   \max(4,\, (m - 10) / 8) & \text{if } m \ge 18,\; m \equiv 2 \pmod 8,
   \end{cases}$$
   and
   $$\operatorname{srad}^*(q) := \min_{\substack{\text{dyadicTowerVal } ds\ d_N = q \\ d_N \ge 2,\; d_i \ge 1}} \max\Bigl(\sigma(d_N),\, \max_{0 \le i < N} (d_i - 1)\Bigr).$$

### Theorem A (`UniversalHyperbinaryRadicalZarembaBound`)
- **All-integer sub-radical Zaremba bound (`zarembaBounded_seedReducedBound`, `zarembaBounded_hyperbinaryRadical`, `zarembaBounded_bitwiseRadical`)**: For **every** integer $q \ge 2$ (with zero excluded denominators),
  $$K(q) \;\le\; \operatorname{srad}^*(q) \;\le\; \max\bigl(\operatorname{hrad}(q) - 1,\, 3\bigr) \;\le\; \max\bigl(\operatorname{brad}(q) - 1,\, 3\bigr),$$
  and $2 \le \operatorname{hrad}(q) \le \operatorname{brad}(q) \le \operatorname{rad}(q)$. Equivalently (`zarembaBounded_of_hyperbinaryRadical_le`), for every $M \ge 3$ and every $q \ge 2$, $\operatorname{hrad}(q) \le M + 1 \implies K(q) \le M$ unconditionally (proved by closing the complete finite non-$S_1(M)$ prefix DAGs: $11$ internal nodes and $31$ leaves at $M = 3$, $5$ internal nodes at $M = 4$, $4$ depth-$0$ nodes at $M = 5$, and closed-form exit witnesses for all $M \ge 6$).
- **Multiplicative-to-maximum collapse (`bitwiseRadical_prod_prime_pow_le_sup`)**: For any nonempty finite set of primes $P$ with positive exponents $(e_p)_{p \in P}$ whose binary $1$-bits are pairwise disjoint, $q = \prod_{p \in P} p^{e_p}$ satisfies $\operatorname{brad}(q) \le \max_{p \in P} p$, collapsing Shulga's exponential bound $\prod_{p \in P} p - 1$ to $\max(\max_{p \in P} p - 1, 3)$.
- **Simultaneous strict four-level separation (`strict_four_level_hierarchy_240100`)**: On $q = 240100 = 2^2 \cdot 5^2 \cdot 7^4$,
  $$\operatorname{srad}^*(240100) \le 4 \;<\; \operatorname{hrad}(240100) - 1 = 6 \;<\; \operatorname{brad}(240100) - 1 = 9 \;<\; \operatorname{rad}(240100) - 1 = 69.$$

### Theorem B (`HyperbinaryCarrySmoothZarembaThresholds`)
- **Exact hyperbinary characterization (`hyperbinaryRadical_two_pow_mul_three_pow_le_four_iff`, `hyperbinaryAvoids_two_pow_iff`)**:
  - For all $(a, b) \neq (0, 0)$, $\operatorname{hrad}(2^a \cdot 3^b) \le 4 \iff \text{HyperbinaryAvoids } a\ b$ ($a = \sum_i e_i 2^i$ with $e_i \in \{0, 1, 2\}$ and $e_i = 0$ wherever bit $i$ of $b$ is $1$).
  - For all $a, k \ge 0$, $\text{HyperbinaryAvoids } a\ (2^k) \iff a \bmod 2^{k+1} \neq 2^{k+1} - 1$.
- **Optimal bound $3$ on mixed $3$-smooth and $5$-seeded families**:
  - Whenever $(a, b) \neq (0, 0)$ and $\text{HyperbinaryAvoids } a\ b$, $K(2^a \cdot 3^b) \le 3$ (`zarembaBounded_two_pow_mul_three_pow_three`), sharpening Shulga's bound $5$ to the optimal bound $3$ and covering proportion $1 - 2^{-(k+1)}$ of all exponents $a \in \mathbb{N}$ on $2^a \cdot 3^{2^k}$.
  - Every dyadic cone value $\text{dyadicTowerVal } ds\ 5$ with $d_i \in \{1, 2, 3, 4\}$ satisfies $K(q) \le 3$ (`zarembaBounded_five_dyadic_cone_three`); in particular $K(5^{2^N}) \le 3$ for all $N \ge 0$ (`zarembaBounded_five_dyadic_pow_three`, sharpening Niederreiter's bound $4$ on powers of $5$ for all dyadic powers and slashing Shulga's bound $29$ on $2^a 3^b 5^{2^N}$ to $3$).
- **Bound $4$ on mixed $2^a 5^c$ and $7$-seeded cones**:
  - Whenever $(a, c) \neq (0, 0)$ and $\text{HyperbinaryAvoids } a\ c$ (in particular $a \bmod 2^{k+1} \neq 2^{k+1} - 1$ for $c = 2^k$), $K(2^a \cdot 5^c) \le 4$ (`zarembaBounded_two_pow_mul_five_pow_four`, vs. Shulga's $9$).
  - Every $\text{dyadicTowerVal } ds\ 7$ with $d_i \in \{1, \dots, 5\}$ satisfies $K(q) \le 4$ (`zarembaBounded_seven_dyadic_cone_four`), giving $K(7^{2^N}) \le 4$ for all $N \ge 0$.
- **Zaremba's sharp bound $5$ on three-parameter $5$-smooth denominators**:
  - Whenever $(a, b, c) \neq (0, 0, 0)$ satisfies `HyperbinarySmooth5 a b c` (which holds whenever every $1$-bit of $c$ is $0$ in both $a$ and $b$, and strictly more generally via hyperbinary $2^2 = 4$ carries), $K(2^a \cdot 3^b \cdot 5^c) \le 5$ (`zarembaBounded_five_smooth_five`, slashing Shulga's bound $29$ to $5$).

### Theorem C (`TopSeedResidueDyadicPowerReductions`)
- **Closed-form foldable seeds (`exists_foldableCF_topSeedCost`)**: Every integer $m \ge 5$ with $m \neq 6$ admits an explicit continued-fraction witness in $S_1(\sigma(m))$.
- **Dyadic-power factor reductions**: For all $N \ge 0$:
  - $K(m^{2^N}) \le (m + 1) / 2$ for every odd $m \ge 5$ (`zarembaBounded_odd_dyadic_pow`, halving Shulga's $p - 1$ on odd primes);
  - $K((4k)^{2^N}) \le \max(3, k - 1)$ for every $k \ge 2$ (`zarembaBounded_four_mul_dyadic_pow`);
  - $K((8j + 6)^{2^N}) \le \max(5, j)$ and $K((8j + 10)^{2^N}) \le \max(4, j)$ for every $j \ge 1$ (`zarembaBounded_eight_mod_six_dyadic_pow`, `zarembaBounded_eight_mod_two_dyadic_pow`).

## Module layout

| File | Contents |
| --- | --- |
| [Defs.lean](Defs.lean) | `ZarembaBounded` via Mathlib `GenContFract.of`, `IsCanonicalCF`, `IsFoldableCF`, `dyadicTowerVal`, `radical`, `bitwiseRadical`, `hyperbinaryRadical`, `topSeedCost`, `seedReducedBound`, `HyperbinaryAvoids`, and `HyperbinarySmooth5` |
| [ContinuedFractionBridge.lean](ContinuedFractionBridge.lean) | `2 × 2` integer continuant matrix model `Mat2`, coprimality, rational evaluation `evalCF_eq_rat`, and exact `IntFractPair.stream` / `GenContFract.of` partial-denominator bridge |
| [FoldingEngine.lean](FoldingEngine.lean) | Generalized `z`-folding `foldWord z w` ($z \ge 1$), quadratic continuant identity `cfDen_foldWord`, `IsFoldableCF` invariance, and iterated `foldTower` |
| [TopSeedBounds.lean](TopSeedBounds.lean) | Closed-form residue-class seed constructions (`exists_foldableCF_topSeedCost`), complete prefix-tree closures for $M \in \{3, 4\}$ and $M \ge 5$, and `zarembaBounded_of_dyadicTower` |
| [HyperbinaryFamilies.lean](HyperbinaryFamilies.lean) | Universal `srad* ≤ hrad - 1 ≤ brad - 1 ≤ rad - 1` theorems, bit-disjoint prime-power collapse, exact hyperbinary characterizations, smooth threshold corollaries, and the `240100` strict four-level witness |
| [Questions.lean](Questions.lean) | Open frontier conjectures (the three settled theorem suites are exposed in [Statement.lean](Statement.lean) and proved in [Solution.lean](Solution.lean)) (`ZarembaStrongConjectureBoundFive`, `HensleyFourZarembaConjecture`, `PowersOfFiveBoundThreeConjecture`) |
