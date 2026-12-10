# `{2, 3, 5}`-Smooth Covering Systems and the Coprime Bonferroni Dichotomy

In [*Covering systems where the prime divisors of all moduli are only $2$, $3$, or $5$*](https://arxiv.org/abs/2605.18644) (`arXiv:2605.18644v1`, May 18, 2026), Joshua Harrington, Jonah Klein, Joshua Lowrance, and Ognian Trifonov proved (Theorem 1.9) that for any finite set of distinct moduli $M = \{m_1, \dots, m_n\} \subset \mathbb{Z}_{>1}$ whose least common multiple satisfies $L = 2^a 3^b 5^c$, the asymptotic covered density of any congruence system on $M$ is bounded above by the three-term coprime inclusion-exclusion functional

$$B(M) := \sum_{i} \frac{1}{m_i} - \sum_{\gcd(m_i, m_j) = 1} \frac{1}{m_i m_j} + \sum_{\substack{\gcd(m_i, m_j) = \gcd(m_j, m_k) = 1 \\ \gcd(m_k, m_i) = 1}} \frac{1}{m_i m_j m_k},$$

and posed **Open Problem 4** (§2): determine whether Theorem 1.9 remains true without the restriction $L = 2^a 3^b 5^c$, and if not, establish less restrictive sufficient conditions (noting without proof that $|M| = 3$ suffices). In **Open Problem 2** (§2 and §6, Table 2), they further conjectured that no finite distinct covering system has minimum modulus $6$ and $L = 2^a 3^2 5 = 45 \cdot 2^a$, observing via Gurobi integer programming (up to $35{,}738$ seconds at $a = 9$, aborting $a = 10$ after $48$ hours) that the minimum uncovered residue count modulo $45 \cdot 2^a$ equals $36, 40, 51$ for $a = 0, 1, 2$ and stabilizes empirically at $52$ for $3 \le a \le 9$.

## Main Formally Verified Results

* **Complete Negative Resolution of Open Problem 4, Part 1 (`unrestrictedCoprimeBonferroniQuestion_refuted`, `exists_distinct_covering_bonferroni_lt_any`, `exists_distinct_covering_bonferroni_neg`)**:
  For every rational threshold $K \in \mathbb{Q}$ (in particular $K = 1$ and $K = 0$), there exists an explicit finite distinct covering system $S$ of $\mathbb{Z}$ (`CoversAllInt S`, `coveredDensity S = 1`) whose coprime graph is complete bipartite and hence **triangle-free** (`coprimeTripleSum S = 0`) and yet satisfies `coprimeBonferroniBound S < K`. Neither $K_4$-freeness nor $K_3$-freeness of the coprime graph rescues unrestricted Theorem 1.9.
* **Positive Arbitrary-$\omega(L)$ Sufficient Conditions for Open Problem 4, Part 2 (`coveredDensity_le_bonferroni_of_card_le_three`, `coveredDensity_le_bonferroni_of_three_clusters`, `coveredDensity_le_bonferroni_of_single_heavy_clusters`, `coveredDensity_le_bonferroni_of_hub_plus_coprime_tail`)**:
  Proves `coveredDensity S ≤ coprimeBonferroniBound S` unconditionally for all $|S| \le 3$, for any three cross-coprime non-coprime clusters with at most one cluster exceeding reciprocal sum $1$, for any decomposition $C_0 \sqcup C_1 \sqcup \dots \sqcup C_k$ with $\sum_{i=1}^k S_1(C_i)^2 \le 1$ ($S_1(C_0)$ unrestricted), and automatically for any internally non-coprime hub $H$ union an arbitrarily large pairwise-coprime distinct tail $T$ ($\omega(L) \to \infty$).
* **All-$a$ Constant-$52$ Uncovered Stabilization and Sharp $a \in \{0, 1\}$ Bounds for Open Problem 2 (`uncoveredCount_45_ge_36`, `uncoveredCount_90_ge_40`, `uncoveredCount_minModSixChainSystem_eq_52`)**:
  Proves the sharp minimum uncovered counts $36$ at $a = 0$ ($L = 45$) and $40$ at $a = 1$ ($L = 90$), and constructs an explicit symbolic $(6a + 1)$-modulus distinct family `minModSixChainSystem a` with minimum modulus $6$ and $\mathrm{LCM} = 45 \cdot 2^a$ proving `uncoveredCount (45 * 2^a) (minModSixChainSystem a) = 52` for **every** $a \ge 3$.

## Architecture

| Module | Contents |
| --- | --- |
| [`Basic.lean`](Basic.lean) | `Congruence`, `CoversAllInt`, `IsDistinctModuli`, `coveredCount`, `uncoveredCount`, period-invariant `coveredDensity`, Chinese Remainder Theorem independence `one_sub_coveredDensity_union`, and Vandermonde convolution `coprimeCliqueSum_union_of_coprime` for `coprimeBonferroniBound` |
| [`BonferroniCounterexamples.lean`](BonferroniCounterexamples.lean) | Scaled Davenport even covering `evenDavenportSystem`, `5`-divisible tail `fiveCoprimeSixTail`, dyadic Cauchy condensation, and triangle-free covering counterexamples with `coprimeBonferroniBound S < K` for every $K \in \mathbb{Q}$ |
| [`ClusterBonferroniBound.lean`](ClusterBonferroniBound.lean) | Unrestricted $|S| \le 3$ proof, Newton identity and two-stage symmetric-polynomial monotonicity, single-heavy-cluster decomposition, and arbitrary-$\omega(L)$ `HubPlusCoprimeTail` theorem |
| [`MinModulusSixStabilization.lean`](MinModulusSixStabilization.lean) | Sharp non-covering bounds $36$ ($a = 0$) and $40$ ($a = 1$), closed-form CRT congruences via $2 \cdot 23 \equiv 1 \pmod{45}$, and all-$a$ proof of `uncoveredCount (45 * 2^a) (minModSixChainSystem a) = 52` for $a \ge 3$ |
| [`Questions.lean`](Questions.lean) | `#frontier` registrations of the five settled propositions and the two open minimum-modulus questions (`SmoothMinSixNoFiniteCovering` and `SmoothCoveringNoMinModulusNine`) |
