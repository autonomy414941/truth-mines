# `{2, 3, 5}`-Smooth Covering Systems and Non-Chordal Cluster Bonferroni Bounds

In [*Covering systems where the prime divisors of all moduli are only $2$, $3$, or $5$*](https://arxiv.org/abs/2605.18644) (`arXiv:2605.18644v1`, May 18, 2026), Joshua Harrington, Jonah Klein, Joshua Lowrance, and Ognian Trifonov proved (Theorem 1.9) that for any finite set of distinct moduli $M = \{m_1, \dots, m_n\} \subset \mathbb{Z}_{>1}$ whose least common multiple satisfies $L = 2^a 3^b 5^c$, the asymptotic covered density of any congruence system on $M$ is bounded above by the three-term coprime inclusion-exclusion functional

$$B(M) := \sum_{i} \frac{1}{m_i} - \sum_{\gcd(m_i, m_j) = 1} \frac{1}{m_i m_j} + \sum_{\substack{\gcd(m_i, m_j) = \gcd(m_j, m_k) = 1 \\ \gcd(m_k, m_i) = 1}} \frac{1}{m_i m_j m_k}.$$

In **Open Problem 2** ([§2 and §6, Table 2](https://arxiv.org/html/2605.18644v1#S2)), they conjectured that no finite distinct covering system has minimum modulus $6$ and $L = 2^a 3^2 5 = 45 \cdot 2^a$, reporting via Gurobi integer programming (up to $35{,}738$ seconds at $a = 9$, aborting $a = 10$ after $48$ hours) that the minimum uncovered residue count modulo $45 \cdot 2^a$ equals $36, 40, 51$ for $a = 0, 1, 2$ and equals $52$ for $3 \le a \le 9$. In **Open Problem 4** (§2), they asked whether Theorem 1.9 holds without $L = 2^a 3^b 5^c$ and for less restrictive sufficient conditions, noting directly after Problem 4 that $|M| = 3$ suffices. Filip Majchrzak ([21 November 2026, `doi:10.5281/zenodo.24408596`](https://doi.org/10.5281/zenodo.24408596)) constructed complete distinct covers with a triangle-free coprime graph whose Bonferroni expression tends to $-\infty$ (§§1–3) and proved Theorem 1.9 when the coprime graph is **chordal** (§4), which includes the split-graph hub-plus-coprime-tail corollary.

## Main Formally Verified Results

* **All-$a$ Constant-$52$ Uncovered Upper Bound and Sharp $a \in \{0, 1\}$ Optima for Open Problem 2 (`uncoveredCount_minMod6ChainSystem_eq_52`, `uncoveredCount_45_ge_36`, `uncoveredCount_90_ge_40`)**:
  Constructs an explicit symbolic $(6a + 1)$-modulus distinct family `minMod6ChainSystem a` (via closed-form CRT lifting $2 \cdot 23 \equiv 1 \pmod{45}$) with minimum modulus $6$ and $\mathrm{LCM} = 45 \cdot 2^a$ leaving **exact constant $52$ uncovered residues modulo $45 \cdot 2^a$ for every $a \ge 3$**, establishing an unconditional upper bound $\le 52$ on the minimum uncovered residue count for every $a \ge 3$ (together with sharp proofs of the exact optima $36$ at $a = 0$ and $40$ at $a = 1$).
* **Non-Chordal Complete-Multipartite Cluster Bonferroni Bounds (`coveredDensity_le_bonferroni_of_pointwise_single_heavy_clusters`, `exists_two_heavy_clusters_of_bonferroni_failure`, `nonchordal_single_heavy_cluster_bonferroni`)**:
  Proves `coveredDensity S ≤ coprimeBonferroniBound S` for any partition $S = C_0 \sqcup C_1 \sqcup \dots \sqcup C_k$ into arbitrarily many cross-coprime internally non-coprime clusters satisfying $S_1(C_i) \le 1$ **pointwise** for every $1 \le i \le k$ while $S_1(C_0)$ is completely unrestricted (subsuming both the three-cluster case and the $\ell^2$ condition $\sum_{i=1}^k S_1(C_i)^2 \le 1$). Consequently (`exists_two_heavy_clusters_of_bonferroni_failure`), any failure `coprimeBonferroniBound S < coveredDensity S` on a complete multipartite coprime graph requires at least **two** distinct clusters with $S_1 > 1$. Whenever $|C_0| \ge 2$ and $|C_1| \ge 2$ (e.g., an even heavy cluster joined to multi-element odd-prime-power clusters $\{p_i, p_i^2, \dots\}$), the coprime graph contains induced $4$-cycles (`HasInducedCoprimeFourCycle S`) and is **strictly non-chordal**, extending Theorem 1.9 beyond Majchrzak's §4 chordal regime.
* **Independent Lean 4 Formalizations of Prior Results (`exists_distinct_covering_bonferroni_lt_any`, `coveredDensity_le_bonferroni_of_hub_plus_coprime_tail`, `coveredDensity_le_bonferroni_of_card_le_3`)**:
  Provides self-contained Lean 4 proofs of Majchrzak's §§1–3 triangle-free covering divergence $B(S) \to -\infty$ ([Majchrzak 2026](https://doi.org/10.5281/zenodo.24408596)), the chordal split-graph hub-plus-coprime-tail corollary (§4), and Harrington–Klein–Lowrance–Trifonov's $|S| \le 3$ bound ([HKLT, §2](https://arxiv.org/html/2605.18644v1#S2)).

## Architecture

| Module | Contents |
| --- | --- |
| [`Basic.lean`](Basic.lean) | `Congruence`, `CoversAllInt`, `IsDistinctModuli`, `coveredCount`, `uncoveredCount`, period-invariant `coveredDensity`, CRT independence `one_sub_coveredDensity_union`, and Vandermonde convolution `coprimeCliqueSum_union_of_coprime` for `coprimeBonferroniBound` |
| [`BonferroniCounterexamples.lean`](BonferroniCounterexamples.lean) | Independent formalization of Majchrzak's §§1–3 triangle-free covering divergence (`coprimeBonferroniBound S < K` for every $K \in \mathbb{Q}$) via `evenDavenportSystem` and dyadic Cauchy condensation on $5(6k+1)$ |
| [`ClusterBonferroniBound.lean`](ClusterBonferroniBound.lean) | Pointwise single-heavy-cluster theorem (`coveredDensity_le_bonferroni_of_pointwise_single_heavy_clusters`), two-heavy-cluster necessity (`exists_two_heavy_clusters_of_bonferroni_failure`), induced-$C_4$ non-chordal witness (`nonchordal_single_heavy_cluster_bonferroni`), plus independent formalizations of HKLT's $|S| \le 3$ case and the split-graph `HubPlusCoprimeTail` corollary |
| [`MinModulus6Stabilization.lean`](MinModulus6Stabilization.lean) | Sharp optima $36$ ($a = 0$, `optimal45Min6System`) and $40$ ($a = 1$, `optimal90Min6System`), and all-$a$ proof of `uncoveredCount (45 * 2^a) (minMod6ChainSystem a) = 52` for every $a \ge 3$ |
| [`Statement.lean`](Statement.lean) | Public definitions and the six headline `Claim.*` propositions |
| [`Solution.lean`](Solution.lean) | Kernel-checked proofs of all six headline claims |

## Open Questions (Retired Legacy Declarations)

Two unproved open minimum-modulus questions from the retired `Questions.lean` workflow are omitted from `Statement.lean`: `SmoothMin6NoFiniteCovering` and `SmoothCoveringNoMinModulus9`.
