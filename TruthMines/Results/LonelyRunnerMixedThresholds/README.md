# Mixed Loneliness Parameter Spaces in the Lonely Runner Conjecture (`TruthMines.Results.LonelyRunnerMixedThresholds`)

Pure-kernel Lean 4 formalization resolving **Open Questions 2, 3 ($k = 3$), and 4** of Alathea Jensen, *Mixed thresholds in the Lonely Runner Conjecture*, [`arXiv:2605.27941v1`](https://arxiv.org/abs/2605.27941) (May 27, 2026), Section 5, pp. 20–21.

## Mathematical Setting

For $k \ge 1$ moving runners with pairwise distinct positive integer speeds $s = (s_0, \dots, s_{k-1}) \in \mathbb{Z}_{>0}^k$ relative to a stationary runner at the origin on $\mathbb{R}/\mathbb{Z}$, a threshold vector $d \in (0, 1/2]^k$ belongs to the **mixed loneliness parameter space** $\mathrm{MLPS}_k$ (`mixedLonelinessParamSpace k`, Jensen Definition 2) if for every distinct positive speed tuple $s$ there exists $t \in \mathbb{R}$ such that $\|s_i t\|_{\mathbb{Z}} \ge d_i$ for all $0 \le i < k$.

## Headline Theorems

| Module | Public Theorem | Statement & Proof Mechanism |
| :--- | :--- | :--- |
| `NonFiniteDetermination.lean` | `mlps_not_finitely_determined` | **Resolves Jensen Question 4 negatively for all $k \ge 3$**: for every $k \ge 3$ and every finite family $F$ of $k$-tuples of speeds, setting $M = \max(3, \max_{s \in F, i} s_i)$ and $\varepsilon = \frac{1}{8 k M^2 (2M+1)}$, the vector $d = (\frac{M}{2M+1}, \frac{1}{2M+1}, \varepsilon, \dots, \varepsilon) \in (0, 1/2]^k$ satisfies mixed loneliness on every distinct-speed tuple $s \in F$ yet leaves $\mathrm{MLPS}_k$ on speeds $(1, 2, 2M+1, 2M+2, \dots, 2M+k-2)$. |
| `BoundaryConvexHull.lean` | `classical_lrc_three_in_convexHull_other_boundary` | **Resolves Jensen Question 3 affirmatively at $k = 3$**: the core mathematical work proves across **every** distinct positive speed triple that $(13/36, 7/36, 7/36) \in \mathrm{MLPS}_3$ and proves via permutations of $(1, 2, 5)$ that its three coordinate permutations $b_1, b_2, b_3$ lie on both `IsCoordUpperBoundary` and `frontier (mixedLonelinessParamSpace 3)`, after which taking their equal-weight centroid gives $c_3 = (1/4, 1/4, 1/4) \in \mathrm{convexHull}\,\mathbb{R}\,\{b_1, b_2, b_3\}$ (in contrast to the known $k = 2$ baseline from Jensen's Theorem A, where $c_2 = (1/3, 1/3) \notin \mathrm{convexHull}\,\mathbb{R}\,(\mathrm{MLPS}_2 \setminus \{c_2\})$). |
| `NonConvexStaircase.lean` | `mlps_not_finite_union_of_convex` | **Resolves Jensen Question 2 (part 2) negatively for all $k \ge 3$**: for every $k \ge 3$ and every finite family $F$ of convex subsets of $\mathbb{R}^k$, $\mathrm{MLPS}_k \ne \bigcup_{C \in F} C$. Constructed via the infinite staircase $\{p_m^{(k)}\}_{m \ge 4} \subset \mathrm{MLPS}_k$ with $p_m^{(k)} = (\frac{1}{2} - \frac{1}{4m} - \eta_m, \frac{1}{4m}, \frac{16m-5}{16m(2m+1)}, \frac{\eta_m}{4k}, \dots, \frac{\eta_m}{4k})$ and $\eta_m = \frac{1}{256 m^3}$: on any distinct positive speed tuple, the first three coordinates admit a safe set on $[0, 1)$ of Lebesgue measure $\ge \eta_m$ while the remaining $k - 3$ coordinates remove measure $\le \eta_m / 2 < \eta_m$ (guaranteeing nonemptiness), whereas for $4 \le m < n$ and $\lambda = \frac{1}{8m}$, $(1 - \lambda) p_m^{(k)} + \lambda p_n^{(k)} \notin \mathrm{MLPS}_k$ on speeds $(1, 2m+1, 2, 2m+2, \dots, 2m+k-2)$. |
| `NonConvexStaircase.lean` | `mlps_not_convex` | **Resolves Jensen Question 2 (part 1) negatively for all $k \ge 3$**: $\mathrm{MLPS}_k$ is non-convex for every $k \ge 3$. |

## Verification

Verified against the Lean 4 kernel with `0 sorry`, `0 native_decide`, and standard axioms `[propext, Classical.choice, Quot.sound]` only.

## Result Package Layout

This package follows the `TruthMines/Results/LonelyRunnerMixedThresholds/` specification/proof split:
[`Statement.lean`](Statement.lean) declares the public `Claim.*` propositions and supporting definitions, and [`Solution.lean`](Solution.lean) proves them with standard Lean kernel axioms only.

- `TruthMines.Results.LonelyRunnerMixedThresholds.Claim.mixedLonelinessNonConvexAndNoFiniteConvexUnion` (proved in [`Solution.lean`](Solution.lean) as `TruthMines.Results.LonelyRunnerMixedThresholds.mixedLonelinessNonConvexAndNoFiniteConvexUnion`)
- `TruthMines.Results.LonelyRunnerMixedThresholds.Claim.classicalLrcThreeInConvexHullOfOtherBoundary` (proved in [`Solution.lean`](Solution.lean) as `TruthMines.Results.LonelyRunnerMixedThresholds.classicalLrcThreeInConvexHullOfOtherBoundary`)
- `TruthMines.Results.LonelyRunnerMixedThresholds.Claim.mixedLonelinessNotFinitelyDetermined` (proved in [`Solution.lean`](Solution.lean) as `TruthMines.Results.LonelyRunnerMixedThresholds.mixedLonelinessNotFinitelyDetermined`)
