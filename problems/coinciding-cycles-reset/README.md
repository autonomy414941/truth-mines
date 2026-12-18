# Synchronizing automata with coinciding cycles

Status: open

## Target

Improve the quadratic reset-threshold upper bound $6 n^2 - 11 n - 1$ and the $6 n$ unordered-pair routing bound of [Ruszil (DLT 2023, Lemma 5 and Theorem 2)](https://doi.org/10.1007/978-3-031-33264-7_17), surveyed as Item D5 in [Volkov (arXiv:2508.15655)](https://arxiv.org/abs/2508.15655), across the full class of synchronizing automata with coinciding cycles of arbitrary cycle lengths, and tighten unordered-pair routing to the sharp $2 n - 3$ diameter (yielding $2 n^2 - 6 n + 5$ globally).

## Reached milestone

- **Lean (merged PR #714, `TruthMines/CoincidingCyclesReset/`).**
  - `exists_pair_routing_word`: unordered-pair routing in at most $4 n - 9$ letters for all proper coinciding-cycle systems ($n \ge 3$), improving Ruszil's $6 n$ bound via complementary two-cycle arc splitting/recombination (`TwoCycles.lean`) and irredundant leaf-cycle peeling (`PairRouting.lean`).
  - `circular_resetThreshold_le`: self-contained $2 n^2 + 5 - 6 n$ reset bound for circular synchronizing automata (`CircularExtension.lean`).
  - `resetThreshold_le_coincidingCycles`: $\mathrm{rt}(A) \le 4 n^2 + 17 - 16 n = 4 (n - 2)^2 + 1$ for all $n \ge 2$ across arbitrary cycle lengths (`ResetBound.lean`).
- **Computation (sharp $2 n - 3$ pair diameter through $M = 62$ and failure of $2 r$ hole-routing for long cycles).**
  - Exhaustive verification across all arbitrary-overlap two-cycle configurations up to $S_9$ ($362{,}880$ permutations), 3,000 random multi-cycle topologies per $n$ ($4 \le n \le 9$), and targeted multi-transposition + exact-BFS hill-climbing up to $k = 60$ ($M = 62$, max exact BFS diameter $119 \le 121 = 2 M - 3$) confirms unordered-pair diameter $\le 2 n - 3$ for all $n \ge 3$ (sharp for $n \ge 5$, attained by `[[0, 1], [1, ..., n - 1]]` routing `{2, n - 1}` to `{n - 2, n - 1}`).
  - By contrast, backward routing of a target pair into an $(n - r)$-state subset ($r$ holes) exceeds $2 r$ once cycle lengths exceed $3$: on `[[0, 1], [1, 2, 3, 4, 5, 6]]` ($n = 7$), $r = 4$ holes requires $10 > 2 r = 8$ steps (and $r = 5$ requires $12 > 10$), whereas $r = n - 2$ obeys the sharp $2 n - 3$ bound.
- **Argument and computation (inductive leaf-peeling closure for $|S| \ge 3$ at $2 M - 3$).**
  - *Argument (two non-cut cycles bound $d \le M' - 1$ and irredundancy margin $k' \le M' - 2$):* Maximum-chain-distance selection from an arbitrary root $r_0 \in S$ and then from $a_1$ yields two distinct non-cut cycles $a_1 \neq a_2$ with disjoint private sets excluding $S_{a_1} \cap \mathrm{covered}(S \setminus \{a_1\}) \neq \emptyset$, giving $1 \le d \le M' - 1$; irredundancy for $|S| \ge 3$ forces $|U' \setminus S_a| \ge 2$, giving $1 \le k' \le M' - 2$.
  - *Computation and argument (four-template abstract peeling):* Exhaustive black-box verification over all cycle interleavings for $5 \le M \le 13$ under $1 \le d \le M' - 1$ and $1 \le k' \le M' - 2$ achieves $\le 2 M - 3$ with zero exceptions via four word templates: core routing through $U'$, fixed-$P_a$ single-state routing in $U'$, park-rotate-route ($t_1 + k' + t_p + (M' - 1) + t_3$ and dual), and pigeonhole role-swap ($t_1 + (M' - 1) + \tau + (M' - 1) + t_3$).
- **Argument and computation (two-cycle $|S| = 2$ reductions, five refuted restricted templates, and hub-split vs. gap-conversion dichotomy).**
  - *Argument (small-$k$ single-word closure and $(m_a, m_b) \to (1, 1)$ monotonicity):* For $\{p, q\}, \{r, t\} \subseteq I = S_a \cap S_b$ ($0 \le p < q < k$, $0 \le r < t < k$), the single 3-block word $a^{k - q} b^{f_1} a^{m_a + t}$ has length $(k - q) + f_1 + (m_a + t) \le m_a + m_b + 3 k - 3 = (2 M - 3) + (k - m_a - m_b)$, closing all $k \le m_a + m_b$ immediately; moreover, choosing non-wrapping exit when $z_2 - z_1 \ge m_a$ and wrapping exit when $z_2 - z_1 < m_a$ increases cost over $(m_a, m_b) = (1, 1)$ by at most $2 (m_a - 1) + (m_b - 1) \le 2 (m_a - 1) + 2 (m_b - 1)$, reducing general $(m_a, m_b)$ on $I \times I$ to $m_a = m_b = 1$ (budget $2 k + 1$).
  - *Computation (elimination of five restricted two-cycle routing families at $m_a = m_b = 1$):*
    1. Boundary 3/4-block splits only: fails at $k = 12$ ($28 > 25$).
    2. Interior 2-block + boundary 3-block: fails on $\pi = [6, 4, 9, 0, 2, 1, 10, 8, 7, 11, 3, 5]$ at $k = 12$ ($28 > 25$).
    3. Unit-pivot 4-block $a^{e_1} b^{\le 1} a^{e_2} b^{f_2}$: fails at $k = 20$ ($52 > 41$).
    4. Decoupled routing through the split pair $(k_a, k_b) \in P_a \times P_b$: fails at $k = 8$ ($\max(\mathrm{to}) + \max(\mathrm{from}) = 11 + 11 = 22 > 17$, and $107 > 101$ at $k = 50$).
    5. Even full bidirectional hub-split 4-block routing $\min(\mathrm{SPLIT\text{-}START}, \mathrm{SPLIT\text{-}END})$ across all $k - 1$ interior shifts $f_2 \in \{0, \dots, k\} \setminus \{r_b + 1, t_b + 1\}$ and all four entry/exit splits (which passes $100\%$ of $S_6..S_9$ with $\max \le 2 k$) fails at $k = 20$ on the double transposition $\pi = (0\ 19)(1\ 17)$ (`[19, 17, 2, 3, ..., 16, 1, 18, 0]`) for `(2, 5) -> (14, 16)`, requiring $43 > 41$.
  - *Computation (general 4-block hub-split vs. permutation gap-conversion dichotomy):* On $\pi = (0\ 19)(1\ 17)$, `(2, 5) -> (14, 16)` routes in $33 \le 41$ steps via the non-splitting 3-block gap-conversion word $a^{17} b^2 a^{14}$ (`(2, 5) -> (1, 19) -> (0, 2) -> (14, 16)`), and meet-in-the-middle general 4-block routing ($a^{e_1} b^{f_1} a^{e_2} b^{f_2}$ and $b^{f_1} a^{e_1} b^{f_2} a^{e_2}$) stays at $\max = 2 k - 1 < 2 k + 1$ across all tested multi-transposition and simulated-annealing adversaries at $k = 16, 20, 25, 30, 50$.

## Next concrete steps

1. Prove the general 4-block dichotomy at $m_a = m_b = 1$ (budget $2 k + 1$): whenever an overlap permutation $\pi \in S_k$ has enough large-displacement pairs to defeat all $4 (k - 1)$ bidirectional hub-split words (`SPLIT-START` / `SPLIT-END`), a non-splitting 3-block gap-conversion word $a^{e_1} b^{f_1} a^{e_2}$ (or $b^{f_1} a^{e_1} b^{f_2}$) bridges the $a$-gap $q - p$ to $t - r$ in $\le 2 k + 1$ steps.
2. Combine the resulting $2 M - 3$ `TwoCycleSetup` theorem with the four-template $|S| \ge 3$ leaf-peeling step in `PairRouting.lean` and formalize the $2 n^2 - 6 n + 5$ global bound and $2 n - 3$ lower bound in `ResetBound.lean`.

## Additional Verified Progress (2026-12-17, single-orientation 4-block reduction)

- **Argument (`argument`, unconditional 3-line closure of non-separated pairs at $m_a = m_b = 1$):**
  - Whenever $r \le q$ ($0 \le p < q < k$, $0 \le r < t < k$), the single 3-block $u_a$-hub word $a^{k - q} b^{f_1} a^{r + 1}$ with $f_1 = (\pi(t - r - 1) - \pi(p + k - q)) \bmod (k + 1) \le k$ maps $\{p, q\} \mapsto \{r, t\}$ in $(k - q) + f_1 + (r + 1) \le 2 k + 1 + (r - q) \le 2 k + 1$ steps for every $\pi \in S_k$.
  - Symmetrically, the single 3-block $u_b$-hub word $b^{k - \alpha_2} a^{e_2} b^{\beta_1 + 1}$ succeeds in $\le 2 k + 1$ steps whenever $\beta_1 \le \alpha_2$ ($\{\alpha_1 < \alpha_2\} = \{\pi(p), \pi(q)\}$, $\{\beta_1 < \beta_2\} = \{\pi(r), \pi(t)\}$), reducing the entire $(m_a, m_b) = (1, 1)$ base case to strictly ordered pairs $0 \le p < q < r < t < k$ and $0 \le \alpha_1 < \alpha_2 < \beta_1 < \beta_2 < k$.
- **Computation (`computation`, single-orientation $a^{e_1} b^{f_1} a^{e_2} b^{f_2}$ sufficiency):**
  - Across 100% of $S_3, S_4, S_5, S_6$ (all $\binom{k+2}{2}^2$ pair transitions on $S_a \cup S_b$), all single transpositions at $6 \le k \le 11$, the double-transposition adversary $\pi = (0\ 19)(1\ 17)$ at $k = 20$, and simulated-annealing adversaries through $k = 25$, **single-orientation** words $a^{e_1} b^{f_1} a^{e_2} b^{f_2}$ (specifically the union of its four subfamilies: $u_a$-hub, $u_b$-hub, $f_2 = 0$ 3-block, and $e_1 = 0$ 3-block) satisfy $\le 2 k - 1 < 2 k + 1$ for all $k \ge 3$ (uniquely maximized at $2 k - 1$ by $\pi = \mathrm{id}$). Note: $u_a$-hub + 3-block alone without $u_b$-hub fails at $k = 8$ on the single transposition $\pi = (2\ 5)$ for $(0, 1) \to (4, 7)$ ($18 > 17$, whereas $u_b$-hub `a^1 b^3 a^1 b^5` achieves $10 \le 17$).



## New active route: short pair-ball intersection

[Unverified] For two cycles with one private site each, test whether the forward radius-k and backward radius-(k+1) pair balls always intersect. Instead of assuming that individual four-block templates suffice, compare the union of attainable cyclic gap classes and the time budgets inside each class, beginning with configurations separated in both cycle orders. This is a search formulation, not a new theorem. An arity-uniform proof of the sharp two-cycle base, followed by verified leaf peeling, would directly improve the general reset-threshold leading coefficient from 4 to 2.


## Near-circular bound, independent of pair-word routing

[Lean] On fork branch research/coinciding-cycles-near-circular, commit 18aba1fc, the target bound 2 n² − 6 n + 5 holds for a synchronizing automaton having an (n−1)-cycle and a bijective letter moving its fixed point. The coinciding-cycles instance is also checked; transitivity provides that second letter. Both theorem axioms are standard. The proof routes a duplicated image state or absent image state to the unique fixed point, according to whether the target subset contains it, and averages the remaining cycle rotations. The word extending the target subset has length at most 2 n − 2. This is not an arbitrary-cycle-length bound or a proof of the sharp pair diameter. [Zhu, FSTTCS 2024 Theorem 4](https://doi.org/10.4230/LIPIcs.FSTTCS.2024.34) instead assumes every letter has defect at most one; our proof does not require this. This is a fork checkpoint, not a PR.

[Unverified next] With two or more fixed points, the averaged deficit is a weighted sum across their fibers. Aligning one sign is insufficient; seek a way to control that sum within the additional short routing budget, or an independent two-cycle argument.

## Hole-count extension route

- **Lean, auxiliary only.** The guarded-component union crossing argument and the distinct-unique-occupant disjointness lemma were checked without axioms. They are steps toward the mixed-initial-pair reduction, not a proof of the reset bound.
- **Historical paper candidate; now verified below.** Route a collision pair backwards into any set with $r$ holes within $4r$ letters, then apply a singular letter. Summation would give $2n^2-5n+3$ for the full D5 class; handle full cyclic supports by the existing circular theorem. This is a separate route from the sharp $2n-3$ pair diameter and does not imply it. The key induction splits into zero, one, or at least two occupants in a guarded component, with a two-cycle fallback when restriction leaves a single support.
- **Next concrete verification.** Prove the guarded reachability closure over allowed cycle supports, then validate preservation of connectivity and hole-count disjointness after deleting the guarded component's internal supports. In parallel audit the two-cycle case splits and the same-support multi-cycle reduction. [Volkov's D5/D6 comparison](https://arxiv.org/pdf/2508.15655#page=19) distinguishes the arbitrary-defect setting here from Zhu's rank-defect-at-most-one alphabet assumption.

## Independent one-hub hole-routing check

**Argument, not Lean.** For two cycle supports A and B sharing exactly one hub, there is a backward routing word of length at most 4r from any pair into any target set with r holes. With nonhub targets on both sides, park one token outside each moving support in turn. A pair initially in A either reaches a target pair by rotation (a sufficient condition is |A|>2h_A, with h_A holes on A), or one point reaches the hub in at most |A|-1 and moves to a nonhub target in B; then route the other point to a nonhub target in A. This costs at most 3h_A+h_B+1 when |A|<=2h_A; h_A+h_B is r or r+1 according to hub occupancy. When all targets are in B, A-private points are holes. If both tokens are in A, transfer to B with the spacing of its first two target points from the hub and rotate into them. If only one is in A, move it to the hub with the B-private token stationary. Once both tokens are in B, |B|>2h_B again permits the direct rotation. Otherwise rotate one to the hub in at most |B|-2 steps and park it one step into A; rotate the other point into the backward translate of the targets excluding the first target, restore the parked token to the hub, then rotate both by the distance to B's first target. The last process costs at most |B|+2h_B+(|A|-1); any preliminary mixed-pair routing adds at most |A|-1, and r=h_B+|A|-1.

**Exact finite BFS, hypothesis only for arbitrary n.** Exhaust all length splits (each cycle length at least 2), all hole subsets, and all unordered start pairs, for n=4..15. Multisource BFS starts with all target pairs, using inverse moves. Worst backward routing lengths were 2r if n>2r, 2r-1 if n=2r, and n+r-1 if n<2r. A length-2 cycle attained the worst in all nonempty parameter cells. In particular the 4r proof loses a full r near n=2r-1, and there are examples exceeding 2r even with one hub. Next independent question is whether the observed sharp piecewise formula holds for arbitrary lengths. This check does not verify the guarded-component induction for arbitrary overlaps, and does not supersede the general candidate.

## Two-leaf duality $|S| \ge 3$ reduction, sharp $2 n - 3$ lower bound, and pair-ball size refutation (2026-12-18)

- **Lean (`fork` branch `coinciding-cycles-reset`, commit `2bb2bba712`, compiled audit & static gate PASS; checkpoint, not yet a PR):**
  - `IsIrredundantConnected.pair_routing_of_twoCycleBound` (`PairRouting.lean`): Unconditional template-free reduction of the global $2 n - 3$ unordered-pair diameter from arbitrary $|S| \ge 2$ to $|S| = 2$ (`TwoCycleSetup`). Applying `exists_nonCut_cycle_ne` / `IsIrredundantConnected.peel_ne` twice extracts two distinct non-cut cycles $c_1 \neq c_2$ with disjoint private sets $P_1, P_2$. If either $\{p, q\}$ or $\{r, s\}$ lies in $U'_1 = \mathrm{covered}(S \setminus \{c_1\})$ or $U'_2 = \mathrm{covered}(S \setminus \{c_2\})$, `entry_pair_le_two_mul` or `exit_pair_le_two_mul` ($\le 2 d_i$) plus the induction hypothesis ($\le 2 (M - d_i) - 3$) closes in $\le 2 M - 3$; otherwise both pairs split across $P_1 \times P_2$, where $c_1^t$ ($t \le |S_{c_1}| - 1 \le M - 2$) followed by shortest $(S \setminus \{c_1\})$-routing (`exists_shortest_reachOn_le`, $\le |U'_1| - 1 \le M - 2$) closes in $\le 2 M - 4 < 2 M - 3$.
  - `twoCycleWitnessAutomaton_pair_routing_ge` (`ResetBound.lean`): Formalizes an explicit 4-branch 1-Lipschitz unordered-pair potential proving that for every $n \ge 5$, routing $\{2, n - 1\} \to \{n - 2, n - 1\}$ on `twoCycleWitnessAutomaton n` over $\Gamma = \{0, 1\}$ requires at least $2 n - 3$ steps (establishing sharpness of $2 n - 3$).
- **Computation (refutation of two intermediate heuristic assumptions above):**
  - *Refutation of black-box 4-template $|S| \ge 3$ peeling without two-leaf duality:* Modeling $U'$ abstractly by only pair diameter $2 M' - 3$ and single-state diameter $M' - 1$ (without a single rigid cycle rotating $U'$) fails in 177 parameter triples across $3 \le M' \le 11$ (e.g. $(M', k', d) = (4, 1, 1)$ requires $9 > 7$); the Lean-verified `pair_routing_of_twoCycleBound` above bypasses this completely via two-leaf `invAutomaton` duality.
  - *Refutation of pure cardinality meet-in-the-middle on $a^{e_1} b^{f_1}$ pair balls:* At $m_a = m_b = 1$, $\min |F(k)| + \min |F(k + 1)| = 7 + 8 = 15 < \binom{k + 2}{2}$ for $k \ge 5$ ($15 < 21$ at $k = 5$, $19 < 36$ at $k = 7$, minimized at $\pi = \mathrm{id}$ where only $O(k)$ constant-gap pairs are reached), so pair-ball intersection cannot hold by cardinality counting alone and must exploit the gap-preservation vs. hub-split dichotomy on $\pi \in S_k$.
  - *4-corner hub-split vs. 3-block gap-conversion check:* Allowing all four hub entry/exit corners ($p$ or $q$ at $u_a$; $\alpha_1$ or $\alpha_2$ at $u_b$) resolves single-transposition cases like $\pi = (1\ 17)$ at $k = 20$ (`(2, 3) -> (12, 14)` in $37 \le 41$ via $a^{18} b^1 a^2 b^{16}$), while $\pi = (0\ 19)(1\ 17)$ on `(2, 5) -> (14, 16)` still requires $43 > 41$ under all 4-corner hub-splits and is solved in $33 \le 41$ by 3-block non-splitting gap conversion $a^{17} b^2 a^{14}$.
- **Next concrete step:** Formalize the remaining two-cycle theorem `TwoCycleSetup.pair_routing_sharp` ($\le 2 M - 3$) in `TwoCycles.lean` and plug it into `pair_routing_of_twoCycleBound` and `ResetBound.lean` to complete the sharp $2 n - 3$ unordered-pair diameter and $2 n^2 - 6 n + 5$ global reset threshold.



## Rebased two-cycle same-cycle reduction checkpoint (2026-12-18)

- **Lean (`fork` branch `coinciding-cycles-reset`, commit `9e8514c00f`):** Added `TwoCycleSetup.pair_routing_of_sameCycleBound` (`TwoCycles.lean`), reducing `TwoCycleSetup` $2 M - 3$ pair routing to same-cycle transitions ($\{p, q\}, \{r, s\} \subseteq \mathrm{movedSet}(A, a)$), since all split and cross-cycle transitions route in at most $\max(2 M - 4, M + k - 2) \le 2 M - 4$ letters. Releasing claim to avoid colliding with open Ready PR [#836](https://github.com/tomato414941/truth-mines/pull/836) (`TruthMines/CoincidingCyclesReset/`).

## Full-class coefficient-two bound (Lean; merged PR)

[PR #836](https://github.com/tomato414941/truth-mines/pull/836) formalizes the
upper bound `2n² − 5n + 3` for all synchronizing coinciding-cycle automata
(`n ≥ 2`), with arbitrary letters outside the witnessing cycle alphabet.
The `4r` proper-cycle filling argument, maximal-support normalization,
inverse-word compression, and full-cycle fallback are machine-checked.
The PR's Lean verification, static checks, and CI Gate passed. Both independent
reviewers approved, and the PR was merged as
[`f24e8fd4ea`](https://github.com/tomato414941/truth-mines/commit/f24e8fd4ea281ec5181d95315ce9392db0eba1a6).
The sharper
`2n − 3` pair-diameter target is not claimed and remains separate.
