# Synchronizing automata with coinciding cycles

Status: open

## Target

Improve the quadratic reset-threshold upper bound $6 n^2 - 11 n - 1$ and the $6 n$ unordered-pair routing bound of [Ruszil (DLT 2023, Lemma 5 and Theorem 2)](https://doi.org/10.1007/978-3-031-33264-7_17), surveyed as Item D5 in [Volkov (arXiv:2508.15655)](https://arxiv.org/abs/2508.15655), across the full class of synchronizing automata with coinciding cycles of arbitrary cycle lengths, and tighten unordered-pair routing to the sharp $2 n - 3$ diameter (yielding $2 n^2 - 6 n + 5$ globally).

## Reached milestone

- **Lean (merged PR #714, `TruthMines/CoincidingCyclesReset/`).**
  - `exists_pair_routing_word`: unordered-pair routing in at most $4 n - 9$ letters for all proper coinciding-cycle systems ($n \ge 3$), improving Ruszil's $6 n$ bound via complementary two-cycle arc splitting/recombination (`TwoCycles.lean`) and irredundant leaf-cycle peeling (`PairRouting.lean`).
  - `circular_resetThreshold_le`: self-contained $2 n^2 + 5 - 6 n$ reset bound for circular synchronizing automata (`CircularExtension.lean`).
  - `resetThreshold_le_coincidingCycles`: $\mathrm{rt}(A) \le 4 n^2 + 17 - 16 n = 4 (n - 2)^2 + 1$ for all $n \ge 2$ across arbitrary cycle lengths (`ResetBound.lean`).
- **Computation (sharp $2 n - 3$ pair diameter across arbitrary cycle topologies and overlap permutations).**
  - Exhaustive check across all arbitrary-overlap two-cycle configurations for $3 \le M \le 8$ (and sampled permutations at $M = 9$), 3,000 random multi-cycle topologies per $n$ ($4 \le n \le 9$), path/star/antipodal families ($3 \le n \le 10$), and hill-climbing over arbitrary overlap bijections on $S_a \cap S_b$ up to $M = 24$ ($m_a = 1, m_b \in \{1, 3\}, k \in \{20, 22\}$, max diameter $43 \le 45 = 2 M - 3$) confirms unordered-pair diameter $\le 2 n - 3$ for all $n \ge 3$ ($2, 4$ at $n = 3, 4$, and sharp $2 n - 3$ for $n \ge 5$, attained by `[[0, 1], [1, ..., n - 1]]` routing `{2, n - 1}` to `{n - 2, n - 1}`).
- **Argument and computation (inductive leaf-peeling closure for $|S| \ge 3$ at $2 M - 3$).**
  - *Argument (two non-cut cycles bound $d \le M' - 1$):* Selecting a maximum-chain-distance cycle from an arbitrary root $r_0 \in S$ gives a first non-cut cycle $a_1$; re-running maximum-chain-distance selection from root $a_1$ gives a second non-cut cycle $a_2 \neq a_1$. Their private sets $P_{a_1}$ and $P_{a_2}$ are disjoint and exclude $S_{a_1} \cap \mathrm{covered}(S \setminus \{a_1\}) \neq \emptyset$, so $|P_{a_1}| + |P_{a_2}| \le M - 1$ and picking the smaller private set guarantees $1 \le d \le M' - 1$.
  - *Argument (irredundancy margin $k' \le M' - 2$):* Whenever $|S| \ge 3$, $|U' \setminus S_a| \ge 2$ (so $1 \le k' = |S_a \cap U'| \le M' - 2$); if $U' \setminus S_a = \{z\}$, picking $b \in S \setminus \{a\}$ with $z \in S_b$ would make $\{a, b\} \subsetneq S$ cover and connect $U$, contradicting irredundancy.
  - *Computation and argument (four-template abstract peeling):* Exhaustive black-box verification over all cycle interleavings for $5 \le M \le 13$ under $1 \le d \le M' - 1$ and $1 \le k' \le M' - 2$ (assuming only $2 M' - 3$ pair routing on $U'$, $M' - 1$ single-state routing on $U'$, and $k'$-step forward/backward parking into $U' \setminus S_a$) achieves $\le 2 M - 3$ with zero exceptions via four explicit word templates: (1) core routing through $U'$, (2) fixed-$P_a$ single-state routing in $U'$ when $a^{t_1}$ and $a^{-t_3}$ share their $P_a$ state, (3) park-rotate-route ($t_1 + k' + t_p + (M' - 1) + t_3$ and its unpark dual), and (4) pigeonhole role-swap ($t_1 + (M' - 1) + \tau + (M' - 1) + t_3$ with $a^\tau(p_1) \in U'$ and $a^{-\tau}(r_1) \in U'$).
- **Argument and computation (two-cycle base case $|S| = 2$ and large-$k$ SMT audit).**
  - Pairs meeting $P_a \times P_b$ already route in $\le 2 M - 4$ steps (`from_split_pair_le` and its `invAutomaton` dual), and every ordered pair on $S_b$ of cyclic gap $1 \le d_b < L_b$ splits across $(S_a \cap S_b) \times P_b$ at the canonical index $k - \min(k, d_b)$.
  - An unbounded-integer SMT audit over arbitrary bijections $\pi$ between the $a$-order and $b$-order on $S_a \cap S_b$ reveals that testing only the two endpoint split indices on $S_b$ allows an adversarial $\pi$ at $k \gg m_a + m_b$ to force $\sim 2.5 k$ steps if routing `{p, q}, {r, s} \subseteq S_a \cap S_b` solely via `InB -> InB`; closing the $|S| = 2$ base case for all $k$ requires combining the `S_a` and `S_b` representations on $(S_a \cap S_b)^2$ or pigeonholing across interior split indices of $S_a \cap S_b$.

## Next concrete steps

1. Close the two-cycle base case `TwoCycleSetup.pair_routing` at $2 M - 3$ for arbitrary overlap bijections on $S_a \cap S_b$ (using pigeonhole over interior split indices when $k$ is large), then formalize the four-template inductive step in `PairRouting.lean` (yielding $\mathrm{rt}(A) \le 2 n^2 - 6 n + 5$ globally in `ResetBound.lean`) together with the matching $2 n - 3$ pair-diameter lower bound on `twoCycleWitnessAutomaton` for $n \ge 5$.
