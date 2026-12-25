# Improved Quadratic Reset Threshold for Synchronizing Automata with Coinciding Cycles

## Problem and Prior Bounds

Let $A = (Q, \Sigma, \delta)$ be a synchronizing deterministic finite automaton on $n = |Q|$ states.
The repository predicate `HasCoincidingCycles` uses the following conditions on a
witnessing subalphabet $\Gamma \subseteq \Sigma$:

1. Each letter $a \in \Gamma$ acts as a single cycle of length $|S_a| \ge 2$ on its moved set
   $S_a = \{q \in Q \mid \delta(q, a) \neq q\}$ and fixes $Q \setminus S_a$ pointwise.
2. Whenever $S_a \cap S_b \neq \emptyset$ for $a, b \in \Gamma$, the intersection $S_a \cap S_b$ is a
   contiguous arc along the cycle of $a$ and also a contiguous arc along the cycle of $b$ (not necessarily
   traversed in the same relative order).
3. The restriction of $A$ to $\Gamma$ is strongly connected on $Q$.

This model includes the proper-cycle setting of
[Ruszil (DLT 2023)](https://doi.org/10.1007/978-3-031-33264-7_17)
but also allows a singleton witnessing alphabet and full-support cycles.
[Volkov's survey](https://arxiv.org/pdf/2508.15655#page=19), item D5, specifies
more than one witnessing letter. Ruszil's original overlap condition and
[thesis, Observation 2](https://ruj.uj.edu.pl/server/api/core/bitstreams/65342bff-04bc-4ace-aa9b-9138a03adf52/content#page=37)
exclude full-support witnessing cycles.

In Ruszil's setting, Lemma 5 gives an unordered-pair routing bound of $6n$,
and Theorem 2 gives the reset-threshold upper bound
$\operatorname{rt}(A)\le 6n^2-11n-1$. The routing comparison in this
repository is only for proper witnessing cycles. In the broader model, a
singleton witnessing alphabet consisting of a four-cycle is allowed;
its powers cannot send an adjacent pair to an opposite pair. A singular
letter outside the witnessing alphabet (for example, a constant letter)
can make the automaton synchronizing without fixing this routing failure.

Concurrent formalizations for restricted cycle lengths treated transpositions ($|S_a| = 2$) or cycles of
length at most $3$, leaving general cycle lengths in Ruszil's class at $6 n^2 - 11 n - 1$.

## Main Results

### Leading-coefficient-two reset bound

For the repository model, with arbitrary letters outside the witnessing cycle subalphabet
and no restriction on their deficiencies, [`CoefficientTwo.lean`](CoefficientTwo.lean) proves

$$\operatorname{rt}(A) \le 2n^2-5n+3 \qquad (n\ge 2).$$

The public Lean theorem is `coinciding_cycles_reset_threshold_coefficient_two` in [`Solution.lean`](Solution.lean) (specified as `Claim.coinciding_cycles_reset_threshold_coefficient_two` in [`Statement.lean`](Statement.lean)).
The prior project bound $4(n-2)^2+1$ is still tighter at $n=3$; the new
bound is strictly tighter for every $n\ge 4$. This is a reset-threshold
improvement, not an improvement of the arbitrary unordered-pair diameter
to $2n-3$, nor a proof of the Černý conjecture for the class.

Let $S$ be a target subset with **at least two states** and $r=n-|S|$ holes.
For proper witnessing cycles, the core lemma sends any pair of distinct states
into $S$ in at most $4r$ cycle letters. It retains one letter per maximal
support and uses two-cycle routing for leaf reductions. For pairs starting on
the same support, shortest routes to two occupied points yield a path, a Y,
or a triangle, including the case where one cycle of an initial path is replaced.

To compress $S$ in the **original automaton** $A$, choose a letter $c$ of
$A$ that merges distinct states $p,q$. Apply the filling lemma in the inverse
automaton to send $p,q$ into $S$ by a word $w$. Reading the reversed word
$w^{\mathrm{rev}}$ in $A$ puts $p,q$ in the image of $S$; appending $c$
strictly decreases the image cardinality. The resulting word
$w^{\mathrm{rev}}c$ acts on $A$ and has length at most $4r+1$.
The inverse automaton is used only for filling, not for compression.
Starting with one merging letter and summing over $1\le r\le n-2$ gives
the stated bound. If a cycle moves all states, the existing circular
bound suffices instead.

A related theorem of [Zhu (FSTTCS 2024, Theorem 4)](https://doi.org/10.4230/LIPIcs.FSTTCS.2024.34)
assumes every letter has image size at least $n-1$. Its smaller bound on
that class does not apply to the arbitrary-deficiency letters allowed here.

The original formalization established an improved unordered-pair routing and reset-threshold bound across the
proper-cycle model for pair routing and the broader repository model for reset thresholds:

- **Unordered-pair routing (`exists_pair_routing_word` in `PairRouting.lean`)**: If $n \ge 3$ and every
  $a \in \Gamma$ is a proper cycle ($|S_a| < n$), then for any distinct pairs $\{p, q\}$ and $\{r, s\}$ there
  is a $\Gamma$-word $w$ of length at most
  $$4 n - 9$$
  such that $\delta(\{p, q\}, w) = \{r, s\}$, strictly improving Ruszil's $6 n$ bound for every $n \ge 3$.
- **Earlier reset-threshold bound (`resetThreshold_le_coincidingCycles` and
  `resetThreshold_le_coincidingCycles_of_nonempty` in `ResetBound.lean`)**: Every synchronizing $n$-state
  automaton $A$ ($n \ge 2$, or equivalently $\Gamma \neq \emptyset$) with coinciding cycles satisfies
  $$\operatorname{rt}(A) \le 4 n^2 + 17 - 16 n = 4 (n - 2)^2 + 1,$$
  matching the exact threshold $1$ at $n = 2$. On Ruszil's class this improved $6 n^2 - 11 n - 1$ for all $n \ge 3$
  (`coincidingCycles_bound_lt_ruszil`). The coefficient-two bound above supersedes this bound for $n\ge4$.
- **Circular subcase (`circular_resetThreshold_le` in `CircularExtension.lean`)**: When some $a \in \Gamma$
  moves all $n$ states, $A$ is circular and satisfies $\operatorname{rt}(A) \le 2 n^2 + 5 - 6 n$ via
  hyperplane-codimension variation detection and cyclic shift averaging (Dubuc, 1998 proves $(n - 1)^2$).
- **Non-vacuity (`twoCycleWitnessAutomaton_valid` in `ResetBound.lean`)**: For every $n \ge 3$, an explicit
  $3$-letter automaton on `Fin n` with a transposition and an $(n - 1)$-cycle sharing one state satisfies all
  hypotheses of the proper coinciding-cycles theorems.

## Proof Architecture

- `Statement.lean`: Public definitions (`HasCoincidingCycles`, `IsSingleCycle`, `movedSet`, `twoCycleWitnessAutomaton`) and closed `Claim.*` propositions.
- `Solution.lean`: Public theorems discharging every `Claim.*` proposition in `Statement.lean`.

- `CoincidingCycles.lean`: Defines `IsSingleCycle` (and proves equivalence with Volkov's subset-quantified
  formulation via `isSingleCycle_iff_exists_finset`), `HasCoincidingCycles`, single-cycle arc calculus, and
  the inverse permutation automaton `invAutomaton` on cycle subalphabets.
- `TwoCycles.lean`: Analyzes two overlapping proper cycles $a, b$ on $M = |S_a \cup S_b| \ge 3$ states. By
  complementary arc decomposition, any pair inside one cycle splits across $(S_a \setminus S_b) \times S_b$
  in at most $2 M - 5$ steps (`split_pair_le`), and any split pair reaches $\{b(u_b), v_b\}$ (the boundary of
  $S_a \cap S_b$ along $b$) in at most $2 M - 4$ steps (`from_split_pair_le`), giving $4 M - 9$ pair routing
  via `invAutomaton` duality.
- `PairRouting.lean`: Extracts a finite irredundant connected subalphabet $S \subseteq \Gamma$ covering $Q$
  and peels a maximum-distance non-cut cycle $c$ with $d = |S_c \setminus \bigcup_{x \in S \setminus \{c\}} S_x| \ge 1$
  private states. Overlapping adjacent arcs route any pair into the remaining core in at most $2 d$ steps
  (`entry_pair_le_two_mul`) and back out by `invAutomaton` symmetry in at most $2 d$ steps
  (`exit_pair_le_two_mul`), telescoping to $4 (n - d) - 9 + 4 d = 4 n - 9$.
- `CircularExtension.lean`: Bounds backward subset extension in circular synchronizing automata by tracking
  the span of centered indicator vectors inside the $(n - 1)$-dimensional zero-sum hyperplane over $\mathbb{Q}$,
  detecting a non-constant cyclic window in at most $n - 1$ steps and choosing an expanding cyclic shift in at
  most $n - 1$ further steps.
- `ResetBound.lean`: Combines an initial merging letter with $n - 2$ iterative pair-routing + merge steps of
  length $(4 n - 9) + 1 = 4 (n - 2)$ in the proper-cycle regime ($1 + 4 (n - 2)^2$), merges with the circular
  branch when $\exists a \in \Gamma,\, |S_a| = n$, proves strict improvement over $6 n^2 - 11 n - 1$, and
  constructs `twoCycleWitnessAutomaton`.

- `CoefficientTwo.lean`: Proves the proper-cycle hole-counted filling theorem using
  two-cycle routing and the path/Y/triangle reduction. It normalizes to maximal
  supports, uses inverse words to build compression words in the original
  automaton, and sums the hole-dependent costs.
