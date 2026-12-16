# Synchronizing automata with coinciding cycles

Status: parked

## Target

Improve the quadratic reset-threshold upper bound $6 n^2 - 11 n - 1$ and the $6 n$ unordered-pair routing bound of [Ruszil (DLT 2023, Lemma 5 and Theorem 2)](https://doi.org/10.1007/978-3-031-33264-7_17), surveyed as Item D5 in [Volkov (arXiv:2508.15655)](https://arxiv.org/abs/2508.15655), across the full class of synchronizing automata with coinciding cycles of arbitrary cycle lengths, and investigate further reductions toward $(n - 1)^2$.

## Reached milestone

- **Lean.** Formalized `TruthMines/CoincidingCyclesReset/` and opened Ready PR #714 (`https://github.com/tomato414941/truth-mines/pull/714`, branch `coinciding-cycles-reset`):
  - `exists_pair_routing_word`: unordered-pair routing in at most $4 n - 9$ letters for all proper coinciding-cycle systems ($n \ge 3$), improving Ruszil's $6 n$ bound via complementary two-cycle arc splitting/recombination (`TwoCycles.lean`) and irredundant leaf-cycle peeling with $2 d$ entry and $2 d$ inverse-automaton exit (`PairRouting.lean`).
  - `circular_resetThreshold_le`: self-contained $2 n^2 + 5 - 6 n$ reset bound for circular synchronizing automata via zero-sum hyperplane codimension over $\mathbb{Q}$ and cyclic shift averaging (`CircularExtension.lean`).
  - `resetThreshold_le_coincidingCycles` and `resetThreshold_le_coincidingCycles_of_nonempty`: $\mathrm{rt}(A) \le 4 n^2 + 17 - 16 n = 4 (n - 2)^2 + 1$ for all $n \ge 2$ across arbitrary cycle lengths, strictly improving $6 n^2 - 11 n - 1$ for all $n \ge 3$ (`coincidingCycles_bound_lt_ruszil`), with infinite non-vacuity witness family `twoCycleWitnessAutomaton_valid`.
- **Computation.** Exhaustive simulation across 617 two-cycle proper coinciding-cycle configurations ($3 \le n \le 9$) confirms that true unordered-pair diameter is $2 n - 3$ for $n \ge 5$ (attained by a transposition and an $(n - 1)$-cycle sharing one state), whereas subset-to-pair forward compression has worst-case sum $\sim \frac{9}{8} n^2 > (n - 1)^2$ for $n \ge 5$.
- **Argument.** Single-step backward subset extension in $O(n)$ steps fails in Class D5 (adjacent transpositions on $2 m$ states with half-collapse $c(x) = (x \bmod m) + m$ require $\Omega(n^2)$ swaps to extend $P = \{0, \dots, m - 1\}$).

## Next concrete steps (after PR #714 review, if pursuing tighter bounds toward Černý)

1. Tighten unordered-pair routing from $4 n - 9$ to the sharp $2 n - 3$ diameter (yielding $(2 n - 2)(n - 2) + 1 = 2 n^2 - 6 n + 5$ globally) by routing directly without passing through a fixed boundary hub at both leaf entry and exit.
2. Reaching $(n - 1)^2$ for arbitrary cycle lengths requires amortizing extension or compression costs across all $n - 1$ steps rather than per-step worst-case pair routing.
