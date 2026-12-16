# Synchronizing automata with coinciding cycles

Status: open

## Target

Improve the quadratic reset-threshold upper bound $6 n^2 - 11 n - 1$ and the $6 n$ unordered-pair routing bound of [Ruszil (DLT 2023, Lemma 5 and Theorem 2)](https://doi.org/10.1007/978-3-031-33264-7_17), surveyed as Item D5 in [Volkov (arXiv:2508.15655)](https://arxiv.org/abs/2508.15655), across the full class of synchronizing automata with coinciding cycles of arbitrary cycle lengths.

## Plan and verified preliminary checks

- **Computation.** Exhaustive enumeration of two-cycle proper coinciding-cycle configurations for $3 \le n \le 9$ (617 configurations up to cycle-1 relabeling across overlap permutations) and constructive word-level simulation confirm that two-step arc splitting and recombination route every unordered pair to every unordered pair in at most $4 n - 9$ letters (with true unordered-pair diameter $2 n - 3$ for $n \ge 5$, attained by a transposition and an $(n-1)$-cycle sharing one state).
- **Argument.** Backward single-step subset extension in $O(n)$ letters fails in this class: on $n = 2 m$ states with adjacent swaps and the half-collapse $c(x) = (x \bmod m) + m$, extending $P = \{0, \dots, m - 1\}$ requires transporting more than $m / 2$ states across the midpoint, costing $\Omega(n^2)$ swaps. Forward pair compression combined with irredundant leaf-cycle peeling ($2 d$ entry and $2 d$ inverse-system exit per peeled leaf of $d$ private states) gives $4 n - 9$ pair routing for all proper coinciding-cycle systems ($n \ge 3$), while hyperplane-codimension variation detection plus cyclic shift averaging gives $2 n^2 - 6 n + 5$ in the circular subcase, yielding $\mathrm{rt}(A) \le 4 n^2 - 16 n + 17$ for all $n \ge 2$.
- **Next step.** Formalize the full Lean 4 proof under `TruthMines/CoincidingCyclesReset/`.
