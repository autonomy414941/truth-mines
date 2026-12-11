---
status: active
summary: Pure-kernel lower bound R(5, 5) >= 43 (Exoo 42-vertex witness), induced 1-vertex non-extendability barrier, sharp N = 41 circulant ceiling (exhaustive N = 42, 43 circulant refutation), and McKay-Radziszowski / Angeltveit-McKay N = 49 and N = 46 excess-partition reductions in TruthMines.DiagonalRamseyFiveFive.
---

# Diagonal Ramsey Number R(5, 5)

Checked on 2026-12-11. The two-color diagonal Ramsey number $R(5, 5)$ is the
smallest integer $n$ such that every simple $n$-vertex graph contains either a
$5$-clique or a $5$-independent set. Its exact value remains open in the
four-value interval $R(5, 5) \in \{43, 44, 45, 46\}$: Geoffrey Exoo established
$R(5, 5) \ge 43$ in 1989 via a $42$-vertex modification of a $\mathbb{Z}_{43}$
cyclic coloring (*J. Graph Theory* **13**(1) (1989), 97–98), and Vigleik
Angeltveit and Brendan D. McKay tightened the upper bound from $48$ to
$R(5, 5) \le 46$ (*J. Graph Theory* **112**(3) (2026), 198–208,
[arXiv:2409.15709v2](https://arxiv.org/abs/2409.15709)).

`TruthMines.DiagonalRamseyFiveFive` formalizes the exact small Ramsey ladder
($R(3, 3) = 6$, $R(3, 4) = 9$, $R(4, 4) = 18$, $R(3, 5) = 14$, and
$R(4, 5) \ge 25$), certifies Exoo's $42$-vertex lower bound $R(5, 5) \ge 43$ in
the pure Lean 4 kernel, refutes first-pass symmetry and extension approaches to
$R(5, 5) \ge 44$, and proves the unconditional neighborhood-excess identities
and excess-partition bounds underlying the $N = 49$ and $N = 46$ upper-bound
campaigns.

## Verified obstructions

- **Quadratic-residue Paley construction fails at $N = 41$, and all circulant graphs fail at $N \in \{42, 43\}$.**
  Whereas $P(5)$ and $P(17)$ witness the exact lower bounds for $R(3, 3) = 6$
  and $R(4, 4) = 18$, the $41$-vertex Paley graph
  $P(41) = C_{41}(\{1, 2, 4, 5, 8, 9, 10, 16, 18, 20\})$ contains both
  $5$-cliques and $5$-independent sets
  (`paleyFortyOne_has_five_clique_and_not_ramseyFree`). The non-residue
  circulant $C_{41}(\{1, 2, 3, 5, 8, 12, 13, 16, 17, 19\})$ reaches $N = 41$
  (`isRamseyFree_circulantFortyOne`), but pure-kernel height-$21$ refutation
  trees ($2{,}627$ nodes at $N = 42$ and $3{,}140$ nodes at $N = 43$) refute all
  $2^{21}$ circulants on $\mathbb{Z}_{42}$ and all $2^{21}$ circulants on
  $\mathbb{Z}_{43}$ (`circulant_five_five_sharp_threshold_fortyOne`), proving
  that no circulant graph can even match Exoo's $42$-vertex bound, let alone
  witness $R(5, 5) \ge 44$.
- **Exoo's $42$-vertex witness admits zero one-vertex extensions (`no_ramseyFree_contains_exooFortyTwoGraph`).**
  Every adjacency vector $f : \operatorname{Fin} 42 \to \operatorname{Bool}$ from
  an external vertex to `exooFortyTwoGraph` completes one of its $1{,}148$
  $4$-cliques or $1{,}170$ $4$-independent sets to a monochromatic $K_5$
  (certified in $129$ unit-propagation/branching nodes via `exooFortyTwoExtCert`),
  so no $(5, 5)$-Ramsey-free graph on $n \ge 43$ vertices can contain
  `exooFortyTwoGraph` as an induced subgraph.
- **Greenwood–Gleason parity stalls at $50$, and neighborhood excess forces adjacent excess pairs at $N = 46$.**
  Because $49 \times 24$ is even, degree parity under $R(4, 5) = 25$ stops at
  $R(5, 5) \le 50$. Double-counting edge-vertex incidences proves the
  unconditional excess law
  $\sum_{v} (2 e(F_v^-) - 2 e(F_v^+) - d(v)(n - 2 d(v))) = 0$
  (`twice_neighborhood_excess_sum_eq_zero`), which pins every vertex of a
  putative $49$-vertex $(5, 5)$-free graph to $(d, e^+, e^-) = (24, 132, 144)$
  (`mckay_radziszowski_fortyNine_extremal_pinning`) and, on $N = 46$, yields
  Angeltveit–McKay Equation (5.3)
  $\alpha(F) + \alpha(\overline{F}) \ge 46 + \max(n_{21} - \bar{m}_1, 0) + \max(\bar{n}_{21} - m_1, 0)$
  (`angeltveit_mckay_alpha_add_beta_bound`), forcing $\max(\alpha, \beta) \ge 23$
  and guaranteeing an internal edge inside $F[E]$ or $\overline{F}[\bar{E}]$
  (`exists_adjacent_excess_pair_fortySix`).

## Open hypotheses

- **Settling $R(5, 5) = 43$ vs. $R(5, 5) \in \{44, 45, 46\}$.**
  Closing the remaining upper-bound gap from $46$ toward $43$ requires
  certificate-compressed LP/gluing elimination over the $(4, 5, d)$ neighborhood
  catalogs for $d \in \{18, \dots, 24\}$ (`DiagonalRamseyFiveFiveAtMostFortyFiveQuestion`,
  `DiagonalRamseyFiveFiveEqualsFortyThreeConjecture`), whereas any counterexample
  witnessing $R(5, 5) \ge 44$ (`DiagonalRamseyFiveFiveExceedsFortyThreeQuestion`)
  must simultaneously break cyclic symmetry and avoid all $656$ known
  $(5, 5, 42)$-graphs as induced subgraphs.
