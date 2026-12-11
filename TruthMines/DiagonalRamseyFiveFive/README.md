# Diagonal Ramsey Number $R(5, 5)$ (`TruthMines.DiagonalRamseyFiveFive`)

Pure-kernel Lean 4 formalization of the unconditional lower bound, extension and circulant
symmetry barriers, and neighborhood-excess upper-bound architecture for **Diagonal Ramsey Number
$R(5, 5)$** (`ramsey-diagonal-r55`, current open interval $R(5, 5) \in \{43, 44, 45, 46\}$).

## Mathematical Scope & Verified Theorems

1. **Two-Color Ramsey Foundations, Greenwood–Gleason Strict Parity, and Exact Small Values**
   (`FoundationsAndSmallExactValues.lean`):
   - `SymGraph n`, `SymGraph.compl`, `SymGraph.induce`, `HasClique`, `HasIndep`, `IsRamseyFree`,
     `RamseyHolds`, and `ramseyNumber s t`.
   - `sum_neighbors_card_eq_two_mul_edgeCount` (Handshaking Lemma), `ramseyHolds_of_add`, and
     `ramseyHolds_of_even_parity` (Greenwood–Gleason 1955 strict even-parity recurrence).
   - Sound and complete candidate-pruned pure-kernel clique verifier (`hasCliqueBool_eq_true_iff`,
     `isRamseyFreeBool_sound`), certifying exact values
     `ramseyNumber_three_three` ($R(3, 3) = 6$),
     `ramseyNumber_three_four` / `ramseyNumber_four_three` ($R(3, 4) = R(4, 3) = 9$),
     `ramseyNumber_four_four` ($R(4, 4) = 18$),
     `ramseyNumber_three_five` / `ramseyNumber_five_three` ($R(3, 5) = R(5, 3) = 14$),
     and `twentyFive_le_ramseyNumber_four_five_and_classical_bounds` ($25 \le R(4, 5) \le 31$,
     $R(4, 5) \le 25 \implies R(5, 5) \le 50$).

2. **Exoo's $42$-Vertex Lower Bound ($R(5, 5) \ge 43$) and Induced Non-Extendability Barrier**
   (`ExooFortyTwoLowerBoundAndExtensionBarrier.lean`):
   - `exooFortyTwoGraph : SymGraph 42`: Exoo's 1989 modification of the $\mathbb{Z}_{43}$ cyclic
     coloring $S_{43} = \{1, 2, 7, 10, 12, 13, 14, 16, 18, 20, 21\} \setminus \{0\}$ by $16$ edge
     flips ($(11, 32)$ and $(j, j + 1)$ for
     $j \in \{4, 5, 6, 7, 13, 14, 15, 16, 23, 24, 30, 33, 39, 40, 41\}$).
   - `isRamseyFree_exooFortyTwoGraph` & `fortyThree_le_ramseyNumber_five_five`: pure-kernel
     verification of $43 \le R(5, 5)$.
   - `no_ramseyFree_contains_exooFortyTwoGraph` & `no_oneVertex_extension_of_exooFortyTwoGraph`:
     a $129$-node ($19$-split, $20$-leaf) unit-propagation decision tree (`exooFortyTwoExtCert`)
     refutes all $2^{42}$ adjacency extensions from an external vertex, proving that no
     $(5, 5)$-Ramsey-free simple graph of order $n \ge 43$ can contain `exooFortyTwoGraph` as an
     induced subgraph.

3. **Sharp Circulant Threshold ($N = 41$), Paley $P(41)$ Collapse, and Complete $N \in \{42, 43\}$
   Circulant Exhaustion** (`CirculantAndPaleyBarriers.lean`):
   - `paleyFortyOne_has_five_clique_and_not_ramseyFree`: unlike $P(5)$ for $R(3, 3)$ and $P(17)$ for
     $R(4, 4)$, the quadratic-residue Paley graph $P(41)$ contains both $5$-cliques and
     $5$-independent sets.
   - `isRamseyFree_circulantFortyOne`: $C_{41}(\{1, 2, 3, 5, 8, 12, 13, 16, 17, 19\})$ is
     $(5, 5)$-Ramsey-free.
   - `exooBaseCirculantFortyThree_has_clique_and_no_indep`: Exoo's unmodified cyclic seed
     $C_{43}(S_{43})$ has zero $5$-independent sets yet contains $5$-cliques.
   - `no_ramseyFree_circulantByPred_fortyTwo`, `no_ramseyFree_circulantGraph_fortyTwo`,
     `no_ramseyFree_circulantByPred_fortyThree`, `no_ramseyFree_circulantGraph_fortyThree`, and
     `circulant_five_five_sharp_threshold_fortyOne`: height-$21$ refutation trees ($2{,}627$ nodes
     on $\mathbb{Z}_{42}$ and $3{,}140$ nodes on $\mathbb{Z}_{43}$) modulo `chord 1` complement
     symmetry refute all $2^{21}$ circulants at $N = 42$ and all $2^{21}$ circulants at $N = 43$.

4. **McKay–Radziszowski Excess Identity, $N = 49$ Pinning, and Angeltveit–McKay $N = 46$
   Excess-Partition Theory** (`McKayRadziszowskiAndAngeltveitExcess.lean`):
   - `twice_neighborhood_excess_sum_eq_zero` & `even_order_neighborhood_excess_sum_eq_zero`:
     unconditional division-free identity
     $\sum_v (2 e(F_v^-) - 2 e(F_v^+) - d(v)(n - 2 d(v))) = 0$ for every `F : SymGraph n` (and
     $\sum_v (e(F_v^-) - e(F_v^+) - d(v)(k - d(v))) = 0$ when $n = 2 k$).
   - `mckay_radziszowski_fortyNine_extremal_pinning`: under `RamseyHolds 4 5 25` and the $24$-vertex
     $(4, 5)$-free edge cap $132$, every vertex of any $(5, 5)$-free $49$-vertex graph satisfies
     $d(v) = 24$, $e(F_v^+) = 132$, $e(F_v^-) = 144$, and $e(\overline{F_v^-}) = 132$.
   - `fortySix_self_dual_excess_balance`, `angeltveit_mckay_alpha_add_beta_bound`, and
     `exists_adjacent_excess_pair_fortySix`: formalizes the Angeltveit–McKay (`arXiv:2409.15709v2`)
     self-dual shifted slack balance on $N = 46$, Equation (5.3)
     $\alpha(F) + \alpha(\overline{F}) \ge 46 + \max(n_{21} - \bar{m}_1, 0) + \max(\bar{n}_{21} - m_1, 0)$,
     and the resulting adjacent-excess-pair guarantee inside $F[E]$ or $\overline{F}[\bar{E}]$.

5. **Frontier Registration** (`Questions.lean`):
   - Settled barriers: `ExooFortyTwoLowerBoundAndExtensionBarrier`,
     `DiagonalRamseyFiveFiveCirculantSharpCeilingBarrier`, and
     `McKayRadziszowskiAndAngeltveitExcessBarrier`.
   - Open frontier: `DiagonalRamseyFiveFiveEqualsFortyThreeConjecture` ($R(5, 5) = 43$),
     `DiagonalRamseyFiveFiveAtMostFortyFiveQuestion` ($R(5, 5) \le 45$), and
     `DiagonalRamseyFiveFiveExceedsFortyThreeQuestion` ($\exists G : \operatorname{SymGraph} 43,\;
     \operatorname{IsRamseyFree} G\; 5\; 5$).

## References

- R. E. Greenwood and A. M. Gleason, *Combinatorial relations and chromatic graphs*, Canad. J. Math.
  **7** (1955), 1–7.
- G. Exoo, *A lower bound for $R(5, 5)$*, J. Graph Theory **13**(1) (1989), 97–98.
- B. D. McKay and S. P. Radziszowski, *$R(4, 5) = 25$*, J. Graph Theory **19**(3) (1995), 309–322.
- B. D. McKay and S. P. Radziszowski, *Subgraph counting identities and Ramsey numbers*, J. Combin.
  Theory Ser. B **69**(2) (1997), 193–209.
- V. Angeltveit and B. D. McKay, *$R(5, 5) \le 48$*, J. Graph Theory **89**(1) (2018), 5–13.
- V. Angeltveit and B. D. McKay, *$R(5, 5) \le 46$*, J. Graph Theory **112**(3) (2026), 198–208
  (`arXiv:2409.15709v2`).
