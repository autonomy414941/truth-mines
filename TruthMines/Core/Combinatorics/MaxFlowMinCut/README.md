# Ford–Fulkerson Max-Flow Min-Cut, König–Egerváry, Dilworth, and Mirsky Theorems

This package formalizes classical network-flow and combinatorial min–max duality
theory in full generality over finite types:

1. **Finite directed capacitated flow networks** (`FlowNetwork`, `Flow`, `STCut`),
   weak duality, complementary slackness, residual networks supporting antiparallel
   arcs, and the Ford–Fulkerson augmenting-path optimality criterion.
2. **Edmonds–Karp shortest-augmenting-path termination** (with an explicit
   $(|V| - 1)|V|^2$ step bound for arbitrary nonnegative real capacities, avoiding
   irrational-capacity non-termination), the **real-valued Ford–Fulkerson Max-Flow
   Min-Cut Theorem**, and the **Integrality Theorem**.
3. **The König–Egerváry Theorem** (both for general finite bipartite relations and
   directly on Mathlib's `SimpleGraph` API via `SimpleGraph.IsBipartite`,
   `SimpleGraph.Subgraph.IsMatching`, `SimpleGraph.IsVertexCover`, and
   `SimpleGraph.vertexCoverNum`), derived from the Ford–Fulkerson Integrality Theorem.
4. **Dilworth's Chain-Decomposition Theorem** (derived via Fulkerson's 1956 reduction
   to König–Egerváry on the split bipartite graph), **Mirsky's Dual Theorem**, their
   arbitrary-`Finset` versions, and the chain–antichain product corollary, directly
   over Mathlib's `PartialOrder`, `IsChain`, and `IsAntichain`.

## Reuse and Gap in Mathlib v4.35.0 and `TruthMines/Core/`

This package builds directly on Mathlib v4.35.0 without duplicating existing
infrastructure:

- **`SimpleGraph.IsBipartite` / `SimpleGraph.IsBipartiteWith`**
  (`Mathlib.Combinatorics.SimpleGraph.Bipartite`),
  **`SimpleGraph.Subgraph.IsMatching`**
  (`Mathlib.Combinatorics.SimpleGraph.Matching`), and
  **`SimpleGraph.IsVertexCover` / `SimpleGraph.vertexCoverNum`**
  (`Mathlib.Combinatorics.SimpleGraph.VertexCover`): reused directly in
  `KonigEgervary.lean`.
- **`IsChain`** (`Mathlib.Order.Preorder.Chain`) and **`IsAntichain`**
  (`Mathlib.Order.Antichain`): reused directly in `DilworthMirsky.lean`.
- Mathlib v4.35.0 provides Hall's marriage theorem (`Mathlib.Combinatorics.Hall`
  and `Mathlib.Combinatorics.SimpleGraph.Hall`), but contains neither capacitated
  network flows / Ford–Fulkerson / Edmonds–Karp, nor König–Egerváry, Dilworth, or
  Mirsky.
- In `TruthMines/Core/`, `TruthMines.Core.Combinatorics.BipartiteListColoring`
  proves König's *line-coloring* theorem and Galvin's list-edge-coloring theorem,
  and `TruthMines.Core.Probability.StatMech.Menger` proves Menger's vertex-disjoint
  paths theorem via Göring's edge-induction proof; neither covers capacitated flows,
  König–Egerváry matching/vertex-cover duality, Dilworth, or Mirsky.

## Modules

| Module | Contents |
|---|---|
| `Network.lean` | `FlowNetwork`, `Flow`, `STCut`, flow-cut identity (`flowValue_eq_cut_netFlow`), weak duality (`flowValue_le_cutCapacity`), complementary slackness (`flowValue_eq_cutCapacity_iff`), residual capacities and arcs (`resCap`, `resEdge`), bounded-length reachability (`ReachIn`, bridged to Mathlib's `Relation.ReflTransGen`), simple augmenting paths (`AugmentingPath`, `augment`), and the augmenting-path optimality criterion (`isMaximum_iff_not_hasAugmentingPath`, `isMaximum_iff_exists_cut_eq`). |
| `MaxFlowMinCut.lean` | Residual distance (`resDist`), Edmonds–Karp distance monotonicity (`edmondsKarp_resDist_mono`), strict decrease of `shortestPathArcs` (`edmondsKarp_shortestPathArcs_ssubset`), `edmondsKarpSteps_le`, `edmonds_karp_termination`, the real-valued `maxFlow_minCut` theorem, the `maxFlow_minCut_integral` integrality theorem, and `sSup_flowValue_eq_sInf_cutCapacity`. |
| `KonigEgervary.lean` | Weak duality and König–Egerváry duality for finite bipartite relations (`IsBipartiteMatching`, `IsBipartiteVertexCover`, `konig_egervary_rel`) derived from `maxFlow_minCut_integral`, plus full integration with Mathlib's `SimpleGraph` API (`subgraph_isMatching_encard_le_isVertexCover`, `konig_egervary_simpleGraph`, `konig_egervary_vertexCoverNum`, `iSup_isMatching_encard_eq_vertexCoverNum`). |
| `DilworthMirsky.lean` | Weak dualities (`card_antichain_le_card_chainCover`, `card_chain_le_card_antichainCover`), Dilworth's theorem (`dilworth`, `dilworth_finset`) via Fulkerson's reduction to `konig_egervary_rel`, Mirsky's dual theorem (`mirsky`, `mirsky_finset`, reusing Mathlib's `Set.chainHeight`), and the chain–antichain product corollary (`poset_chain_or_antichain`). |

## Key Declarations

| Declaration | Module | Reference | Summary |
|---|---|---|---|
| `FlowNetwork`, `Flow`, `STCut` | `Network` | Schrijver Ch. 10, §10.1 | Directed capacitated networks with nonnegative real capacities, feasible flows, and `s`-`t` cuts. |
| `flowValue_eq_cut_netFlow`, `flowValue_le_cutCapacity`, `flowValue_eq_cutCapacity_iff` | `Network` | Schrijver Ch. 10, §10.1 | Flow-cut identity, weak duality, and complementary slackness. |
| `exists_cut_eq_of_not_hasAugmentingPath`, `isMaximum_iff_not_hasAugmentingPath`, `isMaximum_iff_exists_cut_eq` | `Network` | Ford–Fulkerson (1956); Schrijver Ch. 10, §10.2 | Augmenting-path optimality characterization. |
| `edmondsKarp_resDist_mono`, `edmondsKarp_shortestPathArcs_ssubset`, `edmondsKarpSteps_le`, `edmonds_karp_termination` | `MaxFlowMinCut` | Edmonds–Karp (1972); Schrijver Ch. 10, §10.5 | Shortest-augmenting-path distance monotonicity and finite termination in at most $(\|V\|-1)\|V\|^2$ augmentations (a polynomial bound slightly coarser than Edmonds–Karp Thm. 1's $\|V\|\|E\|/2$ bound) for arbitrary real capacities. |
| `maxFlow_minCut`, `sSup_flowValue_eq_sInf_cutCapacity` | `MaxFlowMinCut` | Ford–Fulkerson (1956); Schrijver Ch. 10, §10.2 | Real-valued Max-Flow Min-Cut Theorem. |
| `maxFlow_minCut_integral` | `MaxFlowMinCut` | Ford–Fulkerson (1956); Schrijver Ch. 10, §10.2 | Integrality Theorem for integer-capacitated networks. |
| `bipartiteMatching_card_le_vertexCover_card`, `konig_egervary_rel` | `KonigEgervary` | König (1931); Egerváry (1931); Schrijver Thm. 16.2 | Bipartite relation König–Egerváry duality derived from `maxFlow_minCut_integral`. |
| `subgraph_isMatching_encard_le_isVertexCover`, `konig_egervary_simpleGraph`, `konig_egervary_vertexCoverNum`, `iSup_isMatching_encard_eq_vertexCoverNum` | `KonigEgervary` | Diestel Thm. 2.1.1; Schrijver Thm. 16.2 | König–Egerváry Theorem for Mathlib `SimpleGraph`s (`IsBipartite`, `Subgraph.IsMatching`, `IsVertexCover`, `vertexCoverNum`). |
| `card_antichain_le_card_chainCover`, `dilworth`, `dilworth_finset` | `DilworthMirsky` | Dilworth (1950); Fulkerson (1956); Diestel Cor. 2.5.2; Schrijver Thm. 14.2 | Dilworth's chain-decomposition theorem derived via Fulkerson's reduction to König–Egerváry. |
| `card_chain_le_card_antichainCover`, `mirsky`, `mirsky_finset`, `poset_chain_or_antichain` | `DilworthMirsky` | Mirsky (1971); Schrijver Ch. 14, §14.1 | Mirsky's dual theorem and the chain–antichain product corollary. |

## References

- L. R. Ford, Jr. and D. R. Fulkerson, *Maximal flow through a network*, Canad. J. Math. 8 (1956), 399–404.
- J. Edmonds and R. M. Karp, *Theoretical improvements in algorithmic efficiency for network flow problems*, J. Assoc. Comput. Mach. 19 (1972), 248–264.
- D. König, *Gráfok és mátrixok*, Matematikai és Fizikai Lapok 38 (1931), 116–119.
- J. Egerváry, *Matrixok kombinatorius tulajdonságairól*, Matematikai és Fizikai Lapok 38 (1931), 16–28.
- R. P. Dilworth, *A decomposition theorem for partially ordered sets*, Ann. of Math. (2) 51 (1950), 161–166.
- D. R. Fulkerson, *Note on Dilworth's decomposition theorem for partially ordered sets*, Proc. Amer. Math. Soc. 7 (1956), 701–702.
- L. Mirsky, *A dual of Dilworth's decomposition theorem*, Amer. Math. Monthly 78 (1971), 876–877.
- A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Springer (2003), Chapters 10 (§10.1–§10.5), 14 (§14.1–§14.2, Theorem 14.2), and 16 (§16.2, Theorem 16.2).
- R. Diestel, *Graph Theory*, 5th ed., Graduate Texts in Mathematics 173, Springer (2017), Chapter 2 (Theorem 2.1.1, Corollary 2.5.2).
