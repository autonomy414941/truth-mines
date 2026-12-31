# Edge Coloring: Vizing's Theorem, König's Line-Coloring Theorem, and Vizing's Adjacency Lemma

This package provides an unconditional, pure-MIT Lean 4 formalization of the classical edge-coloring theory of finite simple graphs under `TruthMines/Core/Combinatorics/EdgeColoring/`, establishing **Vizing's Theorem** (`Δ(G) ≤ χ'(G) ≤ Δ(G) + 1`), the **Class 1 / Class 2 dichotomy**, **König's Line-Coloring Theorem** (`χ'(G) = Δ(G)` for bipartite simple graphs, bridged directly from `BipartiteListColoring`), and **Vizing's Adjacency Lemma** for critical edges.

## Mathlib v4.35.0 Reuse & Gap

- **Direct Mathlib reuse:** Every definition and theorem is built directly on Mathlib's `SimpleGraph` API—reusing `SimpleGraph.EdgeLabeling`, `SimpleGraph.lineGraph`, `SimpleGraph.Coloring`, `SimpleGraph.chromaticNumber`, `SimpleGraph.edgeSet`, `SimpleGraph.edgeFinset`, `SimpleGraph.degree`, `SimpleGraph.maxDegree`, `SimpleGraph.Subgraph.IsMatching`, `SimpleGraph.IsBipartite` (`G.Colorable 2`), `SimpleGraph.deleteEdges`, `SimpleGraph.Reachable`, and `SimpleGraph.Walk.toPath` with zero duplication of graph primitives.
- **Mathlib gap:** Mathlib v4.35.0 provides `SimpleGraph.EdgeLabeling` (`G.edgeSet → K`), whose docstring explicitly notes that it does **not** enforce properness on incident edges (*"we reserve that terminology for labelings where incident edges cannot share a label"*), together with `SimpleGraph.lineGraph`. Mathlib v4.35.0 has no `ProperEdgeColoring`, `EdgeColorable`, `chromaticIndex`, Kempe alternating-chain inversion, Vizing's theorem, or Vizing's adjacency lemma. We establish the canonical equivalence with Mathlib's line-graph coloring API (`equivLineGraphColoring`, `edgeColorable_iff_lineGraph_colorable`, `chromaticIndex_eq_lineGraph_chromaticNumber`).
- **Relation to existing `Core/` modules:** `TruthMines/Core/Combinatorics/BipartiteListColoring.lean` proves König's theorem (`konig_bipartite_edge_coloring`) and Galvin's list-edge-coloring theorem for bipartite multigraphs `(E, src : E → A, dst : E → B)`. Rather than re-proving König's theorem, `Konig.lean` delegates directly to `BipartiteListColoring.konig_bipartite_edge_coloring` to expose König's theorem in the `SimpleGraph.IsBipartite` / `chromaticIndex` API, while `Vizing.lean` proves Vizing's theorem and Vizing's adjacency lemma for all finite simple graphs.
- **License & isolation:** Every `.lean` file in this directory carries `/- SPDX-License-Identifier: MIT -/` and has zero Apache-2.0 `TruthMines/Core/` imports (importing only standard Mathlib modules, pure-MIT `TruthMines.Core.Combinatorics.BipartiteListColoring`, and sibling modules in `TruthMines.Core.Combinatorics.EdgeColoring`).

## Modules

| Module | Contents |
|---|---|
| `Basic.lean` | `ProperEdgeColoring G α` (properness via distinct neighbors and via distinct incident edges `proper_of_incident` / `ofIncident`), canonical `SimpleGraph.lineGraph` bridge (`equivLineGraphColoring`, `edgeColorable_iff_lineGraph_colorable`, `chromaticIndex_eq_lineGraph_chromaticNumber`), color-class matching decomposition (`colorClassSubgraph_isMatching`, `existsUnique_colorClassSubgraph_mem`, `exists_properEdgeColoring_iff_matching_cover`), `EdgeColorable G k`, `chromaticIndex G : ℕ∞`, subgraph monotonicity (`chromaticIndex_mono`), elementary degree lower bound (`maxDegree_le_chromaticIndex`), `PartialEdgeColoring G α` (`IsMissing`, `erase`, `set`, `exists_missing_of_degree_lt`, `exists_missing_of_uncolored_edge`, `exists_properEdgeColoring_of_step`), and Kempe chains (`kempeGraph`, `swapKempeComponent`, `kempe_not_reachable_both`). |
| `Konig.lean` | **König's Line-Coloring Theorem** for `SimpleGraph.IsBipartite` (`exists_properEdgeColoring_maxDegree_of_bipartite`, `edgeColorable_maxDegree_of_bipartite`, `chromaticIndex_eq_maxDegree_of_bipartite`), derived directly from `BipartiteListColoring.konig_bipartite_edge_coloring`. |
| `Vizing.lean` | Vizing fans (`IsFan`, `IsFan.singleton`, `IsFan.take`, `IsFan.append`, `IsFan.exists_maximal`), fan rotation (`shiftFan_exists`, `augment_of_fan_common_missing`), the Misra–Gries fan-and-Kempe augmentation step (`augment_of_fan_shared_color`), **Vizing's Theorem** (`exists_properEdgeColoring_maxDegree_add_one`, `edgeColorable_maxDegree_add_one`, `chromaticIndex_le_maxDegree_add_one`, `vizing_theorem`, `chromaticIndex_eq_maxDegree_or_maxDegree_add_one`), and **Vizing's Adjacency Lemma** (`vizing_adjacency_lemma_erase`, `vizing_adjacency_lemma`). |

## Key Declarations

| Declaration | Module | Reference | Summary |
|---|---|---|---|
| `ProperEdgeColoring`, `equivLineGraphColoring`, `exists_properEdgeColoring_iff_matching_cover` | `Basic` | Diestel §5.3; Bondy–Murty §17.1 | Proper edge coloring of a `SimpleGraph`, equivalence with `G.lineGraph.Coloring`, and equivalence with covering `G.edgeSet` by matchings. |
| `EdgeColorable`, `chromaticIndex`, `chromaticIndex_eq_lineGraph_chromaticNumber`, `maxDegree_le_chromaticIndex` | `Basic` | Diestel §5.3; Bondy–Murty §17.1 | Chromatic index `χ'(G) : ℕ∞`, equality with `G.lineGraph.chromaticNumber`, and elementary lower bound `Δ(G) ≤ χ'(G)`. |
| `swapKempeComponent`, `kempe_not_reachable_both` | `Basic` | Diestel §5.3; Misra–Gries (1992) | `(a, b)`-Kempe component inversion and three-endpoint degree-`≤ 1` reachability obstruction. |
| `exists_properEdgeColoring_maxDegree_of_bipartite`, `chromaticIndex_eq_maxDegree_of_bipartite` | `Konig` | König (1916); Diestel Prop. 5.3.1; Bondy–Murty Thm. 17.2 | Every finite bipartite simple graph satisfies `χ'(G) = Δ(G)` (Class 1), via `BipartiteListColoring.konig_bipartite_edge_coloring`. |
| `exists_properEdgeColoring_maxDegree_add_one`, `chromaticIndex_le_maxDegree_add_one`, `vizing_theorem` | `Vizing` | Vizing (1964); Misra–Gries (1992); Diestel Thm. 5.3.2; Bondy–Murty Thm. 17.4 | Every finite simple graph satisfies `Δ(G) ≤ χ'(G) ≤ Δ(G) + 1`. |
| `chromaticIndex_eq_maxDegree_or_maxDegree_add_one` | `Vizing` | Vizing (1964); Bondy–Murty §17.1 | Class 1 / Class 2 dichotomy: `χ'(G) = Δ(G)` or `χ'(G) = Δ(G) + 1`. |
| `vizing_adjacency_lemma_erase`, `vizing_adjacency_lemma` | `Vizing` | Vizing (1965) | If `G` is Class 2 and `G - xy` is `Δ(G)`-edge-colorable, then `x` has at least `Δ(G) - d(y) + 1` maximum-degree neighbors other than `y`, and at least `max 2 (Δ(G) - d(y) + 1)` in total. |

## References

- D. König, *Über Graphen und ihre Anwendung auf Determinantentheorie und Mengenlehre*, Math. Ann. 77 (1916), 453–465.
- V. G. Vizing, *On an estimate of the chromatic class of a p-graph* (Russian), Diskret. Analiz 3 (1964), 25–30.
- V. G. Vizing, *Critical graphs with given chromatic class* (Russian), Diskret. Analiz 5 (1965), 9–17.
- J. Misra and D. Gries, *A constructive proof of Vizing's theorem*, Inform. Process. Lett. 41(3) (1992), 131–133.
- R. Diestel, *Graph Theory*, 5th ed., Springer (2017), §5.3 (Proposition 5.3.1, Theorem 5.3.2).
- J. A. Bondy and U. S. R. Murty, *Graph Theory*, Springer (2008), Chapter 17 (Theorems 17.2, 17.4).
