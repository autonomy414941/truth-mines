# Well-covered Cartesian squares (`WellCoveredCartesianSquares`)

A graph is well-covered when all its maximal independent sets have the same size. The experiment
[`experiments/well-covered-cartesian-squares`](../../experiments/well-covered-cartesian-squares/README.md)
proves that the Cartesian square `G □ G` of a finite graph is well-covered if and only if every
connected component of `G` is complete. This answers Question 1.2 of Ma, Vu, and Zhang,
"Well-Covered Powers: Cartesian Products and Cayley Graphs" (arXiv:2611.03956): if `G` is
connected and every power of `G □ G` is well-covered, then `G` is complete.

This directory formalizes the whole proof for graphs on a finite vertex type.

## Module

`TruthMines/Results/WellCoveredCartesianSquares/{Statement.lean,Classification.lean,Solution.lean}` (Lean `v4.35.0`, Mathlib,
`autoImplicit false`, no `sorry`, axioms `propext`, `Classical.choice`, `Quot.sound`):

| Theorem | Statement |
| :--- | :--- |
| `isWellCovered_square_iff` | `G □ G` is well-covered if and only if any two distinct vertices of `G` joined by a walk are adjacent. |
| `isCluster_of_isWellCovered_square` | The "only if" direction, with the conclusion in the form "adjacency is transitive on distinct vertices". |
| `isWellCovered_square_of_isCluster` | The "if" direction. |
| `isWellCovered_square_iff_eq_top` | For connected `G`: `G □ G` is well-covered if and only if `G = ⊤`. |
| `eq_top_of_hasWellCoveredPowers_square` | Question 1.2: for connected `G`, if every power of `G □ G` is well-covered, then `G = ⊤`. |
| `hasWellCoveredPowers_square_iff_eq_top` | For connected `G`: every power of `G □ G` is well-covered if and only if `G = ⊤`. |

## Definitions in the statements

- `G □ G` is Mathlib's `SimpleGraph.boxProd`.
- `IsWellCovered H`: any two finite vertex sets that are maximal among the independent sets of
  `H` have the same number of elements. Maximality and independence are Mathlib's `Maximal` and
  `SimpleGraph.IsIndepSet`.
- `IsCluster G`: if `x ~ y`, `y ~ z` and `x ≠ z`, then `x ~ z`.
- `distancePower H d`: `x` and `y` are adjacent when `0 < dist x y ≤ d`, with Mathlib's
  `SimpleGraph.dist`. This distance is zero for vertices in different components, so such
  vertices are adjacent in no power.
- `HasWellCoveredPowers H`: `distancePower H d` is well-covered for every `d ≥ 1`.

## How the proof is organised

The proof is the one in the README of the experiment, with the same names for the lemmas and
steps. The induction removes a maximal independent set `I` from `G`. To avoid subtypes, the
file works with a graph on a fixed vertex type and a finite set `A` that contains every vertex
with a neighbour, and with maximal independent sets inside the region `A ×ˢ A` (`MaxIndepIn`,
`WellCoveredIn`). `maxIndepIn_univ_iff` shows that for the region of all vertices this agrees
with Mathlib's notions.

| Declaration | Part of the README proof |
| :--- | :--- |
| `WellCoveredIn.of_removal` | Lemma 1 (removal) |
| `not_wellCoveredIn_of_swap`, `not_wellCoveredIn_square` | Lemma 2 (swap), and its form for squares |
| `not_wellCoveredIn_of_pendant` | Lemma 3 (pendant vertex) |
| `not_wellCoveredIn_of_twins` | Lemma 4 (twins) |
| `not_wellCoveredIn_of_degree_two` | Lemma 5 (two adjacent vertices of degree two) |
| `wellCoveredIn_deleteVertices`, `star_of_ih` | Step 1 and the statement (✻) |
| `isCluster_of_star` | Steps 2 to 9 |
| `isCluster_of_wellCoveredIn` | the induction on the number of vertices |
| `card_block_of_maxIndepIn` | the count `min(|K_a|, |K_b|)` in a block |

## Build and audit

```text
lake build TruthMines.Results.WellCoveredCartesianSquares.Solution
python3 tools/verify_lean.py --compiled TruthMines/Results/WellCoveredCartesianSquares/{Statement.lean,Classification.lean,Solution.lean}
```

## What is not formalized

The section "A necessary condition that needs no induction" of the experiment README, and the
shorter end of the proof through the result of Hartnell, Rall, and Wash.
