# Flat co-Eulerian graphs over F2

This directory formalizes structural theorems and odd-order non-existence bounds for flat co-Eulerian finite simple graphs over `F2`, targeting Conjecture 4.7 of Shahn Majid, "Quantum Riemannian geometries on graphs over F2" (`arXiv:2611.39915v1`, November 2026). The proofs establish general bipartite odd-square block structure, a block parity theorem, a universal two-block even-order theorem, an `F2`-rank lower bound, and complete non-existence of connected odd-order flat co-Eulerian graphs on `3 <= n < 29` vertices.

## Source problem

A finite simple graph `G` is co-Eulerian if every pair of distinct vertices has an even number of common neighbours. By Theorem 4.1 and Lemma 4.2 of `arXiv:2611.39915v1`, a connected graph of odd order `n > 3` admits a flat quantum Levi-Civita connection over `F2` other than the cycle `C_n` if and only if it is flat co-Eulerian, meaning it is co-Eulerian and satisfies the flat triple test: for every pair of adjacent vertices `x` and `v`, every `y` adjacent to `x` and `v`, and every `z` adjacent to `v`, the number of vertices `u` adjacent to `x`, `y`, and `z` is odd when `y` is adjacent to `z` and even otherwise.

In Section 4 of `arXiv:2611.39915v1`, Majid proved regularity and divisibility constraints (Proposition 4.4), the cubical covering order divisibility bound (Proposition 4.5), and stated Conjecture 4.7:

> A connected graph of odd order `n > 3` admits a flat quantum Levi-Civita connection over `F2` if and only if it is `C_n`, equivalently no connected flat co-Eulerian graph of odd order `n >= 3` exists.

The paper verified Conjecture 4.7 for `n < 17`. The theorems in this directory advance the verified threshold to `n < 29` by purely structural arguments with no computer search. The threshold `n = 29` is the first odd order where both degree `r = 12` (via `2 * r + 5 = 29`) and locally triangle-free degree `r = 8` (via `4 * r - 3 = 29`) become admissible under the general rank bounds.

## Main results

Every theorem below uses standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`, no custom axioms, and no `native_decide`.

- `all_distTwo_touch_block_even_order` and `two_block_flat_coeulerian_even_order` (in `MainTheorems.lean`): if every vertex at distance two from `x` touches one canonical odd local block of `x` (in particular, if `x` has exactly two canonical local blocks), then every non-neighbour `z != x` lies at distance two from `x`, the distance-two layer has odd size, and the graph has even order.
- `odd_order_flat_coeulerian_rank_and_order_bound` (in `MainTheorems.lean`): every connected odd-order `r`-regular flat co-Eulerian graph on `n >= 3` vertices satisfies `8 <= r`, `4 | r`, at least four canonical local blocks at every vertex, `r + 2 <= finrank (colSpace G)`, and `2 * r + 5 <= n`.
- `odd_order_triangle_free_flat_coeulerian_bound` (in `MainTheorems.lean`): every connected odd-order `r`-regular flat co-Eulerian graph on `n >= 3` vertices that is locally triangle-free at some vertex satisfies `4 * r - 3 <= n` and `29 <= n`.
- `no_odd_order_flat_coeulerian_lt_twenty_nine` (in `MainTheorems.lean`): every connected odd-order flat co-Eulerian graph on at least three vertices has at least `29` vertices.
- `completeGraph_even_flat_coeulerian_witness` (in `MainTheorems.lean`): every even complete graph `K_{2m}` with `m >= 1` is connected and flat co-Eulerian.

## File inventory

- `Defs.lean`: defines `commonNeighbors`, `tripleNeighbors`, `IsEulerian`, `IsCoEulerian`, `flatTripleTest`, `IsFlatCoEulerian`, `adjMatrixZ2`, and `transportMatrix`. Proves the equivalence between `IsFlatCoEulerian` and path-independent parallel transport (`isFlatCoEulerian_iff_transport_const`) and the non-vacuity witness `completeGraph_even_isFlatCoEulerian`.
- `LocalModels.lean`: classifies small odd-square graphs (`K_3`, `K_5`, bowtie, and `C_6`) and proves finite obstructions used in degree eight: the `F2^5` orthonormal edge-sum bound (`f2_five_orthonormal_edge_sum_le_thirty_one`), the bowtie triple-subset cardinality bound `<= 4` (`bowtie_triple_subset_card_le_four`), and the disjoint-triangles obstruction (`no_two_disjoint_triangles_of_independent_and_nonedge`).
- `Structure.lean`: formalizes Majid Proposition 4.4 (regularity, odd triple-neighbours, distinct neighbourhoods, odd order implies Eulerian and `4 | r`, even `F2`-rank, and `2 * rank <= n`), Proposition 4.5 (`cubical_covering_dvd_pow`), and the degree lower bound `odd_order_deg_ge_eight`.
- `BipartiteBlocks.lean`: proves that every nontrivial bipartite component between `N(x)` and `N(w)` is odd square (`bipartiteComponent_odd_square`), proves the block parity theorem (`oddSquareBlock_subset_zero_or_odd` and `localBlocks_touch_zero_or_odd`), builds the canonical odd-block partition `localBlocks`, and proves the universal two-block even-order theorem (`even_card_of_two_localBlocks` and `four_le_localBlockCount_of_odd_card`).
- `RankBounds.lean`: proves the local-block `F2`-rank lower bound `r + localBlockCount G x - 2 <= finrank (colSpace G)` (`rank_ge_deg_add_localBlockCount_sub_two`), characterizes equality by absence of distance-three vertices (`distTwo_of_rank_eq_deg_add_localBlockCount_sub_two`), and deduces the general odd-order bound `2 * r + 5 <= n` and the locally triangle-free bound `4 * r - 3 <= n`.
- `DegreeEight.lean`: eliminates all remaining odd-order `8`-regular flat co-Eulerian block profiles on `n < 29` vertices (`six` blocks, `3 + 3 + 1 + 1`, and `5 + 1 + 1 + 1` for both `K_5` and bowtie models) to prove `degreeEight_no_odd_order_lt_twenty_nine`.
- `MainTheorems.lean`: exports the headline structural theorems, the `n >= 29` non-existence bound, and the even complete-graph witness.
- `Questions.lean`: registers four proved questions and two open follow-up questions for `#frontier` and `#frontier_json`.

## Open questions recorded in `Questions.lean`

- `OddOrderFlatCoEulerianConjecture`: full Conjecture 4.7 of `arXiv:2611.39915v1`, open for odd `n >= 29`.
- `OddOrderEightRegularFlatCoEulerian`: the smallest remaining open degree (`r = 8`) for Conjecture 4.7, open for odd `n >= 29`.

## Verification commands

Run these commands from the repository root:

```bash
lake build TruthMines.FlatCoEulerianGraphs.Questions
python3 -B tools/verify_lean.py --json TruthMines/FlatCoEulerianGraphs/*.lean
python3 -B -m mining
python3 -B tools/check_records.py
python3 -B -m unittest discover -s experiments/flat-coeulerian-graphs -p "test_*.py"
```
