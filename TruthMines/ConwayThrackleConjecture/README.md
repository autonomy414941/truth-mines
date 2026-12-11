# Conway's Thrackle Conjecture (`TruthMines.ConwayThrackleConjecture`)

Pure-kernel Lean 4 (`v4.35.0`, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only) formalization of straight-line thrackle theorems, topological discharging upper bounds, and local-hypothesis barriers toward Conway's thrackle conjecture (`m ≤ n`).

## Modules

1. **`Defs.lean`**
   - Planar orientation (`orient`), proper segment crossings (`SegProperlyCrosses`), `SameRayFrom`, and straight-line thrackles (`IsStraightLineThrackle`) in `ℝ × ℝ`.
   - Topological thrackles (`TopologicalThrackle`, `IsThrackleable`) via continuous injective Jordan arcs on `[0, 1]` meeting pairwise at a single point.
   - `HasFourCycle`, `CellularMap`, and `ThrackleDischargingHypotheses`.

2. **`StraightLineThrackle.lean`**
   - `straight_line_thrackle_no_four_cycle`: every straight-line thrackle is `C_4`-free (via the Plücker determinant identity `orient_plucker`).
   - `not_straight_line_thrackle_cycle_four`: `cycleFourGraph` on `Fin 4` admits no straight-line thrackle drawing.
   - `straight_line_thrackle_edge_bound`: unconditional proof of Conway's thrackle conjecture `G.edgeFinset.card ≤ Fintype.card V` for all finite straight-line thrackles (Hopf–Pannwitz / Perles leftmost-edge injection, proved without assuming general position).

3. **`DischargingAndUpperBounds.lean`**
   - `cairns_nikolayevsky_three_halves_bound`: Cairns–Nikolayevsky (2000) bound `2 m ≤ 3 (n - χ)` when all faces have degree `≥ 6`.
   - `decagon_at_most_six_covered`: Simon's Lemma 6 (`arXiv:2610.31589v2`), proving at most `6` edges of a decagon can be covered by hexagonal neighbors.
   - `simon_discharging_core_bound` and `simon_discharging_chi_ge_one`: Simon's Lemma 4 discharging bound `3 m ≤ 4 (n - χ)` and `m ≤ ⌊4(n - 1)/3⌋` for `χ ≥ 1`.
   - `simon_leaf_restoration`, `small_component_slack`, and `simon_disconnected_bound`: Section 4 2-core leaf restoration and disconnected-component aggregation.

4. **`CairoAndGridBarriers.lean`**
   - `grid_at_most_two_common_neighbors`, `bipartite_k_two_three_free_bicycle_min_vertices`, `subdivided_grid_bicycle_at_least_thirteen`, and `sub_grid_ratio_approaches_four_thirds`: Simon's Proposition 7 (`arXiv:2610.31589v2`), proving that the 1-subdivision of the `r × r` square grid (`n = 3 r² - 2 r`, `m = 4 r (r - 1)`) is `K_{2,3}`-free in the base, forces any bipartite bicycle to have `≥ 13` vertices, and satisfies `m / n → 4 / 3`.
   - `isolated_pentagon_theta_bicycle_at_least_seventeen`, `isolated_pentagon_bowtie_bicycle_at_least_seventeen`, and `girthTenCellularWitness`: girth-10 bicycle-free-16-vertex barrier witnessed by the subdivided truncated icosahedron (`n = 150`, `m = 180`, `f = 32`, `χ = 2`, 12 decagons and 20 dodecagons), showing bipartiteness, planarity, girth `≥ 10`, and excluding bicycles on `≤ 16` vertices alone cannot prove `m ≤ n`.

5. **`Questions.lean`**
   - Registers settled `@[open_question]` theorems `StraightLineThrackleEdgeBound`, `SimonFourThirdsDischargingBound`, and `ThrackleLocalHypothesisBarriers`, alongside the open topological conjecture `ConwayThrackleConjectureOpen`.
