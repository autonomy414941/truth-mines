# Universal Minimum-Degree Bound for Minimally Unit-Tough Graphs

This directory unconditionally formalizes a universal minimum-degree upper bound for all minimally
unit-tough finite simple graphs:

$$\delta(G) < \frac{33}{100}\,|V(G)| + 6 \qquad (\text{equivalently } 100\,\delta(G) < 33\,|V(G)| + 600)$$

for every nonempty finite simple graph $G$ that is minimally $1$-tough. For every $|V(G)| > 1500$,
this strictly improves the Katona–Soltész–Varga universal upper bound $\delta(G) \le |V(G)|/3 + 1$
(`minimally_unit_tough_strictly_improves_ksv`).

Every proof is self-contained, uses standard Lean axioms only (`propext`, `Classical.choice`,
`Quot.sound`), and has no `sorry`, no custom axioms, and no `native_decide`.

Registered in the Palomar Registry as [`PALOMAR-2026-12-06-000009`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-06-000009&version=1) (standalone repository: [`truth-mines/kriesell-minimally-tough`](https://github.com/truth-mines/kriesell-minimally-tough)).

## Theorem statement

A finite simple graph `G : SimpleGraph V` is **unit-tough** (`IsUnitTough G`) if every vertex cut
`cut : Finset V` leaving at least two connected components (`2 ≤ compCount G cut`) satisfies
`compCount G cut ≤ cut.card`. It is **minimally unit-tough** (`IsMinimallyUnitTough G`) if `G` is
unit-tough and deleting any edge `e ∈ G.edgeSet` destroys unit-toughness. (This edge-minimal
class coincides with Katona–Soltész–Varga's $\tau(G) = 1$ definition on all graphs except the
complete graphs $K_1, K_2, K_3$, which have $\tau = \infty$ while still being edge-minimal $1$-tough;
hence our theorems cover every Katona–Soltész–Varga minimally $1$-tough graph unconditionally.)

The main theorems prove that for every nonempty finite vertex type `V` and every minimally
unit-tough graph `G : SimpleGraph V`:

- `minimally_unit_tough_deg_bound`: if `∀ w, degBound ≤ G.degree w`, then
  `100 * degBound < 33 * Fintype.card V + 600`;
- `minimally_unit_tough_minDegree_lt`: `100 * G.minDegree < 33 * Fintype.card V + 600`;
- `minimally_unit_tough_minDegree_lt_rat`:
  `(G.minDegree : ℚ) < (33 / 100 : ℚ) * Fintype.card V + 6`;
- `minimally_unit_tough_strictly_improves_ksv`: for `1500 < n`,
  `(33 / 100 : ℚ) * n + 6 < (n : ℚ) / 3 + 1`.

## Proof architecture

- **Definitions and Critical Cuts (`Statement.lean`, `Defs.lean`)**:
  - `Statement.lean` defines `compCount`, `IsUnitTough`, `IsMinimallyUnitTough`, and `boundaryCard`; `Defs.lean` defines `IsCriticalCut` and `compVerts`.
  - Proves reusable component-counting lemmas: monotonicity under edge addition, single-edge
    deletion increase by at most one (`compCount_deleteEdges_singleton_le`), vertex restoration
    subadditivity (`compCount_le_add_sdiff`), and exact additivity across edge-separated partitions
    (`compCount_eq_add_of_separated`).
  - Proves existence of a toughness-critical cut for every edge when `3 ≤ Fintype.card V`
    (`exists_critical_cut`) and the open-neighborhood exclusion bound
    (`card_union_neighbors_le_of_critical_cut`).
- **Critical Cut Lower Bound (`CutSizeBound.lean`)**:
  - Proves `critical_cut_ge_deg_sub_pair`: whenever `Fintype.card V + 20 < 4 * degBound`, every
    toughness-critical cut `cut` of every edge satisfies `degBound ≤ cut.card + 2`.
  - Handles isolated smallest components directly, cuts of size at least three via a quadratic
    convexity certificate, and cuts of size one or two via an internal critical cut inside the
    smallest component.
- **Exact Edge Counting and Central Exclusion (`EdgeCounting.lean`)**:
  - Defines `crossEdgeCount` and `missingEdgeCount` along with their exact double-counting and
    component-decomposition identities.
  - Proves `cut_counting_bounds`: for `slope ∈ [33/100, 1/3]` and `offset ≥ 5`, every critical cut
    has normalized cardinality `beta ∈ (slope, 1/2)` and obeys exact rational lower and upper
    edge-count inequalities with zero linear error.
  - Deduces `minimally_unit_tough_triple_deg_bound` (`3 * degBound < Fintype.card V + 15`), which
    handles all graphs on at most 299 vertices, and `not_beta_in_central_interval`, which rules out
    `beta ∈ [43/125, 123/250]` at slope `33/100` and offset `6`.
- **Corner Eliminations (`CornerElimination.lean`)**:
  - `absurd_low_beta_corner` rules out `beta ∈ (33/100, 43/125)` for `n ≥ 300`: excess counting
    forces a giant almost-clique component `K` (`|K| > 0.289 n`, `missingEdgeCount G K ≤ 0.0067 n^2`),
    averaging selects a dense internal edge whose critical cut leaves many outer components avoiding
    heavy vertices of `cut`, and a vertex in a smallest good component violates the minimum degree.
  - `absurd_high_beta_corner` rules out `beta ∈ (123/250, 1/2)` for `n ≥ 300`: almost all vertices
    outside `cut` are isolated components, deficit counting produces a high-degree cut vertex into
    isolated components, and partitioning a secondary critical cut forces neighborhood packing into
    either the isolated side or the cut side that contradicts `|S'| + 1 ≥ 0.33 n + 5`.
- **Assembly, Statement, and Solution (`Main.lean`, `Statement.lean`, `Solution.lean`)**:
  - Combines the small-order bound, central exclusion, and both corner eliminations into the
    universal bound, and exports the universal slope-bound and regular-graph claims via `Statement.lean` and `Solution.lean`.

## Regular graphs (`RegularGraphs.lean`)

`RegularGraphs.lean` is independent of the degree bound above and uses only `Statement.lean` and `Defs.lean`. For an
`r`-regular graph it uses `boundaryCard G X` (defined in `Statement.lean`) for the number of edges with exactly one end in
`X`, and calls a nonempty vertex set an atom (`IsAtom G r A`) if it has fewer than `r` boundary
edges while each of its nonempty proper subsets has at least `r`. It proves:

- `isUnitTough_deleteEdges_of_no_small_cut`: if `3 ≤ r` and every nonempty proper vertex set
  has at least `r` boundary edges, deleting any edge leaves a unit-tough graph;
- `isUnitTough_deleteEdges_of_atom`: if `G` is unit-tough, `A` is an atom and at most one
  vertex of `A` other than `x`, `y` has a neighbour outside `A`, then deleting the edge `xy`
  leaves a unit-tough graph;
- `not_isMinimallyUnitTough_of_isRegularOfDegree_three` and
  `not_isMinimallyUnitTough_of_isRegularOfDegree_four`: no cubic and no 4-regular graph on a
  nonempty vertex type is minimally unit-tough;
- `minDegree_eq_two_of_regular_of_isMinimallyUnitTough`: a minimally unit-tough regular graph of
  degree at most four on at least three vertices has minimum degree two, which is Kriesell's
  conjecture for these graphs;
- `regular_isMinimallyUnitTough_dichotomy`: a minimally unit-tough regular graph on at least
  three vertices has degree two, or degree `r ≥ 5` and a vertex set `X` with
  `2 < boundaryCard G X < r`.

Kriesell's conjecture for regular graphs of degree five or more is not settled by this file.
The paper proofs and the computer checks are in `experiments/kriesell-regular-graphs/`.

## File inventory

- `Statement.lean`: core definitions `compCount`, `IsUnitTough`, `IsMinimallyUnitTough`, and `boundaryCard`, together with the 7 public `Claim.*` specifications (`Claim.kriesellUniversalSlopeBound_proved`, `Claim.minimally_unit_tough_minDegree_lt_rat`, `Claim.minimally_unit_tough_strictly_improves_ksv`, `Claim.not_isMinimallyUnitTough_of_isRegularOfDegree_three`, `Claim.not_isMinimallyUnitTough_of_isRegularOfDegree_four`, `Claim.minDegree_eq_two_of_regular_of_isMinimallyUnitTough`, `Claim.regular_isMinimallyUnitTough_dichotomy`).
- `Defs.lean`: `IsCriticalCut`, `compVerts`, `exists_critical_cut`, `card_union_neighbors_le_of_critical_cut`.
- `CutSizeBound.lean`: `exists_min_compVerts`, `critical_cut_ge_deg_sub_pair`.
- `EdgeCounting.lean`: `crossEdgeCount`, `missingEdgeCount`, `lowerPoly`, `upperLeftPoly`,
  `upperRightPoly`, `splitBeta`, `CutCountingBounds`, `cut_counting_bounds`,
  `minimally_unit_tough_triple_deg_bound`, `not_beta_in_central_interval`.
- `CornerElimination.lean`: `card_comps_le_card_of_hit`, `common_neighbor_mem_critical_cut`,
  `absurd_low_beta_corner`, `absurd_high_beta_corner`.
- `Main.lean`: `minimally_unit_tough_deg_bound`, `minimally_unit_tough_minDegree_lt`,
  `minimally_unit_tough_minDegree_lt_rat_aux`, `minimally_unit_tough_strictly_improves_ksv_aux`.
- `RegularGraphs.lean`: `IsClosedFamily`, `IsAtom`,
  `isUnitTough_deleteEdges_of_no_small_cut`, `isUnitTough_deleteEdges_of_atom`,
  `exists_edge_deleteEdges_isUnitTough_of_two_edge_atom`,
  `exists_edge_deleteEdges_isUnitTough_of_regular`, `not_isMinimallyUnitTough_of_regular`,
  `not_isMinimallyUnitTough_of_isRegularOfDegree_three_aux`,
  `not_isMinimallyUnitTough_of_isRegularOfDegree_four_aux`,
  `minDegree_eq_two_of_regular_of_isMinimallyUnitTough_aux`,
  `regular_isMinimallyUnitTough_dichotomy_aux`.
- `Solution.lean`: public proofs of all 7 `Claim.*` theorems (`kriesellUniversalSlopeBound_proved`, `minimally_unit_tough_minDegree_lt_rat`, `minimally_unit_tough_strictly_improves_ksv`, `not_isMinimallyUnitTough_of_isRegularOfDegree_three`, `not_isMinimallyUnitTough_of_isRegularOfDegree_four`, `minDegree_eq_two_of_regular_of_isMinimallyUnitTough`, `regular_isMinimallyUnitTough_dichotomy`).

## Verification

```bash
lake build TruthMines.Results.KriesellMinimallyTough.Solution
python3 -E -B tools/verify_lean.py --compiled --require-compiled TruthMines/Results/KriesellMinimallyTough/*.lean
```
