# Contraction-Critical Kempe Obstructions and Sharp Degree-9 Neighborhood Classification for `K_7`-Minor-Free Graphs

Lean 4 formalization advancing the structural theory of `8`-minor-critical `K_7`-minor-free graphs
toward `7`-colorability of `K_7`-minor-free graphs. While Hadwiger's conjecture at `t = 7` asserts
that every `K_7`-minor-free graph is `6`-colorable (equivalently, no `7`-minor-critical
`K_7`-minor-free graph exists), even the relaxed `7`-colorability bound—improving the
Albar–Gonçalves `8`-colorability theorem ([*J. Graph Theory* **88** (2018), 154–173](https://doi.org/10.1002/jgt.22203)) and
equivalent to the nonexistence of `8`-minor-critical `K_7`-minor-free graphs—remains open. We
sharpen Theorem 1.2(iii) of Rolek, Song, and Thomas (*European J. Combin.* **110** (2023), 103711,
`arXiv:2208.07335`) for `8`-minor-critical `K_7`-minor-free graphs while eliminating all reliance on
Mader's `7`-connectivity theorem (1968) and using zero `native_decide`.

## Main Results

1. **Exact `916`-Type `δ = 4` Classification on Nine Vertices and Host-Graph `929`-Type `δ ≥ 4`
   Degree-9 Classification (`nine_vertex_exact_minDegree_four_kempe_or_iso_planarTripartiteNineGraph`,
   `iso_planarTripartiteNineGraph_of_degree_nine_minDegree_four`,
   `degree_nine_sharp_neighborhood_classification`)**:
   On `9` vertices, there are `929` isomorphism types of simple graphs with minimum degree `δ ≥ 4`,
   clique number `ω ≤ 3` (`K_4`-free), and independence number `α ≤ 3` (equivalently `α = 3` by
   `R(4, 3) = 9`): `916` have exact minimum degree `δ = 4`, `12` have `δ = 5`, and `1` has `δ = 6`
   (`K_{3,3,3}`). Across the exact `δ = 4` types with
   `ω ≤ 3` and `α ≤ 3` the Lean theorem
   `nine_vertex_exact_minDegree_four_kempe_or_iso_planarTripartiteNineGraph` proves
   that each graph admits an independent-triple idempotent Kempe star-forest `K_6` minor
   (`HasIndepTripleKempeSixMinor`) or is isomorphic to the `19`-edge graph `H_{9,19}`.
   An independent enumeration with nauty and an exhaustive check of hub maps and connected
   branch sets found the minor in exactly 915 types. The only exception has graph6 encoding
   `HEherZs` and is isomorphic to `H_{9,19}`. At any degree-`9` vertex `u` of an `8`-minor-critical
   `K_7`-minor-free graph `G` whose open neighborhood is `K_4`-free, Dirac's independent-set bound
   forces `α(G[N_G(u)]) ≤ 3` (hence `α = 3`), our computer-free and Mader-free bound
   `exists_neighbor_inner_degree_le_four_of_degree_nine_no_four_clique` forces `δ(G[N_G(u)]) ≤ 4`
   (ruling out all `13` types with `δ ∈ {5, 6}`), and lifting `HasIndepTripleKempeSixMinor` via
   `hasCliqueMinor_of_indep_kempe_star_forest` rules out `915` of the `916` exact `δ = 4` types.
2. **Kempe Obstruction for the `12` `4`-Regular `K_4`-Free Types with `α = 3` and Host-Graph
   Exclusion of All `4`-Regular `K_4`-Free Degree-9 Neighborhoods
   (`four_regular_nine_vertex_no_four_clique_indep_three_kempe_minor`,
   `not_four_regular_neighborhood_of_degree_nine_no_four_clique`)**:
   On `9` vertices, there are `14` isomorphism types of `4`-regular `K_4`-free graphs: `12` have
   independence number `α = 3` and `2` have independence number `α = 4`. Restricting to
   `α ≤ 3` (hence exact independence number `α = 3`),
   `four_regular_nine_vertex_no_four_clique_indep_three_kempe_minor` proves that all `12` types
   satisfy `HasIndepTripleKempeSixMinor`. In an `8`-minor-critical `K_7`-minor-free host graph
   (`not_four_regular_neighborhood_of_degree_nine_no_four_clique`), Dirac's contraction-critical
   bound rules out the `2` types with `α = 4` and Kempe star-forest lifting rules out the `12` types
   with `α = 3`, excluding all `14` `4`-regular `K_4`-free types as open degree-`9` neighborhoods;
   every `K_4`-free degree-`9` neighborhood with `δ(G[N_G(u)]) ≥ 4` therefore has exact `δ = 4`,
   degree sequence `(4, 4, 4, 4, 4, 4, 4, 5, 5)` (`19` edges), `χ ≤ 3`, and two adjacent degree-`5`
   vertices.
3. **Kernel-Verified Sharpness Against Exterior Component Contractions
   (`planarTripartiteNineGraph_not_hasCliqueMinor_five`,
   `apexJoin_two_planarTripartiteNineGraph_not_hasCliqueMinor_seven`)**:
   `planarTripartiteNineGraph` (`H_{9,19}`) is `3`-colorable and `K_5`-minor-free, and its
   two-apex join `K_2 + H_{9,19}` (`apexJoin 2 planarTripartiteNineGraph`) is `K_7`-minor-free,
   so the closed neighborhood together with a single contracted exterior component cannot
   contain a `K_7` minor, even with all possible edges from that component to the neighborhood.
4. **Mader-Free Degree-8 `K_4 ⊔ K_4` Partition and `(α_0, c(h_0))`-Augmented Kempe Star-Forest
   Lifts (`exists_two_disjoint_four_cliques_of_degree_eight`,
   `hasCliqueMinor_of_indep_kempe_star_forest_with_alpha_hub`)**:
   Every degree-`8` vertex `u` of an `8`-minor-critical `K_7`-minor-free graph has `N_G(u)`
   partitioned into two vertex-disjoint `4`-cliques (hence two `5`-cliques in `G[N_G[u]]` meeting
   only at `u`), proved unconditionally without Mader's `7`-connectivity theorem.

## Module Structure

- `CliqueMinors.lean`: connected-bag clique minor models (`CliqueMinorModel`, `HasCliqueMinor`),
  quotient lifting (`hasCliqueMinor_of_bagQuotient`), `IsMinorCritical`, and contraction-critical
  descent (`exists_minorCritical_of_not_colorable`,
  `colorable_of_no_cliqueMinor_iff_minorCritical`, distinguishing `k = 7` for `6`-colorability /
  Hadwiger at `t = 7` from `k = 8` for `7`-colorability).
- `CriticalObstructions.lean`: contraction-critical Dirac independent-set degree bound
  `k + |I| ≤ deg_G(u) + 2`, `δ(G) ≥ 8`, Dirac clique-separator and Albar–Gonçalves (`2018`)
  split-separator exclusions, and `2`-set multi-hub Kempe star-forest minor lifting.
- `NeighborhoodStructure.lean`: general independent-set Kempe star-forest lift
  `hasCliqueMinor_of_indep_kempe_star_forest` (attaining `k + |I| = deg_G(u) + 2`), conditional
  degree-`8` `K_4 ⊔ K_4` upgrades, `ramsey_three_three_six`, and closed-neighborhood `4`-cliques at
  degree `9`.
- `UnconditionalNeighborhoods.lean`: `(α_0, c(h_0))`-augmented Kempe star-forest lift
  `hasCliqueMinor_of_indep_kempe_star_forest_with_alpha_hub`, Mader-free degree-`8`
  `K_4`-existence (`exists_four_clique_of_degree_eight`), `ramsey_four_three_nine`, and Mader-free
  & computer-free exclusion of `δ(G[N_G(u)]) ≥ 5` at degree `9`
  (`exists_neighbor_inner_degree_le_four_of_degree_nine_no_four_clique`, eliminating the `12` types
  with `δ = 5` and `1` type with `δ = 6` among the `929` `δ ≥ 4` types).
- `DeltaFourCertificates.lean`: pure core-Lean-4 (`Eq.refl true`, zero `native_decide`) decision
  trees `canonTree` (`25` canonical independent-triple incidence types, `2,702` leaves) and
  `rootTopTree` (`774` leaves) rooted at a degree-`4` vertex, covering all `916` exact `δ = 4`
  (`ω ≤ 3`, `α ≤ 3`) isomorphism types on `9` vertices.
- `DegreeNineDeltaFourClassification.lean`: `planarTripartiteNineGraph` (`3`-colorability,
  `K_5`-minor-freeness, and `K_2 + H_{9,19}` `K_7`-minor-freeness), standalone `9`-vertex theorems
  `nine_vertex_exact_minDegree_four_kempe_or_iso_planarTripartiteNineGraph` (`916` types) and
  `four_regular_nine_vertex_no_four_clique_indep_three_kempe_minor` (`12` types with `α = 3`), and
  host-graph theorems `iso_planarTripartiteNineGraph_of_degree_nine_minDegree_four` (`929` `δ ≥ 4`
  types), `not_four_regular_neighborhood_of_degree_nine_no_four_clique`, and
  `degree_nine_sharp_neighborhood_classification`.
- `Statement.lean` & `Solution.lean`: six settled `Claim.*` statements and pure-kernel proofs
  (`nineVertexExactMinDegreeFourClassification`, `fourRegularNineVertexIndepThreeKempeObstruction`,
  `degreeNineSharpNeighborhoodClassification`, `degreeNineNoFourRegularNeighborhood`,
  `planarTripartiteTwoApexJoinNoK7Minor`, and `minorCritical_eight_obstruction_summary`).
- `Questions.lean`: open `7`-colorability (`k = 8`), `6`-colorability (Hadwiger's conjecture at
  `t = 7`, `k = 7`), global `planarTripartiteNineGraph` exclusion, and Linear Hadwiger frontier
  questions.
