# Exact Ear-Intersecting Kalai–Meagher Conjecture for Polygon Triangulations

Registered in the Palomar Registry as [`PALOMAR-2026-12-06-000008`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-06-000008&version=1) (standalone package [`truth-mines/ear-intersecting-triangulations`](https://github.com/truth-mines/ear-intersecting-triangulations)).

This directory unconditionally proves the **Exact Ear-Intersecting Kalai–Meagher Conjecture** with full star uniqueness for every convex `sides`-gon with `sides ≥ 4`, completely resolving the main open problem of Imre Leader and Ta Sheng Tan, *Some results on intersecting families of triangulations* (`arXiv:2610.39116v1`), and tightening their Theorem 3 finite upper bound `T_{n-1} + T_{n-3} = (17/16 + o(1)) T_{n-1}` to the exact extremal bound `T_{n-1} = C_{n-3}` for all `n ≥ 4`. Every proof uses standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`, no custom axioms, and no `native_decide`.

## Theorem statement

For every `sides ≥ 4`, let `Triangulation sides` be the type of triangulations of a convex `sides`-gon (represented as pairwise non-crossing `(sides - 3)`-element sets of internal chords), and let `allEars sides hsides` be the set of ear chords cutting off a single apex vertex. A family `fam : Finset (Triangulation sides)` is *ear-intersecting* (`IsEarIntersecting hsides fam`) if every two triangulations in `fam` share at least one ear chord.

The main theorem (`kalai_meagher_ear_intersecting_theorem`) proves that for every `sides ≥ 4` and every ear-intersecting family `fam`:

- `fam.card ≤ polyTriangCount (sides - 1)` (where `polyTriangCount m = catalan (m - 2)`), and
- `fam.card = polyTriangCount (sides - 1)` if and only if `fam = earStar sides ear` for some `ear ∈ allEars sides hsides`.

## Proof architecture

The proof is completely elementary and discrete (avoiding integral representations and analytic asymptotics) and combines six layers:

1. **Catalan and Ear-Avoidance Weights (`CatalanWeights.lean`)**:
   - Defines `polyTriangCount`, the iterated forward-difference weights `earAvoidWeight`, and the induced non-crossing cube level weights `cubeWeight`, `withEarWeight`, and `avoidEarWeight`.
   - Proves the exact three-term discrete recurrence for `earAvoidWeight` (`earAvoidWeight_recurrence`) and simultaneous positivity and ratio envelopes (`earAvoidWeight_pos`, `earAvoidWeight_slack_succ_ge`, `earAvoidWeight_slack_succ_le`), deriving the discrete weight-ratio bound `7 * w(slack, avoid) ≤ 3 * w(slack, avoid + 1)` for `slack ≥ 1`, `slack + avoid ≥ 7` (`seven_mul_earAvoidWeight_le_three_mul`) as well as monotonicity (Leader–Tan Lemma 4), the exact shift identity `w_A(r) = w_H(r - 1)`, binomial sum identities, and all Catalan inequalities for `sides ≥ 15`.
2. **Left-Shifting, Borg's Theorem, and Frankl Reflection (`CrossIntersection.lean`)**:
   - Formalizes standard left-shift compression `leftShift`, proves **Borg's Cross-Intersection Theorem** (`borg_hereditary_compressed`, Borg 2015, Theorem 2.1; Leader–Tan Theorem 9), lifts it via Abel summation to `weighted_borg_product_bound`, proves the **Frankl Reflection Injection** (`frankl_reflection_level_le`, `frankl_reflection_weighted`), and establishes the one-by-one left-shift degree dichotomy (`leftShift_degree_or_total_lt`).
3. **Kruskal–Katona Complementary-Level Bounds (`KruskalBounds.lean`)**:
   - Combines Mathlib's `Finset.iterated_kk` and `Finset.kruskal_katona_lovasz_form` with regular-bipartite double counting to prove the complementary-level inequality (`crossIntersecting_complementary_level_bound`), the **High-Degree Strict Bound** (`high_degree_strict_bound`, for `sides ≥ 6`), and the **Shifted-Level Bound** (`shifted_level_bound`, `shifted_level_sum_bound`, for `sides ≥ 15`).
4. **Convex Polygon Combinatorics (`Polygon.lean`)**:
   - Builds cyclic vertex arithmetic, chords, crossing, rotational equivalences, `Triangulation`, the apex-triangle decomposition (`card_triangulation_eq`), ear-cutting (`earCutEquiv`, `card_earStar`), existence of two ears for `sides ≥ 5` (`pair_le_card_ears`), exact Catalan and ear-avoidance fiber counts on non-crossing ear cubes (`card_triangulations_inter_eq_noncrossing`, `card_triangulations_withEar_inter_eq`, `card_triangulations_avoidEar_inter_eq`), the adjacent ear-swap bijection (`earSwapEquiv`, `mem_earSwapEquiv_chord_iff`), and exact half-ear counts for hexagons (`2`) and octagons (`4`).
5. **Ear Compression and Range-Cover Reductions (`EarCompression.lean`)**:
   - Implements bidirectional adjacent ear swapping (`adjEarSwap`) and unified single-move non-maximal ear compression (`earCompress`) directly on triangulation families, preserving cardinality identically and tracking per-ear degrees without intermediate fiber closures.
   - Reduces the middle-degree and high-degree regimes (`sides ≥ 6`) to non-crossing ear cubes (`borg_ear_product_bound`, `high_degree_ear_strict_bound`).
   - Proves the pair-intersection corollary used in Leader–Tan Theorem 3 (`exists_rotated_small_pair_intersection`: applying the cross-intersection product bound of Leader–Tan Lemma 8 to `F_{0,2}` and `F_{1,3}` yields `|F_{0,2}| * |F_{1,3}| ≤ T_{n-3}^2`, hence after an optional cyclic rotation `|F_{0,2}| ≤ T_{n-3}` for `sides ≥ 15`).
   - Establishes the range-cover bounds (`cross_cube_range_cover`, `intersecting_cube_range_cover`) and parity-aware low-degree compression schedules to prove `low_degree_ear_strict_large` (`fam.card < T_{n-1}` when `max earDeg ≤ T_{n-2}` and `sides ≥ 15`).
6. **Complete Assembly (`Main.lean` and `Statement.lean` / `Solution.lean`)**:
   - Handles `sides = 4` and `sides = 5` directly, combines intermediate-degree convexity (`intermediate_degree_ear_strict_bound`), low-degree small-polygon double counting (`low_degree_ear_strict_small`, with a 5-ear augmentation contradicting the intermediate-degree bound at `sides = 14`), high-degree strictness, and `low_degree_ear_strict_large` into `kalai_meagher_ear_intersecting_theorem`, and registers `KalaiMeagherEarIntersectingConjecture` as proved.

## File inventory

- `CatalanWeights.lean`: `polyTriangCount`, `earAvoidWeight`, `cubeWeight`, `withEarWeight`, `avoidEarWeight`, discrete ratio envelopes, binomial sum identities, and Catalan inequalities.
- `CrossIntersection.lean`: `CrossIntersecting`, `SetIntersecting`, `leftShift`, `borg_hereditary_compressed`, `weighted_borg_product_bound`, `frankl_reflection_weighted`, and `leftShift_degree_or_total_lt`.
- `KruskalBounds.lean`: `downSet_level_card_le_complementary`, `crossIntersecting_complementary_level_bound`, `high_degree_strict_bound`, and `shifted_level_sum_bound`.
- `Polygon.lean`: `Chord`, `ChordsCross`, `earChord`, `allEars`, `Triangulation`, `IsEarIntersecting`, `earStar`, `card_triangulation_eq`, `card_earStar`, `pair_le_card_ears`, fiber counts, `earSwapEquiv`, and half-ear counts.
- `EarCompression.lean`: `IntersectsOn`, `CrossIntersectsOn`, `adjEarSwap`, `earCompress`, `borg_ear_product_bound`, `high_degree_ear_strict_bound`, `exists_rotated_small_pair_intersection`, `cross_cube_range_cover`, `intersecting_cube_range_cover`, and `low_degree_ear_strict_large`.
- `Main.lean`: `intermediate_degree_ear_strict_bound`, `low_degree_ear_strict_small`, `kalai_meagher_ear_intersecting_theorem`, `earIntersecting_card_le`, and `earIntersecting_card_eq_iff`.
- `Statement.lean` / `Solution.lean`: defines `Claim.kalaiMeagherEarIntersectingConjecture_proved` (**proved** by `kalaiMeagherEarIntersectingConjecture_proved`).

## Verification commands

Run these commands from the repository root:

```bash
lake build TruthMines
python3 -B tools/verify_lean.py --compiled --json TruthMines/Results/EarIntersectingTriangulations/*.lean
python3 -B -m mining
```
