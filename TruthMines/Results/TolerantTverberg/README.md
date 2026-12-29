# Universal Lower Bound for Tolerant Tverberg Numbers

This directory unconditionally formalizes a universal lower bound for tolerant Tverberg numbers:

$$N(d, k, t) \ge k(t + d + 1) - (d - 2) \qquad \text{for all } d \ge 2,\; k \ge 3,\; t \ge 1,$$

with planar base $N(2, k, t) \ge k(t + 3)$ and concrete flagship instances

- $N(2, 3, 1) \ge 12$,
- $N(3, 3, 1) \ge 14$,
- $N(2, 4, 1) \ge 16$,
- $N(2, 3, 2) \ge 15$.

Every proof is completely conceptual (zero brute-force enumeration over colorings), uses standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`), and has no `sorry`, no custom axioms, and no `native_decide`.

## Theorem statement

A finite subset `pts : Finset (Fin dim → ℝ)` admits a `tol`-tolerant `parts`-part Tverberg partition (`HasTolerantTverbergPartition dim parts tol pts`) if there exists a coloring `color : (Fin dim → ℝ) → Fin parts` such that after removing any subset `deleted ⊆ pts` of cardinality at most `tol`, the convex hulls of the surviving color classes still have a nonempty common intersection. The threshold `tolerantTverbergThreshold dim parts tol : ENat` is the infimum of all cardinalities forcing such a partition.

The main theorem (`exists_no_tolerant_tverberg_partition` and `tolerantTverbergThreshold_ge`) proves that for every `dim ≥ 2`, `parts ≥ 3`, and `tol ≥ 1`, there exists a finite set of `parts * (tol + dim + 1) - (dim - 1)` distinct points in `ℝ^dim` with no `tol`-tolerant `parts`-part Tverberg partition, certifying

`((parts * (tol + dim + 1) - (dim - 2) : ℕ) : ENat) ≤ tolerantTverbergThreshold dim parts tol`.

This strictly improves:
- Soberón's lower bound `parts * (tol + dim / 2 + 1)` (`universal_bound_strictly_improves_soberon`),
- Bereg–Haghpanah's planar bound `parts * (tol + 2) + min tol (parts / 2)` (`planar_bound_strictly_improves_bereg_haghpanah`), and
- lifted Mulzer–Stein bounds `parts * (tol + dim + 1) - dim` (`universal_bound_strictly_improves_mulzer_stein_lifted`).

## Proof architecture

1. **Definitions and Monotonicity (`Defs.lean`)**:
   - Imports the shared definitions of `HasTolerantTverbergPartition` and `tolerantTverbergThreshold`. [Tolerant partitions](../../Core/Geometry/TolerantPartition.lean)
   - Proves subset monotonicity (`hasTolerantTverbergPartition_mono`) and the witness-to-threshold bridge (`card_gt_of_no_tolerant_tverberg_partition`, `tolerantTverbergThreshold_ge_of_witness`).
2. **Farkas Separation and Perturbation Stability (`FarkasSeparation.lean`)**:
   - Defines `AffineFunctional`, `FarkasSeparation`, and `IndexedMultisetBlocked`, proving `not_nonempty_iInter_convexHull_of_farkas`.
   - Proves the **Perturbation Stability Lemma** (`exists_finset_witness_of_indexed_blocked`), showing that any Farkas-blocked finite multiset in `ℝ^dim` (`1 ≤ dim`) perturbs along a single coordinate axis to a genuine `Finset` of distinct points without losing any Farkas certificate.
   - Proves reusable single-vertex and two-vertex face-killing lemmas (`farkas_of_vertex_face`, `farkas_of_edge_face`) and linear coordinate pullback (`farkas_of_pullbackMatrix`).
3. **Planar Parabola Construction (`PlanarParabola.lean`)**:
   - Covers every planar case `parts ≥ 3`, `tol ≥ 1`, `(parts, tol) ≠ (3, 1)` (`exists_planar_parabola_witness`).
   - Distributes `parts * (tol + 3) - 1` points evenly over `2 * tol + 3` integer points `(r, r^2)` on `y = x^2`. Since `parts * (tol + 3) - 1 ≤ (2 * tol + 3) * (parts - 1)`, every vertex cluster has multiplicity at most `parts - 1`. Pigeonhole yields a color class of size at most `tol + 2`, and deleting `tol` points isolates either `∅`, a single vertex, or (by `exists_adjacent_in_odd_cycle`) a cyclically adjacent edge of the convex `(2 * tol + 3)`-gon, killed by an explicit tangent, chord, or roof functional.
4. **Planar Pentagon Construction (`PentagonLowerBound.lean`)**:
   - Covers the corner case `(dim, parts, tol) = (2, 3, 1)` (`exists_planar_pentagon_witness`, proving `N(2, 3, 1) ≥ 12`).
   - Places two copies at each vertex of the regular pentagon together with one copy at the origin. Every 3-coloring admits a single-point deletion producing either an empty class, a supporting vertex or adjacent edge of the pentagon, or a rotated copy (`farkas_pentagon_chord_rotated`) of a single exact chord-triple Farkas certificate (`farkas_pentagon_chord_canonical`).
5. **Hyperplane-and-Apex Lifting (`HyperplaneLifting.lean`)**:
   - Proves `exists_lifted_witness`: embedding any `count`-point counterexample from `ℝ^dim` into the zero-height hyperplane of `ℝ^(dim + 1)` and adjoining `parts - 1` strictly positive apex points increases the witness cardinality by `parts - 1` while preserving non-partitionability via a convex shadow projection.
6. **Assembly and Frontier (`Main.lean`, `Questions.lean`)**:
   - Combines the planar base with induction over `dim - 2` lifts to establish the universal lower bound, flagship instances, strict improvements over prior art, and named settled/open questions for `#frontier`.

## File inventory

- `Defs.lean`: `HasTolerantTverbergPartition`, `tolerantTverbergThreshold`, `hasTolerantTverbergPartition_mono`, `tolerantTverbergThreshold_ge_of_witness`.
- `FarkasSeparation.lean`: `AffineFunctional`, `FarkasSeparation`, `IndexedMultisetBlocked`, `farkas_of_pullbackMatrix`, `farkas_of_vertex_face`, `farkas_of_edge_face`, `exists_finset_witness_of_indexed_blocked`.
- `PlanarParabola.lean`: `parabolaVertex`, `parabolaCluster`, `exists_adjacent_in_odd_cycle`, `indexedMultisetBlocked_parabola`, `exists_planar_parabola_witness`.
- `PentagonLowerBound.lean`: `pentagonVertex`, `pentagonVertexSep`, `pentagonEdgeSep`, `farkas_pentagon_chord_canonical`, `farkas_pentagon_chord_rotated`, `indexedMultisetBlocked_pentagon`, `exists_planar_pentagon_witness`.
- `HyperplaneLifting.lean`: `liftBasePoint`, `liftApexPoint`, `exists_lifted_witness`.
- `Main.lean`: `exists_no_planar_tolerant_tverberg_partition`, `exists_no_tolerant_tverberg_partition`, `tolerant_tverberg_threshold_lower_bound`, `tolerantTverbergThreshold_ge`, flagship instances, and strict prior-art comparison theorems.
- `Statement.lean` / `Solution.lean`: declare and prove the 11 headline `Claim.*` propositions from `Main.lean`.
- `Questions.lean`: registers `UniversalTolerantTverbergLowerBound` and `PlanarTripleUnitTolerantTverbergLowerBound` (proved) alongside open follow-up questions.

## Verification commands

Run these commands from the repository root:

```bash
lake build TruthMines.Results.TolerantTverberg.Statement TruthMines.Results.TolerantTverberg.Solution TruthMines.Results.TolerantTverberg.Questions
python3 -B tools/verify_lean.py --compiled --json TruthMines/Results/TolerantTverberg/*.lean
```
