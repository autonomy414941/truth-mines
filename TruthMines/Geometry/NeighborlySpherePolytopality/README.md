# Polytopality of Firsching's Neighborly 3-Sphere `F374225`

This directory contains a complete, zero-`sorry`, zero-`native_decide` Lean 4 formalization of the
4-dimensional polytope realizability of Firsching's 12-vertex neighborly 3-sphere `F374225`
(settling M. Firsching, *Realizability and inscribability for simplicial polytopes via nonlinear
optimization*, [*Math. Program.* 166 (2017), 273–295](https://doi.org/10.1007/s10107-017-1120-0),
[arXiv:1508.02531v2](https://arxiv.org/abs/1508.02531v2), Theorem 21(iv) and the first half of
Question 4), directly over Mathlib's `convexHull ℝ`, `Set.extremePoints ℝ`, `AffineIndependent ℝ`,
`affineSpan ℝ`, and `Matrix.det`:

1. **Specification** ([Statement.lean](Statement.lean)): defines the 12 explicit integer points
   `f374225IntPoint : Fin 12 → Fin 4 → ℤ` (with `|coord| ≤ 70794`), their real embedding
   `f374225Point : Fin 12 → (Fin 4 → ℝ)`, the 54 tetrahedral facets `f374225Facets`, edges, ridges,
   supporting hyperplanes, `f374225Polytope`, and the closed claim `Claim.firschingF374225Polytopality`.
2. **Explicit data and 4D determinant primitives** ([Proof/Data.lean](Proof/Data.lean)): proves the
   coordinate bound, facet list properties, exact 4D determinant and cross-product primitives
   (`dot4`, `det4`, `cross4`, `orient5`, `facetNormalInt`, `sideValInt`), and strictly-sorted
   `Finset` extraction lemmas.
3. **2-neighborly closed 3-pseudomanifold combinatorics** ([Proof/Combinatorics.lean](Proof/Combinatorics.lean)):
   proves in the Lean kernel that `f374225Facets` consists of `54` four-element facets, contains
   all `66 = C(12, 2)` edges (2-neighborly), has `108` three-element ridges each belonging to
   **exactly two** facets, and has a connected dual facet-ridge graph (`f374225_facet_graph_connected`).
4. **4D convex geometry and polytopal realization of `F374225`** ([Proof/Realization.lean](Proof/Realization.lean)):
   proves the exact bridge `det_matrix4_eq_det4` to Mathlib's `Matrix.det`, general 4D convex hull
   and supporting hyperplane geometry, performs a single-pass kernel verification (`decide`, zero
   `native_decide`) over all `495 = C(12, 4)` four-tuples (covering all `792 = C(12, 5)` five-point
   orientations), and proves `firschingF374225Polytopality_proof`:
   * strict general position (all `792` five-tuples affinely independent, `f374225Point` injective,
     at most `4` vertices on any nontrivial hyperplane, `affineSpan ℝ f374225Polytope = ⊤`);
   * each of the `54` facets `F ∈ f374225Facets` spans a strict supporting hyperplane `H_F` with
     `f374225Polytope ∩ H_F = convexHull ℝ (f374225Point '' F)` a 3-simplex facet, and
     `Set.extremePoints ℝ f374225Polytope = Set.range f374225Point`;
   * exact 4-subset characterization and unique facet identification for every nontrivial supporting
     hyperplane containing at least `4` vertices.
5. **Gateway** ([Theorem.lean](Theorem.lean)): exports `TruthMines.Geometry.NeighborlySpherePolytopality.firschingF374225Polytopality : Claim.firschingF374225Polytopality`.

Landmark record: [landmarks/firsching-polytopality.json](../../../landmarks/firsching-polytopality.json).

Scope note: this formalization proves that `F374225` is polytopal, answering the first half of
Firsching (2017, Question 4) and settling the single open case of Theorem 21(iv). The corollary
total of `556,062` combinatorial types of 12-vertex neighborly 4-polytopes additionally relies on
the prior Miyata–Padrol (2015) enumeration and Firsching's (2017) classification of the other
`556,143` neighborly oriented matroids, which are not formalized here. Inscribability of `F374225`
(second half of Question 4), the 14-vertex sphere `T2775` (Question 5), and inscribability of the
thirteen 10-vertex polytopes (Question 2) remain separate and open.

All proofs depend only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`),
with no `sorry`, no `native_decide`, and no broad `import Mathlib`.

## Verification

Build and audit this concept from the repository root:

```bash
lake build TruthMines.Geometry.NeighborlySpherePolytopality.Theorem
python3 tools/verify_lean.py --compiled --require-compiled \
  TruthMines/Geometry/NeighborlySpherePolytopality/Statement.lean \
  TruthMines/Geometry/NeighborlySpherePolytopality/Theorem.lean \
  TruthMines/Geometry/NeighborlySpherePolytopality/Proof/Data.lean \
  TruthMines/Geometry/NeighborlySpherePolytopality/Proof/Combinatorics.lean \
  TruthMines/Geometry/NeighborlySpherePolytopality/Proof/Realization.lean
python3 tools/check_concepts.py
```
