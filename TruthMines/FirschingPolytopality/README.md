# Polytopality of Firsching's Neighborly 3-Sphere `F374225`

This directory contains a complete, zero-`sorry`, zero-`native_decide` Lean 4 formalization of the
4-dimensional polytope realizability of Firsching's 12-vertex neighborly 3-sphere `F374225` from
`experiments/firsching-polytope-realizability/README.md` (settling M. Firsching, *Math. Program.*
166 (2017), Theorem 21(iv) and the first half of Question 4), directly over Mathlib's
`convexHull ℝ`, `Set.extremePoints ℝ`, `AffineIndependent ℝ`, `affineSpan ℝ`, and `Matrix.det`:

1. **Explicit data and 4D determinant primitives** (`Data.lean`): defines the 12 explicit integer
   points `f374225IntPoint : Fin 12 → Fin 4 → ℤ` (with `|coord| ≤ 70794`) from
   `experiments/firsching-polytope-realizability/certificates/f374225-realization.json`, their real
   embedding `f374225Point : Fin 12 → (Fin 4 → ℝ)`, the 54 tetrahedral facets `f374225Facets` from
   `experiments/firsching-polytope-realizability/sources/f374225-facets.txt`, exact 4D determinant
   and cross-product primitives (`dot4`, `det4`, `cross4`, `orient5`, `facetNormalInt`,
   `sideValInt`), and strictly-sorted `Finset` extraction lemmas.
2. **2-neighborly closed 3-pseudomanifold combinatorics** (`Combinatorics.lean`): proves in the Lean
   kernel that `f374225Facets` consists of `54` four-element facets, contains all `66 = C(12, 2)`
   edges (2-neighborly), has `108` three-element ridges each belonging to **exactly two** facets,
   and has a connected dual facet-ridge graph (`f374225_facet_graph_connected`).
3. **General 4D convex hull and supporting hyperplane geometry** (`ConvexGeometry.lean`): proves
   the exact bridge `det_matrix4_eq_det4` to Mathlib's `Matrix.det`, Cramer non-singularity,
   5-point affine independence and full 4-dimensionality (`affineSpan = ⊤`), hyperplane capacity
   `≤ 4` under strict general position, unique normal scaling (`linearMap_eq_scale_cross4`), exact
   facet intersection `convexHull ℝ (Set.range p) ∩ hyperplane φ c = convexHull ℝ (p '' F)`, and
   extreme point membership (`mem_extremePoints_of_supported_simplex`).
4. **Polytopal realization of `F374225`** (`Realization.lean`): performs a single-pass kernel
   verification (`decide`, zero `native_decide`) over all `495 = C(12, 4)` four-tuples (covering
   all `792 = C(12, 5)` five-point orientations) and proves:
   * strict general position (all `792` five-tuples affinely independent, `f374225Point` injective,
     at most `4` vertices on any nontrivial hyperplane, `affineSpan ℝ f374225Polytope = ⊤`);
   * each of the `54` facets `F ∈ f374225Facets` spans a strict supporting hyperplane `H_F` with
     `f374225Polytope ∩ H_F = convexHull ℝ (f374225Point '' F)` a 3-simplex facet, and
     `Set.extremePoints ℝ f374225Polytope = Set.range f374225Point`;
   * exact 4-subset characterization (`f374225_fourSubset_oneSided_iff`) and unique facet
     identification for every nontrivial supporting hyperplane containing at least `4` vertices
     (`f374225_supportingHyperplane_four_vertices_unique_facet`).
5. **Frontier registration** (`Questions.lean`): bundles all geometric and combinatorial results
   into `firsching_f374225_polytopality` and registers the settled `@[open_question]` declaration
   `FirschingF374225Polytopality` for `#frontier`.

Scope note (matching `experiments/firsching-polytope-realizability/README.md`): this formalization
proves that `F374225` is polytopal, answering the first half of Firsching (2017, Question 4) and
settling the single open case of Theorem 21(iv). The corollary total of `556,062` combinatorial
types of 12-vertex neighborly 4-polytopes additionally relies on the prior Miyata–Padrol (2015)
enumeration and Firsching's (2017) classification of the other `556,143` neighborly oriented
matroids, which are not formalized here. Inscribability of `F374225` (second half of Question 4),
the 14-vertex sphere `T2775` (Question 5), and inscribability of the thirteen 10-vertex polytopes
(Question 2) remain separate and open.

All proofs depend only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`),
with no `sorry`, no `native_decide`, and no broad `import Mathlib`.

## Verification

Build and audit all five modules from the repository root:

```bash
lake build TruthMines.FirschingPolytopality.Questions
python3 tools/verify_lean.py --compiled --jobs 2 --allow-no-theorems --timeout 900 --json TruthMines/FirschingPolytopality/*.lean
python3 -E -B -O experiments/firsching-polytope-realizability/verify.py
python3 -m unittest discover -s experiments/firsching-polytope-realizability -p "test_verify.py"
```
