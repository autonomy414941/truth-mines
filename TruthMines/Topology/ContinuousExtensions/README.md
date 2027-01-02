# Dugundji's Extension Theorem and Infinite-Dimensional Sphere Retraction

Machine-checked Lean 4 formalization of James Dugundji's (1951) extension theory for continuous
maps from closed subsets of metrizable spaces into locally convex real topological vector spaces,
its simultaneous isometric linear extension for bounded continuous functions into normed spaces,
and its landmark application to the unit ball and unit sphere of arbitrary infinite-dimensional
real normed spaces.

## Claims

All public claim propositions live in `TruthMines/Topology/ContinuousExtensions/Statement.lean` and
are proved with no `sorry` and only the standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) in `TruthMines/Topology/ContinuousExtensions/Theorem.lean`.

| Theorem (`TruthMines.Topology.ContinuousExtensions.*`) | Statement | Literature Locator |
|---|---|---|
| `dugundji_simultaneous_linear_extension` | For any metrizable space `X`, nonempty closed `A ⊆ X`, and locally convex real TVS `E`, there exists an `ℝ`-linear extension operator `Φ : C(A, E) →ₗ[ℝ] C(X, E)` extending every `f : C(A, E)` with `Set.range (Φ f) ⊆ convexHull ℝ (Set.range f)`. | Dugundji (1951), Theorems 4.1 & 5.1 |
| `dugundji_isometric_linear_extension` | For any metrizable space `X`, nonempty closed `A ⊆ X`, and real normed space `E`, there exists a linear isometry `Ψ : (A →ᵇ E) →ₗᵢ[ℝ] (X →ᵇ E)` extending every `f : A →ᵇ E` with `Set.range (Ψ f) ⊆ convexHull ℝ (Set.range f)`. | Dugundji (1951), Theorems 4.1 & 5.1 |
| `infinite_dim_sphere_retraction_and_contractibility` | In every (not necessarily complete) infinite-dimensional real normed space `E`, `Metric.closedBall (0 : E) 1` retracts continuously onto `Metric.sphere (0 : E) 1`, `Metric.sphere (0 : E) 1` is contractible, and `Metric.closedBall (0 : E) 1` admits a continuous fixed-point-free self-map. | Dugundji (1951), Theorems 6.2 & 6.3, Corollary 6.4 |

## Proof Architecture

- `TruthMines/Topology/ContinuousExtensions/Proof/Extension.lean`:
  Endows a metrizable space `X` with a compatible metric (`TopologicalSpace.metrizableSpaceMetric`),
  constructs a locally finite partition of unity on `Aᶜ` subordinate to the open ball cover
  `{B(u, infDist(u, A) / 3) | u ∈ Aᶜ}`, and chooses witness points `a u ∈ A` with
  `dist u (a u) < 2 * infDist u A`. The operator
  `Φ f x = f x` on `A` and `∑ᶠ u, φ u x • f (a u)` on `Aᶜ` is `ℝ`-linear, maps into
  `convexHull ℝ (Set.range f)`, and is continuous at every point of `A` by local convexity of `E`.
  Restricting `Φ` to bounded continuous functions into a real normed space yields an isometric
  linear extension `Ψ : (A →ᵇ E) →ₗᵢ[ℝ] (X →ᵇ E)` via convexity of `Metric.closedBall 0 ‖f‖`.
- `TruthMines/Topology/ContinuousExtensions/Proof/SphereRetraction.lean`:
  For any infinite-dimensional real normed space `E` (without completeness or strict convexity),
  recursively constructs a Riesz sequence `e : ℕ → E` with `‖e n‖ = 1` and
  `dist (e n) (span {e 0, ..., e (n - 1)}) ≥ 3 / 4`, embeds `[0, ∞)` as a closed piecewise-linear
  ray `γ : [0, ∞) → Metric.closedBall 0 (1 / 2)`, extends its continuous inverse
  `τ : range γ → [0, ∞)` to `Metric.closedBall (0 : E) 1` using
  `dugundji_simultaneous_linear_extension`, and obtains the fixed-point-free map
  `T x = γ (τ_ext x + 1)` into `Metric.closedBall 0 (1 / 2)`. Radial projection from `T x` through
  `x` to the unit sphere defines a continuous retraction `r : C(closedBall 0 1, sphere 0 1)`, and
  `H (s, x) = r ((1 - s) • x)` contracts `Metric.sphere (0 : E) 1`.

## Mathlib Comparison and Edge-Case Conventions

- All ambient definitions (`TopologicalSpace.MetrizableSpace`, `LocallyConvexSpace`, `convexHull`,
  `C(A, E)`, `A →ᵇ E`, `LinearIsometry`, `Metric.closedBall`, `Metric.sphere`, `ContractibleSpace`,
  `FiniteDimensional`) are imported directly from Mathlib with no duplicate local definitions.
- Mathlib's `Mathlib.Topology.TietzeExtension` covers real-valued (and product-of-reals) targets
  only, while `Mathlib.Topology.Semicontinuity.Michael` requires complete Fréchet targets; neither
  establishes Dugundji's extension theorem for arbitrary locally convex real topological vector
  spaces, simultaneous linear/isometric extension operators, or infinite-dimensional sphere
  retraction and contractibility.
- `A.Nonempty` is required in both extension theorems because `convexHull ℝ ∅ = ∅`, which makes
  `Set.range (Φ f) ⊆ convexHull ℝ (Set.range f)` impossible when `A = ∅` and `X` is nonempty. When
  `A = Set.univ`, the identity operator witnesses both statements; when `X` is empty, `A.Nonempty`
  is vacuous.
- `infinite_dim_sphere_retraction_and_contractibility` assumes only `NormedAddCommGroup E`,
  `NormedSpace ℝ E`, and `¬ FiniteDimensional ℝ E` (no completeness or strict convexity).

## Primary Literature

- James Dugundji (1951), *An extension of Tietze's theorem*, *Pacific Journal of Mathematics*
  1 (3), 353–367. DOI: `https://doi.org/10.2140/pjm.1951.1.353`.

## Verification

```bash
lake build TruthMines.Topology.ContinuousExtensions.Theorem
python3 tools/verify_lean.py --compiled --require-compiled \
  TruthMines/Topology/ContinuousExtensions/Statement.lean \
  TruthMines/Topology/ContinuousExtensions/Theorem.lean \
  TruthMines/Topology/ContinuousExtensions/Proof/Extension.lean \
  TruthMines/Topology/ContinuousExtensions/Proof/SphereRetraction.lean
python3 tools/check_submission.py --diff upstream/main
python3 tools/check_concepts.py
```
