module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Metrizable.Basic

/-!
# Dugundji's Extension Theorem and Infinite-Dimensional Sphere Retraction

Public definitions and claim statements for Dugundji's (1951) structure theory of continuous
extensions into locally convex real topological vector spaces and its application to the unit ball
and unit sphere of arbitrary infinite-dimensional real normed spaces.

## Primary literature

- James Dugundji (1951), *An extension of Tietze's theorem*, Pacific Journal of Mathematics 1 (3),
  353–367 (`https://doi.org/10.2140/pjm.1951.1.353`):
  - **Theorem 4.1** & **Theorem 5.1**: Simultaneous linear continuous extension from a closed
    subset of a metric space into a locally convex topological vector space, preserving the convex
    hull of the image, and its isometric specialization to bounded continuous functions into a
    normed space.
  - **Theorem 6.2**, **Theorem 6.3**, & **Corollary 6.4**: In every infinite-dimensional normed
    linear space, the closed unit ball retracts continuously onto the unit sphere, the unit sphere
    is contractible, and the closed unit ball admits a continuous fixed-point-free self-map.

## Mathlib comparison and edge-case conventions

- All topological, linear, convex, and metric notions are reused directly from Mathlib
  (`TopologicalSpace.MetrizableSpace`, `LocallyConvexSpace`, `convexHull`, `C(A, E)`, `A →ᵇ E`,
  `LinearIsometry`, `Metric.closedBall`, `Metric.sphere`, `ContractibleSpace`, `FiniteDimensional`)
  with zero local wrapper definitions.
- Mathlib's `Mathlib.Topology.TietzeExtension` treats real-valued (and product-of-reals) targets,
  and `Mathlib.Topology.Semicontinuity.Michael` requires complete Fréchet targets; neither
  establishes Dugundji's extension theorem for arbitrary (possibly non-complete) locally convex
  spaces, simultaneous linear/isometric extension operators, or infinite-dimensional sphere
  retraction and contractibility.
- In `dugundji_simultaneous_linear_extension` and `dugundji_isometric_linear_extension`, the
  hypothesis `A.Nonempty` is necessary for the convex-hull range inclusion
  `Set.range (Φ f) ⊆ convexHull ℝ (Set.range f)` when `X` is nonempty, because
  `convexHull ℝ ∅ = ∅`. When `A = Set.univ`, the identity operator already witnesses both claims;
  when `X` is empty, `A.Nonempty` is vacuously false.
- In `infinite_dim_sphere_retraction_and_contractibility`, no completeness (`CompleteSpace E`) or
  strict convexity assumption is imposed on `E`.
-/

set_option autoImplicit false

@[expose] public section

open scoped BoundedContinuousFunction

namespace TruthMines.Topology.ContinuousExtensions.Claim

universe u v

/-- **Dugundji's Simultaneous Linear Extension Theorem** (Dugundji 1951, Theorems 4.1 & 5.1):
for every metrizable space `X`, nonempty closed subset `A ⊆ X`, and locally convex real
topological vector space `E`, there exists an `ℝ`-linear extension operator
`Φ : C(A, E) →ₗ[ℝ] C(X, E)` extending every `f : C(A, E)` from `A` to `X` with
`Set.range (Φ f) ⊆ convexHull ℝ (Set.range f)`. -/
public def dugundji_simultaneous_linear_extension : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    {A : Set X} (_hA : IsClosed A) (_hAne : A.Nonempty)
    {E : Type v} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E],
    ∃ Φ : C(A, E) →ₗ[ℝ] C(X, E),
      (∀ (f : C(A, E)) (a : A), Φ f a.1 = f a) ∧
      (∀ f : C(A, E), Set.range (Φ f) ⊆ convexHull ℝ (Set.range f))

/-- **Borsuk–Dugundji Isometric Linear Extension Theorem** (Dugundji 1951, Theorems 4.1 & 5.1):
for every metrizable space `X`, nonempty closed subset `A ⊆ X`, and real normed space `E`, there
exists a linear isometry `Ψ : (A →ᵇ E) →ₗᵢ[ℝ] (X →ᵇ E)` extending every bounded continuous
function `f : A →ᵇ E` with `Set.range (Ψ f) ⊆ convexHull ℝ (Set.range f)`. -/
public def dugundji_isometric_linear_extension : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    {A : Set X} (_hA : IsClosed A) (_hAne : A.Nonempty)
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E],
    ∃ Ψ : (A →ᵇ E) →ₗᵢ[ℝ] (X →ᵇ E),
      (∀ (f : A →ᵇ E) (a : A), Ψ f a.1 = f a) ∧
      (∀ f : A →ᵇ E, Set.range (Ψ f) ⊆ convexHull ℝ (Set.range f))

/-- **Dugundji's Infinite-Dimensional Unit Sphere Retraction, Contractibility, and Failure of
Brouwer's Fixed-Point Property** (Dugundji 1951, Theorems 6.2 & 6.3, Corollary 6.4):
in every (not necessarily complete) infinite-dimensional real normed space `E`,
1. the closed unit ball `Metric.closedBall (0 : E) 1` admits a continuous retraction onto the unit
   sphere `Metric.sphere (0 : E) 1`,
2. the unit sphere `Metric.sphere (0 : E) 1` is contractible, and
3. the closed unit ball `Metric.closedBall (0 : E) 1` admits a continuous fixed-point-free
   self-map. -/
public def infinite_dim_sphere_retraction_and_contractibility : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (_hinf : ¬ FiniteDimensional ℝ E),
    (∃ r : C(Metric.closedBall (0 : E) 1, Metric.sphere (0 : E) 1),
      ∀ x : Metric.sphere (0 : E) 1, r ⟨x.1, Metric.sphere_subset_closedBall x.2⟩ = x) ∧
    ContractibleSpace (Metric.sphere (0 : E) 1) ∧
    (∃ f : C(Metric.closedBall (0 : E) 1, Metric.closedBall (0 : E) 1),
      ∀ x, f x ≠ x)

end TruthMines.Topology.ContinuousExtensions.Claim
