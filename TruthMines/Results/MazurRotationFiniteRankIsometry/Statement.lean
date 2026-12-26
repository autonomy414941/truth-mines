module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Statement for Convex-Transitive and Maximal Norms with a Finite-Rank Isometry

States the four headline theorems characterizing inner product spaces among
convex-transitive, almost transitive, and maximal normed spaces carrying a
nontrivial finite-rank surjective linear isometry.
-/

@[expose] public section

open Metric

namespace TruthMines.Results.MazurRotationFiniteRankIsometry

/-! ## Claims -/

/-- **Main theorem.** Let `X` be a real or complex normed space with a convex-transitive norm: for
every unit vector `x`, the closed convex hull of the orbit of `x` under the surjective linear
isometries of `X` is the closed unit ball. If `X` has a surjective linear isometry `T ≠ 1` such that
`T - 1` has finite rank, then the norm of `X` satisfies the parallelogram law. -/
def Claim.innerProductSpaceable_of_convexTransitive_of_finiteRank_isometry.{u_1, u_2} : Prop :=
  ∀ (𝕜 : Type u_1) [RCLike 𝕜] {X : Type u_2} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedSpace 𝕜 X] [IsScalarTower ℝ 𝕜 X],
    (∀ x : X, ‖x‖ = 1 →
      closure (convexHull ℝ {z | ∃ S : X ≃ₗᵢ[𝕜] X, S x = z}) = closedBall (0 : X) 1) →
    ∀ (T : X ≃ₗᵢ[𝕜] X), T ≠ 1 →
    FiniteDimensional 𝕜
      (LinearMap.range ((T.toLinearEquiv : X →ₗ[𝕜] X) - LinearMap.id)) →
    InnerProductSpaceable X

/-- **The almost transitive case.** Let `X` be a real or complex normed space with an almost
transitive norm: for unit vectors `x`, `y` and `ε > 0` some surjective linear isometry `S` satisfies
`‖S x - y‖ < ε`. If `X` has a surjective linear isometry `T ≠ 1` such that `T - 1` has finite rank,
then the norm of `X` satisfies the parallelogram law. -/
def Claim.innerProductSpaceable_of_almostTransitive_of_finiteRank_isometry.{u_1, u_2} : Prop :=
  ∀ (𝕜 : Type u_1) [RCLike 𝕜] {X : Type u_2} [NormedAddCommGroup X] [NormedSpace 𝕜 X],
    (∀ x y : X, ‖x‖ = 1 → ‖y‖ = 1 → ∀ ε : ℝ, 0 < ε → ∃ S : X ≃ₗᵢ[𝕜] X, ‖S x - y‖ < ε) →
    ∀ (T : X ≃ₗᵢ[𝕜] X), T ≠ 1 →
    FiniteDimensional 𝕜
      (LinearMap.range ((T.toLinearEquiv : X →ₗ[𝕜] X) - LinearMap.id)) →
    InnerProductSpaceable X

/-- **Maximal norms.** Let `X` be a real normed space whose norm is maximal: every equivalent norm
`N` that is invariant under the surjective linear isometries of `X` has no other surjective linear
isometries than those. Assume that for some `δ > 0` the closed convex hull of the orbit of every
unit vector contains the ball of radius `δ`. If `X` has a surjective linear isometry `T ≠ 1` such
that `T - 1` has finite rank, then the norm of `X` satisfies the parallelogram law. -/
def Claim.innerProductSpaceable_of_maximalNorm_of_finiteRank_isometry.{u_1} : Prop :=
  ∀ {X : Type u_1} [NormedAddCommGroup X] [NormedSpace ℝ X],
    (∀ N : Seminorm ℝ X, (∃ c C : ℝ, 0 < c ∧ ∀ x, c * ‖x‖ ≤ N x ∧ N x ≤ C * ‖x‖) →
      (∀ (S : X ≃ₗᵢ[ℝ] X) (x : X), N (S x) = N x) →
      ∀ g : X ≃ₗ[ℝ] X, (∀ x, N (g x) = N x) → ∀ x, ‖g x‖ = ‖x‖) →
    ∀ {δ : ℝ}, 0 < δ →
    (∀ x : X, ‖x‖ = 1 →
      closedBall (0 : X) δ ⊆ closure (convexHull ℝ {z | ∃ S : X ≃ₗᵢ[ℝ] X, S x = z})) →
    ∀ (T : X ≃ₗᵢ[ℝ] X), T ≠ 1 →
    FiniteDimensional ℝ
      (LinearMap.range ((T.toLinearEquiv : X →ₗ[ℝ] X) - LinearMap.id)) →
    InnerProductSpaceable X

/-- A nonzero real normed space is an inner product space if and only if its norm is
convex-transitive and it has an isometry `T ≠ 1` with `T - 1` of finite rank. -/
def Claim.innerProductSpaceable_iff_convexTransitive_and_finiteRank_isometry.{u_1} : Prop :=
  ∀ (X : Type u_1) [NormedAddCommGroup X] [NormedSpace ℝ X] [Nontrivial X],
    InnerProductSpaceable X ↔
      (∀ x : X, ‖x‖ = 1 →
        closure (convexHull ℝ {z | ∃ S : X ≃ₗᵢ[ℝ] X, S x = z}) = closedBall (0 : X) 1) ∧
      ∃ T : X ≃ₗᵢ[ℝ] X, T ≠ 1 ∧ FiniteDimensional ℝ
        (LinearMap.range ((T.toLinearEquiv : X →ₗ[ℝ] X) - LinearMap.id))

end TruthMines.Results.MazurRotationFiniteRankIsometry
