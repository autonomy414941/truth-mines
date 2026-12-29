module

public import TruthMines.Core.Analysis.FiniteDimensionalIsometry.InvariantForm
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import TruthMines.Results.MazurRotationFiniteRankIsometry.ConvexTransitive

/-!
# Convex-transitive spaces with a finite-rank isometry are inner product spaces

Let `X` be a real or complex normed space with a convex-transitive norm. If `X` has a surjective
linear isometry `T ≠ 1` with `T - 1` of finite rank, then `X` is an inner product space
(`innerProductSpaceable_of_convexTransitive_of_finiteRank_isometry`). For real `X` it is enough that
the norm is maximal and that, for some `δ > 0`, the closed convex hull of the orbit of every unit
vector contains the ball of radius `δ`
(`innerProductSpaceable_of_maximalNorm_of_finiteRank_isometry`). Completeness is not needed.

* The almost transitive case (`innerProductSpaceable_of_almostTransitive_of_finiteRank_isometry`)
  answers a problem of F. Cabello Sánchez, stated as Problem 8.9 in V. Ferenczi and C. Rosendal,
  *On isometry groups and maximal symmetry*, Duke Math. J. 162 (2013), and again as Problem 5.4 in
  F. Cabello Sánchez, V. Ferenczi and B. Randrianantoanina, *On Mazur rotations problem and its
  multidimensional versions*, arXiv:2012.08344. It was known when `T - 1` has rank one.
* In the convex-transitive case even the rank-one statement was open for real spaces: J. Talponen,
  *Convex-transitive characterizations of Hilbert spaces*, Proc. Roy. Soc. Edinburgh Sect. A 139
  (2009), notes that it is not known whether a real convex-transitive Banach space with an isometric
  reflection vector is a Hilbert space.
* J. Becerra Guerrero and A. Rodríguez-Palacios proved the rank-one statement for real spaces, in
  the convex-transitive and in the maximal case, when the identity component of the isometry group is
  nontrivial. In *Transitivity of the norm on Banach spaces*, Extracta Math. 17 (2002), they write
  that they do not know whether this assumption can be removed. It can, in both cases.
-/

@[expose] public section

open Metric
open TruthMines.Core.Analysis.FiniteDimensionalIsometry

namespace TruthMines.Results.MazurRotationFiniteRankIsometry

/-- An almost transitive norm is convex-transitive. -/
theorem isConvexTransitiveNorm_of_almostTransitive {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    (h : ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 → ∀ ε : ℝ, 0 < ε → ∃ S : E ≃ₗᵢ[ℝ] E, ‖S x - y‖ < ε) :
    IsConvexTransitiveNorm E := fun x hx => by
  have _ : Nontrivial E := ⟨x, 0, by rintro rfl; simp at hx⟩
  refine Set.Subset.antisymm ?_ ?_
  · refine closure_minimal (convexHull_min ?_ (convex_closedBall _ _)) isClosed_closedBall
    rintro _ ⟨S, rfl⟩
    simp [hx]
  · rw [← convexHull_sphere_eq_closedBall (0 : E) zero_le_one]
    refine convexHull_min (fun y hy => closure_mono (subset_convexHull ℝ _) ?_)
      (convex_convexHull ℝ _).closure
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨S, hS⟩ := h x y hx (by simpa using hy) ε hε
    exact ⟨S x, ⟨S, rfl⟩, by rwa [dist_comm, dist_eq_norm]⟩

section RestrictScalars

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedSpace 𝕜 X] [IsScalarTower ℝ 𝕜 X]

/-- A `𝕜`-linear isometry, viewed as a real-linear one. -/
def toRealIsometry (S : X ≃ₗᵢ[𝕜] X) : X ≃ₗᵢ[ℝ] X :=
  { S.toLinearEquiv.restrictScalars ℝ with norm_map' := S.norm_map }

@[simp] theorem toRealIsometry_apply (S : X ≃ₗᵢ[𝕜] X) (x : X) : toRealIsometry S x = S x := rfl

theorem toRealIsometry_ne_one {T : X ≃ₗᵢ[𝕜] X} (hT : T ≠ 1) : toRealIsometry T ≠ 1 := fun h =>
  hT (LinearIsometryEquiv.ext fun x => congrArg (fun S : X ≃ₗᵢ[ℝ] X => S x) h)

theorem isFiniteRankIsometry_toRealIsometry {T : X ≃ₗᵢ[𝕜] X}
    (hfin : FiniteDimensional 𝕜
      (LinearMap.range ((T.toLinearEquiv : X →ₗ[𝕜] X) - LinearMap.id))) :
    IsFiniteRankIsometry (toRealIsometry T) := by
  let M := LinearMap.range ((T.toLinearEquiv : X →ₗ[𝕜] X) - LinearMap.id)
  exact ⟨M.restrictScalars ℝ, Module.Finite.trans (R := ℝ) 𝕜 M, fun x => ⟨x, rfl⟩⟩

end RestrictScalars

/-- **Main theorem.** Let `X` be a real or complex normed space with a convex-transitive norm: for
every unit vector `x`, the closed convex hull of the orbit of `x` under the surjective linear
isometries of `X` is the closed unit ball. If `X` has a surjective linear isometry `T ≠ 1` such that
`T - 1` has finite rank, then the norm of `X` satisfies the parallelogram law. -/
theorem innerProductSpaceable_of_convexTransitive_of_finiteRank_isometry_proof
    (𝕜 : Type*) [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace 𝕜 X]
    [IsScalarTower ℝ 𝕜 X]
    (hct : ∀ x : X, ‖x‖ = 1 →
      closure (convexHull ℝ {z | ∃ S : X ≃ₗᵢ[𝕜] X, S x = z}) = closedBall (0 : X) 1)
    (T : X ≃ₗᵢ[𝕜] X) (hT : T ≠ 1)
    (hfin : FiniteDimensional 𝕜
      (LinearMap.range ((T.toLinearEquiv : X →ₗ[𝕜] X) - LinearMap.id))) :
    InnerProductSpaceable X := by
  refine innerProductSpaceable_of_convexTransitive (fun x hx => ?_) (toRealIsometry_ne_one hT)
    (isFiniteRankIsometry_toRealIsometry hfin)
  refine Set.Subset.antisymm ?_ ?_
  · refine closure_minimal (convexHull_min ?_ (convex_closedBall _ _)) isClosed_closedBall
    rintro _ ⟨S, rfl⟩
    simp [hx]
  · rw [← hct x hx]
    refine closure_mono (convexHull_mono ?_)
    rintro _ ⟨S, rfl⟩
    exact ⟨toRealIsometry S, rfl⟩

/-- **The almost transitive case.** Let `X` be a real or complex normed space with an almost
transitive norm: for unit vectors `x`, `y` and `ε > 0` some surjective linear isometry `S` satisfies
`‖S x - y‖ < ε`. If `X` has a surjective linear isometry `T ≠ 1` such that `T - 1` has finite rank,
then the norm of `X` satisfies the parallelogram law. -/
theorem innerProductSpaceable_of_almostTransitive_of_finiteRank_isometry_proof
    (𝕜 : Type*) [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (htrans : ∀ x y : X, ‖x‖ = 1 → ‖y‖ = 1 → ∀ ε : ℝ, 0 < ε → ∃ S : X ≃ₗᵢ[𝕜] X, ‖S x - y‖ < ε)
    (T : X ≃ₗᵢ[𝕜] X) (hT : T ≠ 1)
    (hfin : FiniteDimensional 𝕜
      (LinearMap.range ((T.toLinearEquiv : X →ₗ[𝕜] X) - LinearMap.id))) :
    InnerProductSpaceable X := by
  let _ : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  have _ : IsScalarTower ℝ 𝕜 X := RestrictScalars.isScalarTower ℝ 𝕜 X
  refine innerProductSpaceable_of_convexTransitive
    (isConvexTransitiveNorm_of_almostTransitive fun x y hx hy ε hε => ?_)
    (toRealIsometry_ne_one hT) (isFiniteRankIsometry_toRealIsometry hfin)
  obtain ⟨S, hS⟩ := htrans x y hx hy ε hε
  exact ⟨toRealIsometry S, hS⟩

/-- **Maximal norms.** Let `X` be a real normed space whose norm is maximal: every equivalent norm
`N` that is invariant under the surjective linear isometries of `X` has no other surjective linear
isometries than those. Assume that for some `δ > 0` the closed convex hull of the orbit of every
unit vector contains the ball of radius `δ`. If `X` has a surjective linear isometry `T ≠ 1` such
that `T - 1` has finite rank, then the norm of `X` satisfies the parallelogram law. -/
theorem innerProductSpaceable_of_maximalNorm_of_finiteRank_isometry_proof
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hmax : ∀ N : Seminorm ℝ X, (∃ c C : ℝ, 0 < c ∧ ∀ x, c * ‖x‖ ≤ N x ∧ N x ≤ C * ‖x‖) →
      (∀ (S : X ≃ₗᵢ[ℝ] X) (x : X), N (S x) = N x) →
      ∀ g : X ≃ₗ[ℝ] X, (∀ x, N (g x) = N x) → ∀ x, ‖g x‖ = ‖x‖)
    {δ : ℝ} (hδ : 0 < δ)
    (hhull : ∀ x : X, ‖x‖ = 1 →
      closedBall (0 : X) δ ⊆ closure (convexHull ℝ {z | ∃ S : X ≃ₗᵢ[ℝ] X, S x = z}))
    (T : X ≃ₗᵢ[ℝ] X) (hT : T ≠ 1)
    (hfin : FiniteDimensional ℝ
      (LinearMap.range ((T.toLinearEquiv : X →ₗ[ℝ] X) - LinearMap.id))) :
    InnerProductSpaceable X :=
  innerProductSpaceable_of_maximalNorm hδ hhull hmax hT
    (isFiniteRankIsometry_toRealIsometry (𝕜 := ℝ) hfin)

/-- A nonzero real normed space is an inner product space if and only if its norm is
convex-transitive and it has an isometry `T ≠ 1` with `T - 1` of finite rank. -/
theorem innerProductSpaceable_iff_convexTransitive_and_finiteRank_isometry_proof
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [Nontrivial X] :
    InnerProductSpaceable X ↔
      (∀ x : X, ‖x‖ = 1 →
        closure (convexHull ℝ {z | ∃ S : X ≃ₗᵢ[ℝ] X, S x = z}) = closedBall (0 : X) 1) ∧
      ∃ T : X ≃ₗᵢ[ℝ] X, T ≠ 1 ∧ FiniteDimensional ℝ
        (LinearMap.range ((T.toLinearEquiv : X →ₗ[ℝ] X) - LinearMap.id)) := by
  constructor
  · intro h
    let _ : InnerProductSpace ℝ X := InnerProductSpace.ofNorm ℝ h.parallelogram_identity
    refine ⟨isConvexTransitiveNorm_of_almostTransitive fun x y hx hy ε hε =>
      ⟨(Submodule.span ℝ {x - y})ᗮ.reflection, ?_⟩, ?_⟩
    · rw [Submodule.reflection_sub (hx.trans hy.symm), sub_self, norm_zero]
      exact hε
    · -- the reflection in a hyperplane
      obtain ⟨v, hv⟩ := exists_ne (0 : X)
      let K := Submodule.span ℝ {v}
      refine ⟨Kᗮ.reflection, fun h1 => hv ?_, ?_⟩
      · have h2 : -v = v := by
          rw [← Submodule.reflection_orthogonalComplement_singleton_eq_neg (𝕜 := ℝ) v]
          exact congrArg (fun S : X ≃ₗᵢ[ℝ] X => S v) h1
        have h3 : (2 : ℝ) • v = 0 := by
          rw [two_smul]
          nth_rewrite 1 [← h2]
          exact neg_add_cancel v
        exact (smul_eq_zero.mp h3).resolve_left two_ne_zero
      · refine Submodule.finiteDimensional_of_le (S₂ := K) ?_
        rintro _ ⟨x, rfl⟩
        have h2 : Kᗮ.reflection x - x = -(2 • K.starProjection x) := by
          rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_apply]
          abel
        change Kᗮ.reflection x - x ∈ K
        rw [h2]
        exact K.neg_mem (nsmul_mem (K.starProjection_apply_mem x) 2)
  · rintro ⟨h, T, hT, hfin⟩
    exact innerProductSpaceable_of_convexTransitive_of_finiteRank_isometry_proof ℝ h T hT hfin

end TruthMines.Results.MazurRotationFiniteRankIsometry
