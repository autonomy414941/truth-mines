module

public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import TruthMines.MazurRotationFiniteRankIsometry.Ultrapower

/-!
# Almost transitive spaces with a finite-rank isometry are Hilbert spaces

A Banach space `X` over `𝕜 = ℝ` or `ℂ` whose norm is almost transitive and which has an isometry
`T ≠ 1` with `T - 1` of finite rank is a Hilbert space. This answers a problem of F. Cabello
Sánchez, recorded as Problem 8.9 in V. Ferenczi and C. Rosendal, *On isometry groups and maximal
symmetry*, Duke Math. J. 162 (2013), and again in the survey F. Cabello Sánchez, V. Ferenczi and
B. Randrianantoanina, *On Mazur rotations problem and its multidimensional versions*.

Previously known were the case of rank one (Cabello Sánchez), the case in which the finite-rank
isometries alone act transitively, and the case in which `X` is isomorphic to a Hilbert space
(Talponen).
-/

@[expose] public section

namespace TruthMines.MazurRotationFiniteRankIsometry

theorem innerProductSpaceable_of_almostTransitive_real {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (hE : IsAlmostTransitiveNorm E) {T : E ≃ₗᵢ[ℝ] E}
    (hT : T ≠ 1) (hfin : IsFiniteRankIsometry T) : InnerProductSpaceable E := by
  have h : InnerProductSpaceable (Ultrapower E) :=
    innerProductSpaceable_of_transitive hE.isTransitiveNorm_ultrapower
      (liftIsometry_const_ne_one hT) hfin.liftIsometry_const
  refine ⟨fun x y => ?_⟩
  have h1 := h.parallelogram_identity (constEmbedding E x) (constEmbedding E y)
  simpa only [← map_add, ← map_sub, LinearIsometry.norm_map] using h1

/-- **Main theorem.** Let `X` be a real or complex Banach space with an almost transitive norm: for
unit vectors `x`, `y` and `ε > 0` some surjective linear isometry `S` satisfies `‖S x - y‖ < ε`.
If `X` has a surjective linear isometry `T ≠ 1` such that `T - 1` has finite rank, then the norm of
`X` satisfies the parallelogram law, so `X` is a Hilbert space. -/
theorem innerProductSpaceable_of_almostTransitive_of_finiteRank_isometry
    (𝕜 : Type*) [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    (htrans : ∀ x y : X, ‖x‖ = 1 → ‖y‖ = 1 → ∀ ε : ℝ, 0 < ε → ∃ S : X ≃ₗᵢ[𝕜] X, ‖S x - y‖ < ε)
    (T : X ≃ₗᵢ[𝕜] X) (hT : T ≠ 1)
    (hfin : FiniteDimensional 𝕜
      (LinearMap.range ((T.toLinearEquiv : X →ₗ[𝕜] X) - LinearMap.id))) :
    InnerProductSpaceable X := by
  let _ : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  have _ : IsScalarTower ℝ 𝕜 X := RestrictScalars.isScalarTower ℝ 𝕜 X
  let toReal : (X ≃ₗᵢ[𝕜] X) → (X ≃ₗᵢ[ℝ] X) := fun S =>
    { S.toLinearEquiv.restrictScalars ℝ with norm_map' := S.norm_map }
  have happ : ∀ S x, toReal S x = S x := fun _ _ => rfl
  refine innerProductSpaceable_of_almostTransitive_real (T := toReal T) (fun x y hx hy ε hε => ?_)
    (fun h => hT ?_) ?_
  · obtain ⟨S, hS⟩ := htrans x y hx hy ε hε
    exact ⟨toReal S, hS⟩
  · ext x
    exact congrArg (fun S : X ≃ₗᵢ[ℝ] X => S x) h
  · let M := LinearMap.range ((T.toLinearEquiv : X →ₗ[𝕜] X) - LinearMap.id)
    exact ⟨M.restrictScalars ℝ, Module.Finite.trans (R := ℝ) 𝕜 M, fun x => ⟨x, rfl⟩⟩

/-- A nonzero real Banach space is a Hilbert space if and only if its norm is almost transitive and
it has a nontrivial isometry `T` with `T - 1` of finite rank. -/
theorem innerProductSpaceable_iff_almostTransitive_and_finiteRank_isometry
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [Nontrivial X] :
    InnerProductSpaceable X ↔
      (∀ x y : X, ‖x‖ = 1 → ‖y‖ = 1 → ∀ ε : ℝ, 0 < ε → ∃ S : X ≃ₗᵢ[ℝ] X, ‖S x - y‖ < ε) ∧
      ∃ T : X ≃ₗᵢ[ℝ] X, T ≠ 1 ∧ FiniteDimensional ℝ
        (LinearMap.range ((T.toLinearEquiv : X →ₗ[ℝ] X) - LinearMap.id)) := by
  constructor
  · intro h
    let _ : InnerProductSpace ℝ X := InnerProductSpace.ofNorm ℝ h.parallelogram_identity
    refine ⟨fun x y hx hy ε hε => ⟨(Submodule.span ℝ {x - y})ᗮ.reflection, ?_⟩, ?_⟩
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
    exact innerProductSpaceable_of_almostTransitive_of_finiteRank_isometry ℝ h T hT hfin

end TruthMines.MazurRotationFiniteRankIsometry
