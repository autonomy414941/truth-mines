module

public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Finite-rank displacements and restrictions of linear isometries -/

@[expose] public section

namespace TruthMines.Core.Analysis.FiniteDimensionalIsometry

open Module

/-- `g` is a finite-rank isometry: `g - 1` takes values in a finite-dimensional subspace. -/
def IsFiniteRankIsometry {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    (g : V ≃ₗᵢ[𝕜] V) : Prop :=
  ∃ M : Submodule 𝕜 V, FiniteDimensional 𝕜 M ∧ ∀ x, g x - x ∈ M

/-- An isometry restricts to a subspace stable under both it and its inverse. -/
def restrictInvariantIsometry {𝕜 V : Type*} [Ring 𝕜] [SeminormedAddCommGroup V] [Module 𝕜 V]
    (g : V ≃ₗᵢ[𝕜] V) (M : Submodule 𝕜 V) (h : ∀ x ∈ M, g x ∈ M)
    (h' : ∀ x ∈ M, g.symm x ∈ M) : M ≃ₗᵢ[𝕜] M :=
  (LinearIsometryEquiv.submoduleMap M g).trans (LinearIsometryEquiv.ofEq _ _ (by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact h x hx
    · intro x hx
      exact ⟨g.symm x, h' x hx, g.apply_symm_apply x⟩))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The isometry of `M` induced by an isometry `g` of `E` with `(g - 1) E ⊆ M`. -/
def restrictIsometry (M : Submodule ℝ E) (g : E ≃ₗᵢ[ℝ] E) (hg : ∀ x, g x - x ∈ M) :
    M ≃ₗᵢ[ℝ] M :=
  restrictInvariantIsometry g M (fun x hx => by simpa using M.add_mem (hg x) hx)
    (fun x hx => by simpa using M.sub_mem hx (hg (g.symm x)))

/-- The group of isometries `g` such that `g - 1` takes values in a given subspace. -/
def movingSubgroup {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (L : Submodule 𝕜 E) : Subgroup (E ≃ₗᵢ[𝕜] E) where
  carrier := {g | ∀ x, g x - x ∈ L}
  one_mem' x := by simp
  mul_mem' {g h} hg hh x := by
    have h1 : (g * h) x - x = (g (h x) - h x) + (h x - x) := by
      change g (h x) - x = _
      abel
    rw [h1]
    exact L.add_mem (hg _) (hh x)
  inv_mem' {g} hg x := by
    have h := L.neg_mem (hg (g⁻¹ x))
    have h1 : g (g⁻¹ x) = x := g.apply_symm_apply x
    rwa [h1, neg_sub] at h

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]

theorem IsFiniteRankIsometry.inv {g : V ≃ₗᵢ[𝕜] V} (hg : IsFiniteRankIsometry g) :
    IsFiniteRankIsometry g⁻¹ := by
  obtain ⟨M, hMfin, hM⟩ := hg
  exact ⟨M, hMfin, (movingSubgroup M).inv_mem hM⟩

theorem IsFiniteRankIsometry.mul {g h : V ≃ₗᵢ[𝕜] V} (hg : IsFiniteRankIsometry g)
    (hh : IsFiniteRankIsometry h) : IsFiniteRankIsometry (g * h) := by
  obtain ⟨M, hMfin, hM⟩ := hg
  obtain ⟨N, hNfin, hN⟩ := hh
  exact ⟨M ⊔ N, inferInstance, (movingSubgroup (M ⊔ N)).mul_mem
    (fun x => Submodule.mem_sup_left (hM x)) fun x => Submodule.mem_sup_right (hN x)⟩

end TruthMines.Core.Analysis.FiniteDimensionalIsometry
