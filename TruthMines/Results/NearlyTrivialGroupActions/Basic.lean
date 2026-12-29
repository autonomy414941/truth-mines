module

public import TruthMines.Results.NearlyTrivialGroupActions.Statement
public import TruthMines.Results.DiscreteGroupsOfFiniteRankPerturbations.Renorming
public import TruthMines.Core.Analysis.FiniteDimensionalIsometry.MovedSpace

/-!
# Groups that act nearly trivially

A group `G` of automorphisms of a normed space `X` acts nearly trivially if `X` is the direct sum of
a finite-dimensional invariant subspace and a closed subspace on which every element of `G` is a
scalar. For a bounded group of finite-rank perturbations of the identity it is enough that the
vectors `g x - x` with `g ∈ G` span a finite-dimensional space.
-/

@[expose] public section

open Module Set
open TruthMines.Results.DiscreteGroupsOfFiniteRankPerturbations
open TruthMines.Core.Analysis.FiniteDimensionalIsometry

namespace TruthMines.Results.NearlyTrivialGroupActions

variable {𝕜 X E : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

theorem isScalarPlusFiniteRank_of_isFiniteRankPerturbation {g : X ≃L[𝕜] X}
    (hg : IsFiniteRankPerturbation g) : IsScalarPlusFiniteRank g :=
  ⟨1, by rw [one_smul]; exact hg⟩

/-- The isometries induced by finite-rank perturbations of the identity have finite rank. -/
theorem exists_finiteDimensional_of_mem_inducedGroup {φ : X ≃L[𝕜] E} {G : Subgroup (X ≃L[𝕜] X)}
    (hf : ∀ g ∈ G, IsFiniteRankPerturbation g) {h : E ≃ₗᵢ[𝕜] E} (hh : h ∈ inducedGroup φ G) :
    ∃ M : Submodule 𝕜 E, FiniteDimensional 𝕜 M ∧ ∀ y, h y - y ∈ M := by
  obtain ⟨g, hg, hh⟩ := hh
  have : FiniteDimensional 𝕜 ((g : X →ₗ[𝕜] X) - LinearMap.id).range := hf g hg
  exact ⟨_, inferInstance, fun y => (range_sub_one_eq_map hh).le ⟨y, rfl⟩⟩

/-- Let `G` act by isometries on `E` through the isomorphism `φ` of `X` with `E`. If the moved space
of the group of these isometries is finite-dimensional, then `X` is the direct sum of an invariant
subspace of the same dimension and the space of the vectors fixed by `G`. -/
theorem exists_isCompl_of_finiteDimensional_movedSpace {φ : X ≃L[𝕜] E} {G : Subgroup (X ≃L[𝕜] X)}
    (hf : ∀ g ∈ G, IsFiniteRankPerturbation g) (hφ : ∀ g ∈ G, ∀ x, ‖φ (g x)‖ = ‖φ x‖)
    [FiniteDimensional 𝕜 (movedSpace (inducedGroup φ G))] :
    ∃ F H : Submodule 𝕜 X, FiniteDimensional 𝕜 F ∧
      finrank 𝕜 F = finrank 𝕜 (movedSpace (inducedGroup φ G)) ∧ IsClosed (H : Set X) ∧
      IsCompl F H ∧ ∀ g ∈ G, (∀ x ∈ F, g x ∈ F) ∧ ∀ x ∈ H, g x = x := by
  let 𝒢 := inducedGroup φ G
  let e : E ≃ₗ[𝕜] X := φ.symm.toLinearEquiv
  have h1 : IsCompl (movedSpace 𝒢) (fixedSpace 𝒢) :=
    ⟨Submodule.disjoint_def.mpr fun x hx hx' => eq_zero_of_mem_movedSpace_of_fixed
      (fun h hh => exists_finiteDimensional_of_mem_inducedGroup hf hh) hx (mem_fixedSpace_iff.mp hx'),
      codisjoint_movedSpace_fixedSpace 𝒢⟩
  refine ⟨(movedSpace 𝒢).map (e : E →ₗ[𝕜] X), (fixedSpace 𝒢).map (e : E →ₗ[𝕜] X), inferInstance,
    LinearEquiv.finrank_map_eq e _, φ.symm.isClosed_image.mpr (isClosed_fixedSpace 𝒢),
    (Submodule.orderIsoMapComap e).isCompl h1, fun g hg => ?_⟩
  obtain ⟨h, hh, hhg⟩ := exists_mem_inducedGroup hφ hg
  have h2 : ∀ y, g (φ.symm y) = φ.symm (h y) := fun y => by
    rw [← φ.apply_symm_apply y, hhg, φ.symm_apply_apply, φ.symm_apply_apply]
  constructor
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨h y, apply_mem_movedSpace hh hy, (h2 y).symm⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact (h2 y).trans (congrArg φ.symm (mem_fixedSpace_iff.mp hy h hh))

end TruthMines.Results.NearlyTrivialGroupActions
