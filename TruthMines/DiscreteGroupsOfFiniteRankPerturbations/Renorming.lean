module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.RCLike.Basic

/-!
# Renorming for a bounded group

Every bounded group of automorphisms of a normed space acts by isometries for the equivalent norm
`x ↦ sup_{g ∈ G} ‖g x‖`. We realize the renormed space as a subspace of `ℓ^∞(G, X)`.
-/

@[expose] public section

open Set
open scoped ENNReal

namespace TruthMines.DiscreteGroupsOfFiniteRankPerturbations

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X]
  [IsScalarTower ℝ 𝕜 X]

/-- A bounded group acts by isometries for an equivalent norm. -/
theorem exists_isometric_model (G : Subgroup (X ≃L[𝕜] X)) {C : ℝ}
    (hC : ∀ g ∈ G, ‖(g : X →L[𝕜] X)‖ ≤ C) :
    ∃ (E : Submodule ℝ (lp (fun _ : G => X) ∞)) (φ : X ≃ₗ[ℝ] E), (∀ x, ‖x‖ ≤ ‖φ x‖) ∧
      (∀ x, ‖φ x‖ ≤ C * ‖x‖) ∧ ∀ g ∈ G, ∀ x, ‖φ (g x)‖ = ‖φ x‖ := by
  have hC' : ∀ (g : G) x, ‖(g : X ≃L[𝕜] X) x‖ ≤ C * ‖x‖ := fun g x =>
    ContinuousLinearMap.le_of_opNorm_le _ (hC g g.2) x
  let ψ : X →ₗ[ℝ] lp (fun _ : G => X) ∞ :=
    { toFun := fun x => ⟨fun g => (g : X ≃L[𝕜] X) x, memℓp_infty ⟨C * ‖x‖, by
        rintro _ ⟨g, rfl⟩
        exact hC' g x⟩⟩
      map_add' := fun x y => by
        ext g
        exact map_add (g : X ≃L[𝕜] X) x y
      map_smul' := fun r x => by
        ext g
        exact (g : X ≃L[𝕜] X).toLinearEquiv.toLinearMap.map_smul_of_tower r x }
  have hψ : ∀ x (g : G), ψ x g = (g : X ≃L[𝕜] X) x := fun x g => rfl
  have h1 : ∀ x, ‖x‖ ≤ ‖ψ x‖ := fun x => lp.norm_apply_le_norm ENNReal.top_ne_zero (ψ x) 1
  have h2 : ∀ x, ‖ψ x‖ ≤ C * ‖x‖ := fun x => lp.norm_le_of_forall_le' _ fun g => hC' g x
  have h3 : ∀ g ∈ G, ∀ x, ‖ψ (g x)‖ ≤ ‖ψ x‖ := fun g hg x =>
    lp.norm_le_of_forall_le (norm_nonneg _) fun h =>
      lp.norm_apply_le_norm ENNReal.top_ne_zero (ψ x) (h * (⟨g, hg⟩ : G))
  have hinj : Function.Injective ψ := by
    refine (injective_iff_map_eq_zero ψ).mpr fun x hx => ?_
    have h4 := h1 x
    rw [hx, norm_zero] at h4
    exact norm_le_zero_iff.mp h4
  refine ⟨ψ.range, LinearEquiv.ofInjective ψ hinj, h1, h2, fun g hg x =>
    le_antisymm (h3 g hg x) ?_⟩
  have h4 := h3 g⁻¹ (G.inv_mem hg) (g x)
  have h5 : g⁻¹ (g x) = x := g.symm_apply_apply x
  rwa [h5] at h4

end TruthMines.DiscreteGroupsOfFiniteRankPerturbations
