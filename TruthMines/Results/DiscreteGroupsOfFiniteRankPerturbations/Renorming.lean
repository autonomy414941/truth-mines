module

public import TruthMines.Core.Analysis.FiniteDimensionalIsometry.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import TruthMines.Results.DiscreteGroupsOfFiniteRankPerturbations.Basic

/-!
# Renorming for a bounded group

Every bounded group `G` of automorphisms of a normed space `X` acts by isometries for the equivalent
norm `x ↦ sup_{g ∈ G} ‖g x‖`. We realize the renormed space `E` as a subspace of `ℓ^∞(G, X)`. The
elements of `G` then correspond to isometries of `E`.
-/

@[expose] public section

open Module Set
open TruthMines.Core.Analysis.FiniteDimensionalIsometry
open scoped ENNReal

universe u

namespace TruthMines.Results.DiscreteGroupsOfFiniteRankPerturbations

variable {𝕜 : Type*} {X : Type u} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- A bounded group acts by isometries for an equivalent norm. -/
theorem IsBoundedGroup.exists_isometric_model {G : Subgroup (X ≃L[𝕜] X)} (hG : IsBoundedGroup G) :
    ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : NormedSpace 𝕜 E) (φ : X ≃L[𝕜] E),
      ∀ g ∈ G, ∀ x, ‖φ (g x)‖ = ‖φ x‖ := by
  obtain ⟨C, hC⟩ := hG
  have hC' : ∀ (g : G) x, ‖(g : X ≃L[𝕜] X) x‖ ≤ C * ‖x‖ := fun g x =>
    ContinuousLinearMap.le_of_opNorm_le _ (hC g g.2) x
  let ψ : X →ₗ[𝕜] lp (fun _ : G => X) ∞ :=
    { toFun := fun x => ⟨fun g => (g : X ≃L[𝕜] X) x, memℓp_infty ⟨C * ‖x‖, by
        rintro _ ⟨g, rfl⟩
        exact hC' g x⟩⟩
      map_add' := fun x y => by
        ext g
        exact map_add (g : X ≃L[𝕜] X) x y
      map_smul' := fun c x => by
        ext g
        exact map_smul (g : X ≃L[𝕜] X) c x }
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
  let φ : X ≃ₗ[𝕜] ψ.range := LinearEquiv.ofInjective ψ hinj
  refine ⟨ψ.range, inferInstance, inferInstance, φ.toContinuousLinearEquivOfBounds C 1 h2
    fun y => ?_, fun g hg x => le_antisymm (h3 g hg x) ?_⟩
  · obtain ⟨x, rfl⟩ := φ.surjective y
    rw [φ.symm_apply_apply, one_mul]
    exact h1 x
  · have h4 := h3 g⁻¹ (G.inv_mem hg) (g x)
    have h5 : g⁻¹ (g x) = x := g.symm_apply_apply x
    rwa [h5] at h4

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The isometries of `E` that correspond to elements of `G` under the isomorphism `φ` of `X`
with `E`. -/
def inducedGroup (φ : X ≃L[𝕜] E) (G : Subgroup (X ≃L[𝕜] X)) : Subgroup (E ≃ₗᵢ[𝕜] E) where
  carrier := {h | ∃ g ∈ G, ∀ x, h (φ x) = φ (g x)}
  one_mem' := ⟨1, G.one_mem, fun x => rfl⟩
  mul_mem' := by
    rintro h h' ⟨g, hg, hh⟩ ⟨g', hg', hh'⟩
    refine ⟨g * g', G.mul_mem hg hg', fun x => ?_⟩
    change h (h' (φ x)) = φ (g (g' x))
    rw [hh', hh]
  inv_mem' := by
    rintro h ⟨g, hg, hh⟩
    refine ⟨g⁻¹, G.inv_mem hg, fun x => ?_⟩
    change h.symm (φ x) = φ (g.symm x)
    rw [LinearIsometryEquiv.symm_apply_eq, hh, g.apply_symm_apply]

theorem exists_mem_inducedGroup {φ : X ≃L[𝕜] E} {G : Subgroup (X ≃L[𝕜] X)}
    (hφ : ∀ g ∈ G, ∀ x, ‖φ (g x)‖ = ‖φ x‖) {g : X ≃L[𝕜] X} (hg : g ∈ G) :
    ∃ h ∈ inducedGroup φ G, ∀ x, h (φ x) = φ (g x) := by
  let e : E ≃ₗ[𝕜] E := (φ.symm.trans (g.trans φ)).toLinearEquiv
  have he : ∀ x, e (φ x) = φ (g x) := fun x => by
    change φ (g (φ.symm (φ x))) = φ (g x)
    rw [φ.symm_apply_apply]
  refine ⟨⟨e, fun y => ?_⟩, ⟨g, hg, he⟩, he⟩
  obtain ⟨x, rfl⟩ := φ.surjective y
  rw [he, hφ g hg]

/-- The range of `h - 1` is the image of the range of `g - 1` if `h` corresponds to `g`. -/
theorem range_sub_one_eq_map {φ : X ≃L[𝕜] E} {g : X ≃L[𝕜] X} {h : E ≃ₗᵢ[𝕜] E}
    (hh : ∀ x, h (φ x) = φ (g x)) :
    ((h.toLinearEquiv : E →ₗ[𝕜] E) - LinearMap.id).range =
      ((g : X →ₗ[𝕜] X) - LinearMap.id).range.map (φ : X →ₗ[𝕜] E) := by
  have h1 : ∀ x, h (φ x) - φ x = φ (g x - x) := fun x => by rw [hh, map_sub]
  ext y
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := φ.surjective y
    exact ⟨_, ⟨x, rfl⟩, (h1 x).symm⟩
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨φ x, h1 x⟩

/-- The isometries induced by finite-rank perturbations of the identity have finite rank. -/
theorem isFiniteRankIsometry_of_mem_inducedGroup {φ : X ≃L[𝕜] E} {G : Subgroup (X ≃L[𝕜] X)}
    (hf : ∀ g ∈ G, IsFiniteRankPerturbation g) {h : E ≃ₗᵢ[𝕜] E} (hh : h ∈ inducedGroup φ G) :
    IsFiniteRankIsometry h := by
  obtain ⟨g, hg, hh⟩ := hh
  have : FiniteDimensional 𝕜 ((g : X →ₗ[𝕜] X) - LinearMap.id).range := hf g hg
  exact ⟨_, inferInstance, fun y => (range_sub_one_eq_map hh).le ⟨y, rfl⟩⟩

end TruthMines.Results.DiscreteGroupsOfFiniteRankPerturbations
