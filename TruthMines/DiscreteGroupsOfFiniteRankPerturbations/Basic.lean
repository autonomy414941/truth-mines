module

public import Mathlib.Topology.DiscreteSubset
public import TruthMines.HereditarilyIndecomposableIsometries.RankBound

/-!
# Bounded groups that are discrete in the strong operator topology

Basic definitions for groups of automorphisms of a normed space: bounded groups, finite-rank
perturbations of the identity, and discreteness in the strong operator topology. A bounded group is
discrete if and only if finitely many vectors distinguish all its elements from the identity.
-/

@[expose] public section

open Set
open scoped Topology
open TruthMines.HereditarilyIndecomposableIsometries

namespace TruthMines.DiscreteGroupsOfFiniteRankPerturbations

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The automorphism `g` is a finite-rank perturbation of the identity: `g - 1` has finite rank. -/
def IsFiniteRankPerturbation (g : X ≃L[𝕜] X) : Prop :=
  FiniteDimensional 𝕜 ((g : X →ₗ[𝕜] X) - LinearMap.id).range

/-- The group `G` is bounded in the operator norm. -/
def IsBoundedGroup (G : Subgroup (X ≃L[𝕜] X)) : Prop :=
  ∃ C : ℝ, ∀ g ∈ G, ‖(g : X →L[𝕜] X)‖ ≤ C

/-- The group `G` is discrete in the strong operator topology, that is, in the topology of pointwise
convergence on `X`. -/
def IsSOTDiscrete (G : Subgroup (X ≃L[𝕜] X)) : Prop :=
  IsDiscrete ((fun g : X ≃L[𝕜] X => (g : X → X)) '' G)

/-- In a discrete group finitely many vectors distinguish the elements from the identity. -/
theorem IsSOTDiscrete.exists_finset {G : Subgroup (X ≃L[𝕜] X)} (hG : IsSOTDiscrete G) :
    ∃ (I : Finset X) (ε : ℝ), 0 < ε ∧ ∀ g ∈ G, (∀ x ∈ I, ‖g x - x‖ < ε) → g = 1 := by
  have h1 := isDiscrete_iff_nhdsWithin.mp hG _ ⟨1, G.one_mem, rfl⟩
  have h2 : ({((1 : X ≃L[𝕜] X) : X → X)} : Set (X → X)) ∈
      𝓝[(fun g : X ≃L[𝕜] X => (g : X → X)) '' G] ((1 : X ≃L[𝕜] X) : X → X) := by
    rw [h1]
    exact mem_singleton _
  obtain ⟨V, hV, h1V, hVG⟩ := mem_nhdsWithin.mp h2
  obtain ⟨I, ε, hε, hI⟩ := exists_finset_dist_lt hV h1V
  refine ⟨I, ε, hε, fun g hg h => ?_⟩
  have h3 : (g : X → X) ∈ V := hI g fun x hx => by
    rw [dist_eq_norm]
    exact h x hx
  exact DFunLike.coe_injective (hVG ⟨h3, g, hg, rfl⟩)

/-- A bounded group is discrete if finitely many vectors distinguish the elements from the
identity. -/
theorem IsBoundedGroup.isSOTDiscrete {G : Subgroup (X ≃L[𝕜] X)} (hG : IsBoundedGroup G)
    {I : Finset X} {ε : ℝ} (hε : 0 < ε)
    (hI : ∀ g ∈ G, (∀ x ∈ I, ‖g x - x‖ < ε) → g = 1) : IsSOTDiscrete G := by
  obtain ⟨C, hC⟩ := hG
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 1 G.one_mem)
  refine isDiscrete_iff_nhdsWithin.mpr ?_
  rintro _ ⟨g₀, hg₀, rfl⟩
  refine le_antisymm (Filter.le_pure_iff.mpr ?_) (pure_le_nhdsWithin ⟨g₀, hg₀, rfl⟩)
  let V : Set (X → X) := ⋂ x ∈ I, {f | dist (f x) (g₀ x) < ε / (C + 1)}
  have hV : IsOpen V := isOpen_biInter_finset fun x _ =>
    isOpen_lt ((continuous_apply x).dist continuous_const) continuous_const
  refine mem_nhdsWithin.mpr ⟨V, hV, ?_, ?_⟩
  · refine mem_iInter₂.mpr fun x _ => ?_
    change dist (g₀ x) (g₀ x) < ε / (C + 1)
    rw [dist_self]
    positivity
  · rintro _ ⟨hgV, g, hg, rfl⟩
    have h1 : g₀⁻¹ * g = 1 := by
      refine hI _ (G.mul_mem (G.inv_mem hg₀) hg) fun x hx => ?_
      have h2 : dist (g x) (g₀ x) < ε / (C + 1) := mem_iInter₂.mp hgV x hx
      have h3 : (g₀⁻¹ * g) x - x = g₀⁻¹ (g x - g₀ x) := by
        rw [map_sub]
        congr 1
        exact (g₀.symm_apply_apply x).symm
      rw [h3]
      rw [dist_eq_norm, lt_div_iff₀ (by positivity)] at h2
      have h4 := ContinuousLinearMap.le_of_opNorm_le _ (hC _ (G.inv_mem hg₀)) (g x - g₀ x)
      have h5 : ‖g₀⁻¹ (g x - g₀ x)‖ ≤ C * ‖g x - g₀ x‖ := h4
      nlinarith [norm_nonneg (g x - g₀ x)]
    rw [inv_mul_eq_one.mp h1]
    exact mem_singleton _

end TruthMines.DiscreteGroupsOfFiniteRankPerturbations
