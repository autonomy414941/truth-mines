module

public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Mathlib.Topology.DiscreteSubset

/-!
# Statement for Discrete Bounded Groups of Finite-Rank Perturbations

States that a Banach space contains a subspace isomorphic to `c₀` if and only if
it admits an infinite bounded SOT-discrete group of finite-rank perturbations of
the identity (`Claim.containsC0_iff_exists_infinite_isSOTDiscrete`), and its
corollary for reflexive spaces (`Claim.finite_of_isSOTDiscrete_of_reflexive`).
-/

@[expose] public section

open scoped ZeroAtInfty

namespace TruthMines.Results.DiscreteGroupsOfFiniteRankPerturbations

/-- The normed space `X` contains a subspace isomorphic to `c₀`. -/
def ContainsC0 (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] : Prop :=
  ∃ Y : Submodule 𝕜 X, Nonempty (C₀(ℕ, 𝕜) ≃L[𝕜] Y)

/-- The automorphism `g` is a finite-rank perturbation of the identity: `g - 1` has finite rank. -/
def IsFiniteRankPerturbation {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (g : X ≃L[𝕜] X) : Prop :=
  FiniteDimensional 𝕜 ((g : X →ₗ[𝕜] X) - LinearMap.id).range

/-- The group `G` is bounded in the operator norm. -/
def IsBoundedGroup {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (G : Subgroup (X ≃L[𝕜] X)) : Prop :=
  ∃ C : ℝ, ∀ g ∈ G, ‖(g : X →L[𝕜] X)‖ ≤ C

/-- The group `G` is discrete in the strong operator topology, that is, in the topology of pointwise
convergence on `X`. -/
def IsSOTDiscrete {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (G : Subgroup (X ≃L[𝕜] X)) : Prop :=
  IsDiscrete ((fun g : X ≃L[𝕜] X => (g : X → X)) '' G)

/-! ## Claims -/

/-- **Main theorem.** A Banach space contains a subspace isomorphic to `c₀` if and only if it has an
infinite bounded group of finite-rank perturbations of the identity that is discrete in the strong
operator topology. -/
def Claim.containsC0_iff_exists_infinite_isSOTDiscrete.{u_1, u_2} : Prop :=
  ∀ {𝕜 : Type u_1} {X : Type u_2} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X],
    ContainsC0 𝕜 X ↔ ∃ G : Subgroup (X ≃L[𝕜] X), IsBoundedGroup G ∧
      (∀ g ∈ G, IsFiniteRankPerturbation g) ∧ IsSOTDiscrete G ∧
      (G : Set (X ≃L[𝕜] X)).Infinite

/-- **Reflexive spaces.** In a reflexive Banach space, every bounded group of finite-rank
perturbations of the identity that is discrete in the strong operator topology is finite. -/
def Claim.finite_of_isSOTDiscrete_of_reflexive.{u_1, u_2} : Prop :=
  ∀ {𝕜 : Type u_1} {X : Type u_2} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X],
    Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X) →
    ∀ {G : Subgroup (X ≃L[𝕜] X)}, IsBoundedGroup G →
      (∀ g ∈ G, IsFiniteRankPerturbation g) → IsSOTDiscrete G →
      (G : Set (X ≃L[𝕜] X)).Finite

end TruthMines.Results.DiscreteGroupsOfFiniteRankPerturbations
