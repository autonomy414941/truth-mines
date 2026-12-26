module

public import TruthMines.Results.DiscreteGroupsOfFiniteRankPerturbations.InfiniteDiscreteGroups
public import TruthMines.Results.DiscreteGroupsOfFiniteRankPerturbations.Reflexive
public import TruthMines.Results.DiscreteGroupsOfFiniteRankPerturbations.SignChanges

/-!
# Discrete bounded groups of finite-rank perturbations of the identity

A real or complex Banach space `X` contains a subspace isomorphic to `c₀` if and only if it has an
infinite bounded group of automorphisms of the form `1 + F`, with `F` of finite rank, that is
discrete in the strong operator topology. In particular no reflexive space has such a group. This
answers a question of Antunes, Ferenczi, Grivaux and Rosendal.
-/

@[expose] public section

namespace TruthMines.Results.DiscreteGroupsOfFiniteRankPerturbations

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]

/-- **Main theorem.** A Banach space contains a subspace isomorphic to `c₀` if and only if it has an
infinite bounded group of finite-rank perturbations of the identity that is discrete in the strong
operator topology. -/
theorem containsC0_iff_exists_infinite_isSOTDiscrete_proof :
    ContainsC0 𝕜 X ↔ ∃ G : Subgroup (X ≃L[𝕜] X), IsBoundedGroup G ∧
      (∀ g ∈ G, IsFiniteRankPerturbation g) ∧ IsSOTDiscrete G ∧
      (G : Set (X ≃L[𝕜] X)).Infinite :=
  ⟨fun h => h.exists_infinite_isSOTDiscrete, fun ⟨_, hb, hf, hd, hinf⟩ =>
    containsC0_of_isSOTDiscrete hb hf hd hinf⟩

/-- **Reflexive spaces.** In a reflexive Banach space, every bounded group of finite-rank
perturbations of the identity that is discrete in the strong operator topology is finite. -/
theorem finite_of_isSOTDiscrete_of_reflexive_proof
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X))
    {G : Subgroup (X ≃L[𝕜] X)} (hb : IsBoundedGroup G)
    (hf : ∀ g ∈ G, IsFiniteRankPerturbation g) (hd : IsSOTDiscrete G) :
    (G : Set (X ≃L[𝕜] X)).Finite := by
  by_contra hinf
  exact not_containsC0_of_reflexive hX (containsC0_of_isSOTDiscrete hb hf hd hinf)

end TruthMines.Results.DiscreteGroupsOfFiniteRankPerturbations
