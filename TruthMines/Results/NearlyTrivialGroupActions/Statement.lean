module

public import TruthMines.Results.DiscreteGroupsOfFiniteRankPerturbations.Statement
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Data.List.TFAE

/-!
# Statement for Bounded Groups Acting Nearly Trivially

States the bounded-rank splitting theorem (`Claim.exists_isCompl_of_finrank_range_le`),
the `c₀`-free equivalence for SOT-closed bounded groups (`Claim.tfae_not_containsC0`),
the reflexive corollary (`Claim.actsNearlyTrivially_of_reflexive`), and the isometry
group corollary (`Claim.isometryGroup_actsNearlyTrivially`).
-/

@[expose] public section

open Module
open TruthMines.Results.DiscreteGroupsOfFiniteRankPerturbations

namespace TruthMines.Results.NearlyTrivialGroupActions

/-- The group `G` acts nearly trivially on `X`: there is a decomposition `X = F ⊕ H` into invariant
subspaces, with `F` finite-dimensional and `H` closed, such that every element of `G` acts on `H` as
a scalar multiple of the identity. -/
def ActsNearlyTrivially {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (G : Subgroup (X ≃L[𝕜] X)) : Prop :=
  ∃ F H : Submodule 𝕜 X, FiniteDimensional 𝕜 F ∧ IsClosed (H : Set X) ∧ IsCompl F H ∧
    ∀ g ∈ G, (∀ x ∈ F, g x ∈ F) ∧ ∃ c : 𝕜, ∀ x ∈ H, g x = c • x

/-- The automorphism `g` is the sum of a scalar multiple of the identity and a finite-rank
operator. -/
def IsScalarPlusFiniteRank {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (g : X ≃L[𝕜] X) : Prop :=
  ∃ c : 𝕜, FiniteDimensional 𝕜 ((g : X →ₗ[𝕜] X) - c • LinearMap.id).range

/-- The group `G` is closed in the group of all automorphisms of `X` for the strong operator
topology, that is, for the topology of pointwise convergence on `X`. -/
def IsSOTClosed {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (G : Subgroup (X ≃L[𝕜] X)) : Prop :=
  ∀ T : X ≃L[𝕜] X, (T : X → X) ∈ closure ((fun g : X ≃L[𝕜] X => (g : X → X)) '' G) → T ∈ G

/-- The group of all surjective linear isometries of `X`, as a group of automorphisms. -/
def isometryGroup (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    Subgroup (X ≃L[𝕜] X) where
  carrier := {T | ∀ x, ‖T x‖ = ‖x‖}
  one_mem' := fun _ => rfl
  mul_mem' := fun hS hT x => (hS _).trans (hT x)
  inv_mem' := fun {T} hT x => by
    have h := hT (T.symm x)
    rw [T.apply_symm_apply] at h
    exact h.symm

/-! ## Claims -/

/-- **Bounded rank.** Let `G` be a bounded group of automorphisms of a normed space `X` such that
`g - 1` has rank at most `R` for every `g ∈ G`. Then there is a decomposition `X = F ⊕ H` with `F`
invariant and of dimension at most `2 * R`, and with `H` closed, such that every element of `G` is
the identity on `H`. -/
def Claim.exists_isCompl_of_finrank_range_le.{u_1, u_2} : Prop :=
  ∀ {𝕜 : Type u_1} {X : Type u_2} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {G : Subgroup (X ≃L[𝕜] X)}, IsBoundedGroup G →
    (∀ g ∈ G, IsFiniteRankPerturbation g) → ∀ {R : ℕ},
    (∀ g ∈ G, finrank 𝕜 ((g : X →ₗ[𝕜] X) - LinearMap.id).range ≤ R) →
    ∃ F H : Submodule 𝕜 X, FiniteDimensional 𝕜 F ∧ finrank 𝕜 F ≤ 2 * R ∧ IsClosed (H : Set X) ∧
      IsCompl F H ∧ ∀ g ∈ G, (∀ x ∈ F, g x ∈ F) ∧ ∀ x ∈ H, g x = x

/-- **Closed groups.** For a Banach space `X` the following are equivalent:
1. `X` contains no subspace isomorphic to `c₀`;
2. a bounded group of automorphisms of `X` that is closed in the strong operator topology acts
   nearly trivially if each of its elements is the sum of a scalar and a finite-rank operator;
3. a bounded group of automorphisms of `X` that is closed in the strong operator topology acts
   nearly trivially if each of its elements is a finite-rank perturbation of the identity. -/
def Claim.tfae_not_containsC0.{u_1, u_2} : Prop :=
  ∀ {𝕜 : Type u_1} {X : Type u_2} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X],
    List.TFAE [
      ¬ ContainsC0 𝕜 X,
      ∀ G : Subgroup (X ≃L[𝕜] X), IsBoundedGroup G → IsSOTClosed G →
        (∀ g ∈ G, IsScalarPlusFiniteRank g) → ActsNearlyTrivially G,
      ∀ G : Subgroup (X ≃L[𝕜] X), IsBoundedGroup G → IsSOTClosed G →
        (∀ g ∈ G, IsFiniteRankPerturbation g) → ActsNearlyTrivially G]

/-- **Reflexive spaces.** In a reflexive Banach space, every bounded group of finite-rank
perturbations of the identity that is closed in the strong operator topology acts nearly
trivially. -/
def Claim.actsNearlyTrivially_of_reflexive.{u_1, u_2} : Prop :=
  ∀ {𝕜 : Type u_1} {X : Type u_2} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X],
    Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X) →
    ∀ {G : Subgroup (X ≃L[𝕜] X)}, IsBoundedGroup G → IsSOTClosed G →
      (∀ g ∈ G, IsFiniteRankPerturbation g) → ActsNearlyTrivially G

/-- **Isometry groups.** Let `X` be a Banach space that contains no subspace isomorphic to `c₀`. If
every surjective linear isometry of `X` is the sum of a scalar and a finite-rank operator, then the
group of all surjective linear isometries acts nearly trivially on `X`. -/
def Claim.isometryGroup_actsNearlyTrivially.{u_1, u_2} : Prop :=
  ∀ {𝕜 : Type u_1} {X : Type u_2} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X],
    ¬ ContainsC0 𝕜 X →
    (∀ T ∈ isometryGroup 𝕜 X, IsScalarPlusFiniteRank T) →
    ActsNearlyTrivially (isometryGroup 𝕜 X)

end TruthMines.Results.NearlyTrivialGroupActions
