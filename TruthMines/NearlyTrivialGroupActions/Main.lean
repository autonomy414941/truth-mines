module

public import TruthMines.DiscreteGroupsOfFiniteRankPerturbations.Reflexive
public import TruthMines.NearlyTrivialGroupActions.ClosedGroups
public import TruthMines.NearlyTrivialGroupActions.DiscreteGroups

/-!
# Bounded groups of finite-rank perturbations of the identity

Let `X` be a real or complex Banach space, and let `G` be a bounded group of automorphisms of `X`.

* If `g - 1` has rank at most `R` for every `g ∈ G`, then `G` acts nearly trivially, and the
  finite-dimensional summand has dimension at most `2 * R`. This answers Problem 8.10 of V. Ferenczi
  and C. Rosendal, *On isometry groups and maximal symmetry*, Duke Math. J. 162 (2013), 1771–1831.
* The space `X` contains no copy of `c₀` if and only if each such group `G` acts nearly trivially
  provided that it is closed in the strong operator topology and that all its elements are
  finite-rank perturbations of the identity. For separable reflexive spaces, Theorem 5.8 of the same
  paper left a second case open.
* If `X` contains no copy of `c₀` and every isometry of `X` is the sum of a scalar and a finite-rank
  operator, then the isometry group acts nearly trivially.
-/

@[expose] public section

open Module
open TruthMines.DiscreteGroupsOfFiniteRankPerturbations
open TruthMines.HereditarilyIndecomposableIsometries

namespace TruthMines.NearlyTrivialGroupActions

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- **Bounded rank.** Let `G` be a bounded group of automorphisms of a normed space `X` such that
`g - 1` has rank at most `R` for every `g ∈ G`. Then there is a decomposition `X = F ⊕ H` with `F`
invariant and of dimension at most `2 * R`, and with `H` closed, such that every element of `G` is
the identity on `H`. -/
theorem exists_isCompl_of_finrank_range_le {G : Subgroup (X ≃L[𝕜] X)} (hb : IsBoundedGroup G)
    (hf : ∀ g ∈ G, IsFiniteRankPerturbation g) {R : ℕ}
    (hR : ∀ g ∈ G, finrank 𝕜 ((g : X →ₗ[𝕜] X) - LinearMap.id).range ≤ R) :
    ∃ F H : Submodule 𝕜 X, FiniteDimensional 𝕜 F ∧ finrank 𝕜 F ≤ 2 * R ∧ IsClosed (H : Set X) ∧
      IsCompl F H ∧ ∀ g ∈ G, (∀ x ∈ F, g x ∈ F) ∧ ∀ x ∈ H, g x = x := by
  obtain ⟨E, _, _, φ, hφ⟩ := hb.exists_isometric_model
  have h1 : Module.rank 𝕜 (movedSpace (inducedGroup φ G)) < (2 * R + 1 : ℕ) := by
    by_contra! hcon
    obtain ⟨h, ⟨g, hg, hh⟩, h2⟩ := exists_le_two_mul_finrank_range (inducedGroup φ G)
      (fun h hh => exists_finiteDimensional_of_mem_inducedGroup hf hh) hcon
    have h3 := hR g hg
    have h4 := LinearEquiv.finrank_map_eq φ.toLinearEquiv ((g : X →ₗ[𝕜] X) - LinearMap.id).range
    rw [range_sub_one_eq_map hh] at h2
    change finrank 𝕜 (Submodule.map (φ : X →ₗ[𝕜] E) _) = _ at h4
    omega
  have h2 : FiniteDimensional 𝕜 (movedSpace (inducedGroup φ G)) :=
    Module.rank_lt_aleph0_iff.mp (h1.trans Cardinal.natCast_lt_aleph0)
  obtain ⟨F, H, hF, hFH, hH, hG⟩ := exists_isCompl_of_finiteDimensional_movedSpace hf hφ
  refine ⟨F, H, hF, ?_, hH, hG⟩
  rw [← finrank_eq_rank, Nat.cast_lt] at h1
  omega

/-- **Closed groups.** For a Banach space `X` the following are equivalent:

1. `X` contains no subspace isomorphic to `c₀`;
2. a bounded group of automorphisms of `X` that is closed in the strong operator topology acts
   nearly trivially if each of its elements is the sum of a scalar and a finite-rank operator;
3. a bounded group of automorphisms of `X` that is closed in the strong operator topology acts
   nearly trivially if each of its elements is a finite-rank perturbation of the identity. -/
theorem tfae_not_containsC0 [CompleteSpace X] : List.TFAE [
    ¬ ContainsC0 𝕜 X,
    ∀ G : Subgroup (X ≃L[𝕜] X), IsBoundedGroup G → IsSOTClosed G →
      (∀ g ∈ G, IsScalarPlusFiniteRank g) → ActsNearlyTrivially G,
    ∀ G : Subgroup (X ≃L[𝕜] X), IsBoundedGroup G → IsSOTClosed G →
      (∀ g ∈ G, IsFiniteRankPerturbation g) → ActsNearlyTrivially G] := by
  tfae_have 1 → 2 := fun hX G => actsNearlyTrivially_of_not_containsC0 hX
  tfae_have 2 → 3 := fun h G hb hcl hf => h G hb hcl fun g hg =>
    isScalarPlusFiniteRank_of_isFiniteRankPerturbation (hf g hg)
  tfae_have 3 → 1 := fun h hX => by
    obtain ⟨G, hb, hf, hcl, hG⟩ := exists_not_actsNearlyTrivially hX
    exact hG (h G hb hcl hf)
  tfae_finish

/-- **Reflexive spaces.** In a reflexive Banach space, every bounded group of finite-rank
perturbations of the identity that is closed in the strong operator topology acts nearly
trivially. -/
theorem actsNearlyTrivially_of_reflexive [CompleteSpace X]
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X))
    {G : Subgroup (X ≃L[𝕜] X)} (hb : IsBoundedGroup G) (hcl : IsSOTClosed G)
    (hf : ∀ g ∈ G, IsFiniteRankPerturbation g) : ActsNearlyTrivially G :=
  actsNearlyTrivially_of_not_containsC0 (not_containsC0_of_reflexive hX) hb hcl fun g hg =>
    isScalarPlusFiniteRank_of_isFiniteRankPerturbation (hf g hg)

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

/-- **Isometry groups.** Let `X` be a Banach space that contains no subspace isomorphic to `c₀`. If
every surjective linear isometry of `X` is the sum of a scalar and a finite-rank operator, then the
group of all surjective linear isometries acts nearly trivially on `X`. -/
theorem isometryGroup_actsNearlyTrivially [CompleteSpace X] (hX : ¬ ContainsC0 𝕜 X)
    (h : ∀ T ∈ isometryGroup 𝕜 X, IsScalarPlusFiniteRank T) :
    ActsNearlyTrivially (isometryGroup 𝕜 X) := by
  refine actsNearlyTrivially_of_not_containsC0 hX ⟨1, fun T hT => ?_⟩ (fun T hT => ?_) h
  · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      rw [one_mul]
      exact (hT x).le
  · have hcl : IsClosed {f : X → X | ∀ x, ‖f x‖ = ‖x‖} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun x => isClosed_eq (continuous_apply x).norm continuous_const
    exact closure_minimal (by rintro _ ⟨g, hg, rfl⟩; exact hg) hcl hT

end TruthMines.NearlyTrivialGroupActions
