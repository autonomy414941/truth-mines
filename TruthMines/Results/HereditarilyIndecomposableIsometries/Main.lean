module

public import TruthMines.Results.HereditarilyIndecomposableIsometries.FiniteMovedSpace

/-!
# Isometry groups of hereditarily indecomposable spaces

The isometry group of a hereditarily indecomposable complex Banach space acts nearly trivially: the
space is the direct sum of a finite-dimensional subspace `F` and a closed subspace `H`, both
invariant under all surjective linear isometries, and every such isometry is a unimodular scalar on
`H`. This is Conjecture 8.1 of V. Ferenczi and C. Rosendal, *On isometry groups and maximal
symmetry*, Duke Math. J. 162 (2013), 1771–1831.

Let `𝒢` be the group of isometries that are finite-rank perturbations of the identity. The space `F`
is the span of the vectors `g y - y` with `g ∈ 𝒢`, and `H` is the space of vectors fixed by `𝒢`.
Every isometry is a unimodular scalar multiple of an element of `𝒢`.
-/

@[expose] public section

open TruthMines.Core.Analysis.FiniteDimensionalIsometry

open Module Set

namespace TruthMines.Results.HereditarilyIndecomposableIsometries

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The group of surjective linear isometries that are finite-rank perturbations of the identity. -/
def finitaryGroup (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] :
    Subgroup (X ≃ₗᵢ[ℂ] X) where
  carrier := {g | IsFiniteRankIsometry g}
  one_mem' := ⟨⊥, inferInstance, fun x => by simp⟩
  mul_mem' := by
    rintro g h ⟨M, hMfin, hM⟩ ⟨N, hNfin, hN⟩
    refine ⟨M ⊔ N, inferInstance, ?_⟩
    exact (movingSubgroup (M ⊔ N)).mul_mem (fun x => Submodule.mem_sup_left (hM x))
      fun x => Submodule.mem_sup_right (hN x)
  inv_mem' := by
    rintro g ⟨M, hMfin, hM⟩
    exact ⟨M, hMfin, (movingSubgroup M).inv_mem hM⟩

/-- **Main theorem** (the conjecture of Ferenczi and Rosendal). The isometry group of a hereditarily
indecomposable complex Banach space `X` acts nearly trivially on `X`: there is a decomposition
`X = F ⊕ H`, invariant under all surjective linear isometries, with `F` finite-dimensional and `H`
closed, such that every surjective linear isometry of `X` acts on `H` as a unimodular scalar. -/
theorem IsHereditarilyIndecomposable.isometryGroup_acts_nearly_trivially [CompleteSpace X]
    (hX : IsHereditarilyIndecomposable X) :
    ∃ F H : Submodule ℂ X, FiniteDimensional ℂ F ∧ IsClosed (H : Set X) ∧ IsCompl F H ∧
      ∀ T : X ≃ₗᵢ[ℂ] X, (∀ x ∈ F, T x ∈ F) ∧ ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x ∈ H, T x = c • x := by
  let 𝒢 := finitaryGroup X
  have hfin : ∀ g ∈ 𝒢, IsFiniteRankIsometry g := fun g hg => hg
  have hF : FiniteDimensional ℂ (movedSpace 𝒢) := hX.finiteDimensional_movedSpace 𝒢 hfin
  refine ⟨movedSpace 𝒢, fixedSpace 𝒢, hF, isClosed_fixedSpace 𝒢,
    ⟨Submodule.disjoint_def.mpr fun x hx hx' => eq_zero_of_mem_movedSpace_of_fixed hfin hx (mem_fixedSpace_iff.mp hx'),
      codisjoint_movedSpace_fixedSpace 𝒢⟩, fun T => ?_⟩
  obtain ⟨c, hc, M, hMfin, hM⟩ := hX.exists_scalar_add_finiteRank T
  have hc0 : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; exact one_ne_zero)
  let S : X ≃ₗᵢ[ℂ] X := scaleIsometry T c⁻¹ (by rw [norm_inv, hc, inv_one])
  have hTS : ∀ x, T x = c • S x := fun x => by
    rw [scaleIsometry_apply, smul_smul, mul_inv_cancel₀ hc0, one_smul]
  have hS : S ∈ 𝒢 := by
    refine ⟨M, hMfin, fun x => ?_⟩
    have h1 : S x - x = c⁻¹ • (T x - c • x) := by
      rw [scaleIsometry_apply, smul_sub, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    rw [h1]
    exact M.smul_mem _ (hM x)
  refine ⟨fun x hx => ?_, c, hc, fun x hx => ?_⟩
  · rw [hTS]
    exact Submodule.smul_mem _ c (apply_mem_movedSpace hS hx)
  · rw [hTS, mem_fixedSpace_iff.mp hx S hS]

end TruthMines.Results.HereditarilyIndecomposableIsometries
