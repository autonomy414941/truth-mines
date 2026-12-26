module

public import TruthMines.Results.LefschetzPrimitiveLifting.Slots
public import TruthMines.Results.LefschetzPrimitiveLifting.TraceRank

/-!
# The rational Frobenius norm of a combination of permutations

An unsigned place permutation has transpose its inverse. We transport
the sum of squares of matrix entries to the coefficient field.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.LefschetzPrimitiveLifting
noncomputable section

open LinearMap Module Equiv
open scoped Matrix

variable (K : Type*) [Field K] [CharZero K] {J ι : Type*} [DecidableEq J] [Fintype J]
  {m : ℕ}

/-- The ordinary rational matrix in the word basis, acting after
extension of scalars. -/
def rationalMatrix (M : Matrix J J ℚ) : End K (J → K) :=
  (M.map (Rat.castHom K)).toLin'

theorem rationalMatrix_zero : rationalMatrix K (0 : Matrix J J ℚ) = 0 := by
  rw [rationalMatrix, Matrix.map_zero _ (map_zero _), map_zero]

theorem rationalMatrix_add (M N : Matrix J J ℚ) :
    rationalMatrix K (M+N) = rationalMatrix K M + rationalMatrix K N := by
  simp only [rationalMatrix, Matrix.map_add _ (map_add _), map_add]

theorem rationalMatrix_smul (c : ℚ) (M : Matrix J J ℚ) :
    rationalMatrix K (c • M) = (c : K) • rationalMatrix K M := by
  rw [rationalMatrix, Matrix.map_smul' _ _ _ (map_mul _), map_smul]
  rfl

theorem rationalMatrix_norm (M : Matrix J J ℚ) (hne : M ≠ 0) :
    ∃ r : ℚ, 0 < r ∧
      trace K _ (rationalMatrix K Mᵀ * rationalMatrix K M) = (r : K) := by
  refine ⟨(Mᵀ*M).trace, ?_, ?_⟩
  · rw [trace_inner]
    apply Finset.sum_pos' (fun _ _ => mul_self_nonneg _)
    obtain ⟨i, j, hij⟩ : ∃ i j, M i j ≠ 0 := by
      by_contra! he
      exact hne (Matrix.ext fun i j => he i j)
    exact ⟨(i,j), Finset.mem_univ _, mul_self_pos.mpr hij⟩
  · change trace K _ ((Mᵀ.map (Rat.castHom K)).toLin' ∘ₗ (M.map (Rat.castHom K)).toLin') =
      Rat.castHom K (Mᵀ*M).trace
    rw [← Matrix.toLin'_mul, Matrix.trace_toLin'_eq, AddMonoidHom.map_trace, Matrix.map_mul]

variable [DecidableEq ι] [Fintype ι]

theorem place_matrix (σ : Perm (Fin m)) :
    rationalMatrix K (LinearMap.toMatrix' (place ℚ ι σ)) = place K ι σ := by
  apply LinearMap.toMatrix'.injective
  rw [rationalMatrix, LinearMap.toMatrix'_toLin']
  ext i j
  simp only [Matrix.map_apply, LinearMap.toMatrix'_apply]
  change Rat.castHom K ((Pi.single j 1 : (Fin m → ι) → ℚ) (i ∘ σ)) = (Pi.single j 1 : (Fin m → ι) → K) (i ∘ σ)
  simp only [Pi.single_apply, apply_ite (Rat.castHom K), map_one, map_zero]

omit [Field K] [CharZero K] in
theorem place_transpose (σ : Perm (Fin m)) :
    (LinearMap.toMatrix' (place ℚ ι σ))ᵀ = LinearMap.toMatrix' (place ℚ ι σ⁻¹) := by
  ext i j
  simp only [Matrix.transpose_apply, LinearMap.toMatrix'_apply]
  change (Pi.single i 1 : (Fin m → ι) → ℚ) (j ∘ σ) = (Pi.single j 1 : (Fin m → ι) → ℚ) (i ∘ ⇑σ⁻¹)
  have he : j ∘ σ = i ↔ i ∘ ⇑σ⁻¹ = j := by
    constructor
    · rintro rfl; funext k; simp
    · rintro rfl; funext k; simp
  simp only [Pi.single_apply, he]

end
end TruthMines.Results.LefschetzPrimitiveLifting
