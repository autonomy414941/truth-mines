module

public import TruthMines.Results.BinarySidon.Projection

/-!
# Small support projections from sums of Gram matrices
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.BinarySidon

open Finset Function Real
open scoped Classical

open Matrix

variable {ι : Type} [Fintype ι]

theorem rank_add (A B : Mat ι) : (A+B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

theorem rank_sum {κ : Type} (s : Finset κ) (B : κ → Mat ι) :
    (∑ k ∈ s, B k).rank ≤ ∑ k ∈ s, (B k).rank := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (rank_add _ _).trans (Nat.add_le_add_left ih _)

variable [DecidableEq ι]

theorem rotate_mul {U : Mat ι} (hU : Uᵀ * U = 1) (D E : Mat ι) :
    U * D * Uᵀ * (U * E * Uᵀ) = U * (D * E) * Uᵀ := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᵀ U, hU, one_mul]

theorem rotate_trace {U : Mat ι} (hU : Uᵀ * U = 1) (D : Mat ι) :
    (U * D * Uᵀ).trace = D.trace := by
  rw [trace_mul_cycle, hU, one_mul]

/-- Support of a real symmetric matrix. The factorization by Z makes the
projection minimal without choosing a basis for its image. -/
theorem support_proj {Z : Mat ι} (hZ : Z.IsHermitian) :
    ∃ P Y : Mat ι, Proj P ∧ P * Z = Z ∧ Z * Y = P ∧ P.trace = Z.rank := by
  let U : Mat ι := hZ.eigenvectorUnitary
  let d := hZ.eigenvalues
  let D : Mat ι := diagonal d
  let S : Mat ι := diagonal fun i ↦ if d i ≠ 0 then (1:ℝ) else 0
  let E : Mat ι := diagonal fun i ↦ (d i)⁻¹
  have hU : Uᵀ * U = 1 := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact Unitary.coe_star_mul_self hZ.eigenvectorUnitary
  have h : Z = U * D * Uᵀ := by
    simpa [U, D, d, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using hZ.spectral_theorem
  have hs : S * D = D := by
    unfold S D
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases hi : d i = 0 <;> simp [hi]
  have he : D * E = S := by
    unfold D E S
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases hi : d i = 0 <;> simp [hi]
  refine ⟨U * S * Uᵀ, U * E * Uᵀ, proj_rotate hU (proj_diag (fun i ↦ d i ≠ 0)),
    ?_, ?_, ?_⟩
  · rw [h, rotate_mul hU, hs]
  · rw [h, rotate_mul hU, he]
  · rw [rotate_trace hU, hZ.rank_eq_rank_diagonal, rank_diagonal, Fintype.card_subtype]
    simp only [S, d, trace_diagonal, sum_boole]

/-- If P fixes a sum of Gram matrices, it fixes each generating matrix. -/
theorem fixes_gram {κ : Type} [Fintype κ] {P : Mat ι} (B : κ → Mat ι)
    (h : P * (∑ k, B k * (B k)ᵀ) = ∑ k, B k * (B k)ᵀ) (k : κ) :
    P * B k = B k := by
  let D := 1 - P
  have hm : D * (∑ k, B k * (B k)ᵀ) = 0 := by
    rw [show D = 1 - P from rfl, sub_mul, one_mul, h, sub_self]
  have hn : ∑ j, mass (D * B j) = 0 := by
    have e (j : κ) : mass (D * B j) = (D * (B j * (B j)ᵀ) * Dᵀ).trace := by
      rw [mass, pair, trace_mul_comm, transpose_mul]
      simp only [Matrix.mul_assoc]
    simp only [e, ← trace_sum, ← Finset.sum_mul, ← Finset.mul_sum, hm, zero_mul, trace_zero]
  have hk := mass_zero.mp ((sum_eq_zero_iff_of_nonneg
    (fun j _ ↦ mass_nonneg (D * B j))).mp hn k (mem_univ k))
  rw [show D = 1 - P from rfl, sub_mul, one_mul, sub_eq_zero] at hk
  exact hk.symm

end TruthMines.Results.BinarySidon
