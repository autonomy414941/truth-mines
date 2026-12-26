module

public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Finite positive index

The scalar minorant `2sx − s²x² ≤ 1_{x>0}` turns trace and squared tensor norm
into a positive subspace. We retain the coefficient matrix of the subspace, so
that positivity can be transported directly to the variational problem.
-/

open Matrix Unitary ComplexConjugate Finset
@[expose] public noncomputable section
namespace TruthMines.Results.NeumannCount

variable {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}

private lemma trace_real (hA : A.IsHermitian) :
    (∑ i, (A i i).re) = ∑ i, hA.eigenvalues i := by
  have h := congrArg Complex.re hA.trace_eq_sum_eigenvalues
  simpa [Matrix.trace, Complex.re_sum] using h

private lemma trace_square (hA : A.IsHermitian) :
    (∑ i, ∑ j, ‖A i j‖^2) = ∑ i, hA.eigenvalues i ^ 2 := by
  apply Complex.ofReal_injective
  calc
    _ = (A*A).trace := by
      simp only [Complex.ofReal_sum, Matrix.trace, diag_apply, Matrix.mul_apply]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [← hA.apply j i, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    _ = _ := by
      conv_lhs =>
        rw [hA.spectral_theorem, ← map_mul, diagonal_mul_diagonal, conjStarAlgAut_apply,
          trace_mul_cycle, coe_star_mul_self, one_mul, trace_diagonal]
      simp only [Complex.ofReal_sum, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal,
        Complex.ofReal_mul, pow_two]

private lemma pos_count (hA : A.IsHermitian) {s : ℝ} (hs : 0 < s) :
    2*s*(∑ i, (A i i).re) - s^2*(∑ i, ∑ j, ‖A i j‖^2) ≤
      (Fintype.card {i // 0 < hA.eigenvalues i} : ℝ) := by
  rw [trace_real hA, trace_square hA, Fintype.card_subtype, card_filter,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Nat.cast_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : 0 < hA.eigenvalues i
  · simp only [ite_eq_left hi, Nat.cast_one]
    nlinarith [sq_nonneg (s*hA.eigenvalues i-1)]
  · simp only [ite_eq_right hi, Nat.cast_zero]
    exact sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (not_lt.mp hi)).trans (by positivity))

private lemma diag_positive {r : Fin n → ℝ} (hr : ∀ i, 0 < r i)
    {c : Fin n → ℂ} (hc : c ≠ 0) :
    0 < (star c ⬝ᵥ (diagonal (fun i => (r i : ℂ)) *ᵥ c)).re := by
  have he (i : Fin n) : (star c i * (diagonal (fun j => (r j : ℂ)) *ᵥ c) i).re =
      r i * ‖c i‖^2 := by
    have hi : (diagonal (fun j => (r j : ℂ)) *ᵥ c) i = (r i : ℂ) * c i := by
      simp [mulVec, dotProduct, diagonal_apply]
    rw [hi, Pi.star_apply, Complex.star_def, mul_comm, mul_assoc, Complex.mul_conj,
      ← Complex.ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  unfold dotProduct
  rw [Complex.re_sum]
  simp_rw [he]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hc
  refine sum_pos' (fun j _ => mul_nonneg (hr j).le (sq_nonneg _)) ⟨i, mem_univ i, ?_⟩
  exact mul_pos (hr i) (pow_pos (norm_pos_iff.mpr hi) 2)

theorem positive_space (hA : A.IsHermitian) {s : ℝ} (hs : 0 < s)
    (hk : (k : ℝ) < 2*s*(∑ i, (A i i).re) - s^2*(∑ i, ∑ j, ‖A i j‖^2)) :
    ∃ V : Matrix (Fin n) (Fin (k+1)) ℂ, ∀ c : Fin (k+1) → ℂ, c ≠ 0 →
      0 < (star (V *ᵥ c) ⬝ᵥ (A *ᵥ (V *ᵥ c))).re := by
  have hcard : k < Fintype.card {i // 0 < hA.eigenvalues i} := by
    exact_mod_cast hk.trans_le (pos_count hA hs)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (k+1)) ≤ Fintype.card {i // 0 < hA.eigenvalues i} by
      rw [Fintype.card_fin]; exact hcard)
  let f (i : Fin (k+1)) := (e i).val
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  let U := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  let V := U.submatrix id f
  have hU : Uᴴ * A * U = diagonal (fun i => (hA.eigenvalues i : ℂ)) := by
    have hu := hA.conjStarAlgAut_star_eigenvectorUnitary
    rw [conjStarAlgAut_apply, coe_star, star_star, star_eq_conjTranspose] at hu
    exact hu
  have hV : Vᴴ * A * V = diagonal (fun i => (hA.eigenvalues (f i) : ℂ)) := by
    have h := congrArg (fun M => M.submatrix f f) hU
    rw [submatrix_mul _ _ f id f Function.bijective_id,
      submatrix_mul _ _ f id id Function.bijective_id, submatrix_id_id,
      submatrix_diagonal _ _ hf] at h
    unfold V
    rw [conjTranspose_submatrix]
    exact h
  refine ⟨V, fun c hc => ?_⟩
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hV]
  exact diag_positive (r := fun i => hA.eigenvalues (f i)) (fun i => (e i).property) hc

end TruthMines.Results.NeumannCount
