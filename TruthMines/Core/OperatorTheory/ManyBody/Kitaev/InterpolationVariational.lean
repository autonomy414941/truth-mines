/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.OperatorTheory.ManyBody.Kitaev.EndpointSpectrum

/-!
# Two finite-dimensional variational bounds

These bounds connect the Rayleigh estimates used for the two unary-clock
endpoints to the native Hermitian spectrum of their interpolation.
-/

@[expose] public section

set_option autoImplicit false

open Finset
open scoped BigOperators Matrix

namespace TruthMines.Core.OperatorTheory.ManyBody.Kitaev

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Expectation of a real diagonal matrix in computational coordinates. -/
theorem energy_real_diagonal (d : ι → ℝ) (v : ι → ℂ) :
    energy (Matrix.diagonal fun j => (d j : ℂ)) v = ∑ j, d j * ‖v j‖ ^ 2 := by
  simp only [energy, overlap, dotProduct, Complex.re_sum, Matrix.mulVec_diagonal, Pi.star_apply]
  refine sum_congr rfl fun j _ => ?_
  have h : star (v j) * ((d j : ℂ) * v j) = (d j : ℂ) * (star (v j) * v j) := by ring
  rw [h, TruthMines.Core.LinearAlgebra.complex_star_mul_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]

omit [DecidableEq ι] in
private theorem energy_conjugate (U M : Op ι) (v : ι → ℂ) :
    energy (U * M * Uᴴ) v = energy M (Uᴴ *ᵥ v) := by
  unfold energy
  simp only [← Matrix.mulVec_mulVec]
  have h := overlap_mulVec_left Uᴴ v (M *ᵥ (Uᴴ *ᵥ v))
  rw [Matrix.conjTranspose_conjTranspose] at h
  rw [← h]

private theorem energy_in_eigenbasis {M : Op ι} (hM : M.IsHermitian) (v : ι → ℂ) :
    energy M v =
      ∑ j, hM.eigenvalues j * ‖((hM.eigenvectorUnitary.val)ᴴ *ᵥ v) j‖ ^ 2 := by
  let U : Op ι := hM.eigenvectorUnitary.val
  let D : Op ι := Matrix.diagonal fun j => (hM.eigenvalues j : ℂ)
  have hD : M = U * D * Uᴴ := by
    have hreal : (Complex.ofReal ∘ hM.eigenvalues) =
        (fun j => (hM.eigenvalues j : ℂ)) := by
      funext j
      rfl
    simpa only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      RCLike.ofReal_eq_complex_ofReal, hreal, U, D] using hM.spectral_theorem
  calc
    energy M v = energy (U * D * Uᴴ) v := congrArg (fun A => energy A v) hD
    _ = energy D (Uᴴ *ᵥ v) := energy_conjugate U D v
    _ = _ := energy_real_diagonal _ _

/-- A common lower bound on the eigenvalues bounds all Rayleigh expectations. -/
theorem eigenvalue_lower_energy {M : Op ι} (hM : M.IsHermitian) {a : ℝ}
    (ha : ∀ j, a ≤ hM.eigenvalues j) (v : ι → ℂ) :
    a * vectorNormSq v ≤ energy M v := by
  let U : Op ι := hM.eigenvectorUnitary.val
  have hu : Uᴴ ∈ Matrix.unitaryGroup ι ℂ := unitary_adjoint hM.eigenvectorUnitary.property
  rw [← vectorNormSq_unitary hu v, energy_in_eigenbasis hM, vectorNormSq, mul_sum]
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (ha j) (sq_nonneg _)

private theorem overlap_single_right (w : ι → ℂ) (j : ι) (c : ℂ) :
    overlap w (Pi.single j c) = star (w j) * c := by
  simp [overlap, dotProduct, Pi.single_apply, mul_ite]

private theorem two_supported_orthogonal (w : ι → ℂ) {i j : ι} (hij : i ≠ j) :
    ∃ y : ι → ℂ, y ≠ 0 ∧ overlap w y = 0 ∧ ∀ k ≠ i, k ≠ j → y k = 0 := by
  by_cases hi : w i = 0
  · refine ⟨Pi.single i 1, ?_, ?_, ?_⟩
    · intro hh
      have h := congrFun hh i
      simp at h
    · simp [overlap_single_right, hi]
    · intro k hk _
      simp [hk]
  · let y : ι → ℂ := Pi.single i (star (w j)) - Pi.single j (star (w i))
    refine ⟨y, ?_, ?_, ?_⟩
    · have hyj : y j = -star (w i) := by simp [y, hij.symm]
      intro hh
      rw [hh, Pi.zero_apply] at hyj
      exact hi (by simpa using hyj.symm)
    · change overlap w (Pi.single i (star (w j)) - Pi.single j (star (w i))) = 0
      rw [overlap_sub_right, overlap_single_right, overlap_single_right,
        mul_comm (star (w i)) (star (w j)), sub_self]
    · intro k hki hkj
      simp [y, hki, hkj]

/-- A Rayleigh lower bound on one orthogonal hyperplane excludes two
eigenvalues strictly below that bound. -/
theorem hyperplane_eigenvalue_pair {M : Op ι} (hM : M.IsHermitian) (w : ι → ℂ) {a : ℝ}
    (ha : ∀ v, overlap w v = 0 → a * vectorNormSq v ≤ energy M v)
    {i j : ι} (hij : i ≠ j) : a ≤ max (hM.eigenvalues i) (hM.eigenvalues j) := by
  by_contra h
  have hh : max (hM.eigenvalues i) (hM.eigenvalues j) < a := lt_of_not_ge h
  have hi := (le_max_left _ _).trans_lt hh
  have hj := (le_max_right _ _).trans_lt hh
  let U : Op ι := hM.eigenvectorUnitary.val
  obtain ⟨y, hy, hyw, hsupport⟩ := two_supported_orthogonal (Uᴴ *ᵥ w) hij
  let v := U *ᵥ y
  have hv : overlap w v = 0 := by
    change overlap w (U *ᵥ y) = 0
    have hh := overlap_mulVec_left Uᴴ w y
    rw [Matrix.conjTranspose_conjTranspose, hyw] at hh
    exact hh.symm
  have hU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hM.eigenvectorUnitary.property
  have hEv : energy M v = ∑ k, hM.eigenvalues k * ‖y k‖ ^ 2 := by
    rw [energy_in_eigenbasis hM]
    change (∑ k, hM.eigenvalues k * ‖(Uᴴ *ᵥ (U *ᵥ y)) k‖ ^ 2) = _
    rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
  have hn : vectorNormSq v = vectorNormSq y :=
    vectorNormSq_unitary hM.eigenvectorUnitary.property y
  have hthreshold (k : ι) (hk : y k ≠ 0) : hM.eigenvalues k < a := by
    by_cases hki : k = i
    · simpa [hki] using hi
    by_cases hkj : k = j
    · simpa [hkj] using hj
    · exact (hk (hsupport k hki hkj)).elim
  obtain ⟨k, hky⟩ := Function.ne_iff.mp hy
  change y k ≠ 0 at hky
  have hs : (∑ k, hM.eigenvalues k * ‖y k‖ ^ 2) < ∑ k, a * ‖y k‖ ^ 2 := by
    refine sum_lt_sum (fun q _ => ?_) ⟨k, mem_univ k, ?_⟩
    · by_cases hq : y q = 0
      · simp [hq]
      · exact mul_le_mul_of_nonneg_right (hthreshold q hq).le (sq_nonneg _)
    · exact mul_lt_mul_of_pos_right (hthreshold k hky) (pow_pos (norm_pos_iff.mpr hky) 2)
  have hlo := ha v hv
  rw [hEv, hn, vectorNormSq, mul_sum] at hlo
  exact not_lt_of_ge hlo hs

end

end TruthMines.Core.OperatorTheory.ManyBody.Kitaev
