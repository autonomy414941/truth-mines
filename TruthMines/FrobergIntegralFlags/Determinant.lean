import Mathlib.Algebra.Order.Star.Int
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# An integral Hadamard bound

This form of the determinant bound lets a certificate propose a triangular
change of columns and check only squared norms. The proof stays over ℤ.
For the induction step use the first adjugate column, as in Mathlib's
`Matrix.PosDef.det_pos`, and compare its quadratic form with the one on
the first coordinate axis.
-/

namespace TruthMines.FrobergIntegralFlags

open Matrix
open scoped Matrix

variable {m : ℕ}

private theorem gram_det_le (N : Matrix (Fin m) (Fin m) ℤ) (hN : N.PosDef) :
    N.det ≤ ∏ i, N i i := by
  induction m with
  | zero => simp
  | succ k ih =>
    let M := N.submatrix Fin.succ Fin.succ
    have hM : M.PosDef := hN.submatrix (Fin.succ_injective k)
    let v := N.adjugate.col 0
    let u : Fin (k+1) → ℤ := Pi.single 0 M.det
    have hv : v 0 = M.det := by simp [v, M, adjugate_fin_succ_eq_det_submatrix]
    have hNv : N *ᵥ v = Pi.single 0 N.det := by
      ext i
      simp only [v, ← col_mul_eq_mulVec_col, mul_adjugate, col_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.one_apply, Pi.single_apply]
      simp
    have hNu : (N *ᵥ u) 0 = N 0 0 * M.det := by
      simp [u, Matrix.mulVec]
    have hsym : v ⬝ᵥ N *ᵥ u = u ⬝ᵥ N *ᵥ v := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hN.1.isSymm.eq, dotProduct_comm]
    have hpos := hN.posSemidef.dotProduct_mulVec_nonneg (u - v)
    rw [star_trivial, mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      hsym, hNv, dotProduct_single, dotProduct_single, hv] at hpos
    have huu : u ⬝ᵥ N *ᵥ u = M.det * (N 0 0 * M.det) :=
      (single_dotProduct _ _ _).trans (by rw [hNu])
    rw [huu, show u 0 = M.det by simp [u]] at hpos
    have hstep : N.det ≤ N 0 0 * M.det := by
      apply le_of_mul_le_mul_left _ hM.det_pos
      linarith
    rw [Fin.prod_univ_succ]
    exact hstep.trans (mul_le_mul_of_nonneg_left (ih M hM) hN.diag_pos.le)

theorem hadamard (B : Matrix (Fin m) (Fin m) ℤ) :
    B.det ^ 2 ≤ ∏ i, ∑ j, B j i ^ 2 := by
  by_cases h : B.det = 0
  · rw [h, zero_pow (by decide : 2 ≠ 0)]
    exact Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hinj : Function.Injective B.mulVec := by
    intro x y he
    exact sub_eq_zero.mp (Matrix.eq_zero_of_mulVec_eq_zero h (by rw [mulVec_sub, he, sub_self]))
  have hpos : (Bᵀ * B).PosDef := by
    simpa using PosDef.conjTranspose_mul_self B hinj
  simpa only [det_mul, det_transpose, Matrix.mul_apply, transpose_apply, sq] using
    gram_det_le _ hpos

/-- An exact upper bound. The algorithm that suggests `T` can be inexact. -/
def ShortColumns (B : Matrix (Fin m) (Fin m) ℤ) (D : ℤ) : Prop :=
  ∃ (T : Matrix (Fin m) (Fin m) ℤ) (L : ℤ), T.IsUpperTriangular ∧
    (∀ i, T i i = L) ∧ (∏ i, ∑ j, (B * T) j i ^ 2) < (2 * D * L ^ m) ^ 2

theorem ShortColumns.bound {B : Matrix (Fin m) (Fin m) ℤ} {D : ℤ}
    (h : ShortColumns B D) (hD : 0 < D) : |B.det| < 2 * D := by
  obtain ⟨T, L, ht, hd, hshort⟩ := h
  have he : T.det = L ^ m := by simp [det_of_isUpperTriangular ht, hd]
  have hlt := (hadamard (B * T)).trans_lt hshort
  rw [det_mul, he, mul_pow, mul_pow (2 * D)] at hlt
  have hsq := lt_of_mul_lt_mul_right hlt (sq_nonneg _)
  exact lt_of_not_ge fun hf => (not_le_of_gt hsq)
    (by simpa using pow_le_pow_left₀ (by omega : 0 ≤ 2 * D) hf 2)

end TruthMines.FrobergIntegralFlags
