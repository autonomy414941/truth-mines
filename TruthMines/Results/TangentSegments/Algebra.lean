module

public import TruthMines.Results.TangentSegments.Statement
import Mathlib.Tactic.Ring

/-! Two exact factorizations of the determinant and its leading sign. -/

public section

namespace TruthMines.Results.TangentSegments

open Matrix Filter Set Topology

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {X : Type*} [TopologicalSpace X]


theorem det_base (E : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (C : Matrix κ ι ℝ)
    (D : Matrix κ κ ℝ) (hD : D.det ≠ 0) :
    (fromBlocks E B C D).det = D.det * (E - B * D⁻¹ * C).det := by
  let _ := D.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr hD)
  rw [det_fromBlocks₂₂, invOf_eq_nonsing_inv]

theorem exact_contact (E : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (C : Matrix κ ι ℝ)
    (D : Matrix κ κ ℝ) (v w : ℝ) :
    (coupled 0 E B C D 0 v w).det =
      (v*w)^Fintype.card ι * (fromBlocks E B C D).det := by
  let scale (z : ℝ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := fromBlocks (z • 1) 0 0 1
  have scale_det (z : ℝ) : (scale z).det = z^Fintype.card ι := by
    simp [scale]
  have mul_eq : coupled 0 E B C D 0 v w =
      scale v * fromBlocks E B C D * scale w := by
    simp only [scale, coupled, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, add_zero,
      zero_add, zero_smul, smul_smul, mul_comm w v]
  rw [mul_eq, det_mul, det_mul, scale_det, scale_det, mul_pow]
  ring

/-- On the compact segment of normalized parameters the determinant
has the sign of D when the two reduced forms are positive. -/
theorem normalized_pos (A E : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (C : Matrix κ ι ℝ)
    (D : Matrix κ κ ℝ) (hD : D.det ≠ 0) (hA : A.PosDef)
    (hS : (E - B * D⁻¹ * C).PosDef) (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) :
    0 < D.det * (fromBlocks (z • A + (1-z) • E) B ((1-z) • C) D).det := by
  have h : (z • A + (1-z) • (E - B * D⁻¹ * C)).PosDef := by
    rcases hz.1.eq_or_lt with h | h
    · simpa [← h] using hS
    rcases hz.2.eq_or_lt with h' | h'
    · simpa [h'] using hA
    exact (hA.smul h).add (hS.smul (sub_pos.mpr h'))
  rw [det_base _ _ _ D hD, Matrix.mul_smul, add_sub_assoc, ← smul_sub, ← mul_assoc]
  exact mul_pos (mul_self_pos.mpr hD) h.det_pos

theorem normalized_det (A E : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (C : Matrix κ ι ℝ)
    (D : Matrix κ κ ℝ) (hD : D.det ≠ 0) (u v w z : ℝ)
    (hz : (u + v*w) * z = u) :
    (coupled A E B C D u v w).det = (u + v*w)^Fintype.card ι *
      (fromBlocks (z • A + (1-z) • E) B ((1-z) • C) D).det := by
  have h' : (u + v*w) * (1-z) = v*w := by
    rw [mul_sub, mul_one, hz, add_sub_cancel_left]
  rw [coupled, det_base _ _ _ D hD, det_base _ _ _ D hD, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_smul]
  rw [mul_left_comm _ D.det, ← det_smul, smul_sub, smul_add, smul_smul, smul_smul,
    smul_smul, hz, h']


end TruthMines.Results.TangentSegments
