module
public import TruthMines.Results.WilsonAdjointEdge.Statement
import Mathlib.Tactic.Linarith

/-! The scalar envelope of an adjoint section has no larger Dirichlet energy. -/

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory Matrix
open scoped Matrix.Norms.Frobenius

namespace TruthMines.Results.WilsonAdjointEdge

noncomputable section

private theorem frobHS (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖A‖ = Real.sqrt (hsNormSq A) := by
  rw [Matrix.frobenius_norm_def, Real.sqrt_eq_rpow, hsNormSq]
  simp only [Real.rpow_two]

public theorem color_sq (v : Fin 3 → ℝ) :
    hsNormSq (color v) = 2 * ∑ a, v a ^ 2 := by
  apply Complex.ofReal_injective
  rw [← hsInner_self_eq_hsNormSq, color, hsInner_sum_left]
  simp only [hsInner_smul_left, hsInner_sum_right, hsInner_smul_right,
    Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_sum, Complex.ofReal_pow]
  have h (a b : Fin 3) :
      hsInner (pauliMatrix a.succ) (pauliMatrix b.succ) =
        if a = b then 2 else 0 := by
    simp [hsInner, pauliMatrix_conjTranspose, pauliMatrix_trace_mul]
  simp [h, Finset.mul_sum, sq, mul_assoc, mul_comm, mul_left_comm]

private theorem rotate_sq (U : SUN 2) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    hsNormSq (U.1 * A * U.1ᴴ) = hsNormSq A := by
  have hU := (Matrix.mem_specialUnitaryGroup_iff.mp U.2).1
  rw [← hsNormSq_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hsNormSq_mul_left_unitary hU,
    hsNormSq_conjTranspose, hsNormSq_mul_left_unitary hU]

public def radius {L : ℕ+} (v : Field L) (x : Site4D (Period L)) : ℝ :=
  Real.sqrt (hsNormSq (color (v x))) / Real.sqrt 2

public theorem radius_mass {L : ℕ+} (v : Field L) :
    ∑ x, radius v x ^ 2 = mass v := by
  unfold mass radius
  simp_rw [div_pow, Real.sq_sqrt (hsNormSq_nonneg _), Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

public theorem diamagnetic {L : ℕ+} (U : GaugeConfig 2 (Period L)) (v : Field L) :
    ∑ e : Link4D (Period L), (radius v e.1 - radius v (shiftSite e.1 e.2))^2 ≤
      energy U v := by
  refine Finset.sum_le_sum fun e _ => ?_
  let A := color (v e.1)
  let B := color (v (shiftSite e.1 e.2))
  let C := (U e).1 * B * (U e).1ᴴ
  have h := abs_norm_sub_norm_le A C
  rw [frobHS, frobHS, frobHS, show hsNormSq C = hsNormSq B from rotate_sq (U e) B] at h
  have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, Real.sq_sqrt (hsNormSq_nonneg _)] at hh
  unfold radius
  rw [← sub_div, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  exact div_le_div_of_nonneg_right hh (by norm_num)

end
end TruthMines.Results.WilsonAdjointEdge
