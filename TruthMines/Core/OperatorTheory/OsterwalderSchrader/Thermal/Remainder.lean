module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Thermal.Vacuum

/-!
# Control of nonvacuum thermal contributions by reflected four-slab traces
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.ThermalTransfer

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : ThermalTransfer H)

theorem row_sq_le {p w n : ℕ} (h : 2*w+2*n < p) (A : H →L[ℂ] H) (i : T.Index) :
    ‖T.row p w n A i‖ ^ 2 ≤ T.diagonal p w 0 A i * T.diagonal p w n A i := by
  rw [row, norm_mul, Complex.norm_real, Real.norm_of_nonneg
    (div_nonneg (pow_nonneg (T.nonneg i) _) (T.pos p (by omega)).le),
    mul_pow, diagonal_zero, diagonal]
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm ..) 2) (sq_nonneg _)).trans_eq ?_
  rw [div_pow, ← pow_mul, show (p-(2*w+n))*2 = (p-2*w) + (p-(2*w+2*n)) by omega, pow_add]
  ring

theorem diagonal_sq_le {p w : ℕ} (h : 4*w < p) (A : H →L[ℂ] H) (i : T.Index) :
    T.diagonal p w 0 A i ^ 2 ≤ T.mass p i * T.diagonal p (2*w) 0 (star A * A) i := by
  have hpos : 0 < p := by omega
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (T.parallel_le hpos (2*w) (star A * A) i) (T.mass_nonneg hpos i))
  rw [← T.mean_term_sq (by omega : 2*(2*w) < p), mul_apply_eq_comp,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    inner_self_eq_norm_sq_to_K, norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (div_nonneg (pow_nonneg (T.nonneg i) _) (T.pos p hpos).le), norm_pow,
    diagonal_zero]
  simp

/-- Thermal weight of the omitted columns, bounded by one fixed four-slab trace. -/
theorem omitted_diagonal_le {p w : ℕ} (h : 4*w < p) (A : H →L[ℂ] H) (i : T.Index) :
    ‖T.pair p w 0 A‖ - T.diagonal p w 0 A i ≤
      Real.sqrt ((1-T.mass p i) * ‖T.pair p (2*w) 0 (star A * A)‖) := by
  classical
  have hp : 0 < p := by omega
  have he := squared_trace_le
    (hasSum_ite_sub_hasSum (T.hasSum_diagonal_zero p w (by omega) A) i)
    (hasSum_ite_sub_hasSum (T.hasSum_mass hp) i)
    (T.hasSum_diagonal_zero p (2*w) (by omega) (star A * A))
    (fun _ => by split; exact le_rfl; exact T.mass_nonneg hp _)
    (T.diagonal_nonneg hp _ _ _)
    (fun j => by
      by_cases hj : j = i
      · simp [hj]
      · simpa only [ite_eq_right hj, Real.norm_eq_abs, sq_abs] using T.diagonal_sq_le h A j)
  rw [Real.norm_eq_abs, sq_abs] at he
  exact Real.le_sqrt_of_sq_le he

/-- At every shift the omitted part is controlled by the zero-delay
four-slab trace and the two-slab trace at twice that shift. -/
theorem omitted_pair_le {p w n : ℕ} (hw : 4*w < p) (hn : 2*w+2*n < p)
    (A : H →L[ℂ] H) (i : T.Index) :
    ‖T.pair p w n A - T.row p w n A i‖ ≤
      Real.sqrt (Real.sqrt ((1-T.mass p i) * ‖T.pair p (2*w) 0 (star A * A)‖) *
        ‖T.pair p w (2*n) A‖) := by
  classical
  have hp : 0 < p := by omega
  have he := squared_trace_le
    (hasSum_ite_sub_hasSum (T.hasSum_pair p w n (by omega) A) i)
    (hasSum_ite_sub_hasSum (T.hasSum_diagonal_zero p w (by omega) A) i)
    (T.hasSum_diagonal p w n hn A)
    (fun _ => by split; exact le_rfl; exact T.diagonal_nonneg hp _ _ _ _)
    (T.diagonal_nonneg hp _ _ _)
    (fun j => by
      by_cases hj : j = i
      · simp [hj]
      · simpa only [ite_eq_right hj] using T.row_sq_le hn A j)
  exact Real.le_sqrt_of_sq_le (he.trans
    (mul_le_mul_of_nonneg_right (T.omitted_diagonal_le hw A i) (norm_nonneg _)))

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.ThermalTransfer
