/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TruthMines.Core.LinearAlgebra.Unitary

/-!
# Trace estimates used by the canonical Wilson normal form

The real trace of an error matrix is bounded by the matrix dimension
times its Hilbert-space operator norm. The dimension cancels under
the existing Wilson normalization.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open Finset Matrix
open scoped Matrix.Norms.L2Operator Matrix BigOperators

private theorem norm_matrix_entry_le_l2_opNorm {N : ℕ}
    (M : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) : ‖M i j‖ ≤ ‖M‖ := by
  let e : EuclideanSpace ℂ (Fin N) := PiLp.single 2 j 1
  let v : EuclideanSpace ℂ (Fin N) := (EuclideanSpace.equiv _ _).symm (M *ᵥ e)
  have he : (fun k => e k) = Pi.single j 1 := by
    funext k
    by_cases hk : k = j <;> simp [e, PiLp.single_apply, hk]
  have hv : v i = M i j := by
    change (M *ᵥ (fun k => e k)) i = _
    rw [he, Matrix.mulVec_single_one]
    rfl
  have hn : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  calc
    ‖M i j‖ = ‖v i‖ := by rw [hv]
    _ ≤ ‖v‖ := PiLp.norm_apply_le v i
    _ ≤ ‖M‖ * ‖e‖ := Matrix.l2_opNorm_mulVec M e
    _ = ‖M‖ := by rw [hn, mul_one]

/-- The normalized real trace is contractive in the Hilbert-space
operator norm, before dividing by the positive matrix dimension. -/
theorem abs_re_trace_le_dim_mul_l2_opNorm {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    |M.trace.re| ≤ (N : ℝ) * ‖M‖ := by
  calc
    _ ≤ ‖M.trace‖ := Complex.abs_re_le_norm _
    _ ≤ ∑ i : Fin N, ‖M i i‖ := by simpa [Matrix.trace, Matrix.diag] using
      (norm_sum_le (univ : Finset (Fin N)) fun i => M i i)
    _ ≤ ∑ _i : Fin N, ‖M‖ := Finset.sum_le_sum fun i _ => norm_matrix_entry_le_l2_opNorm M i i
    _ = _ := by simp

/-- A skew-adjoint matrix has zero real trace. -/
theorem re_trace_eq_zero_of_skew {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : Aᴴ = -A) : A.trace.re = 0 := by
  have h := congrArg (fun T : Matrix (Fin N) (Fin N) ℂ => T.trace.re) hA
  simp [Matrix.trace_conjTranspose, Matrix.trace_neg] at h
  linarith

/-- For a skew generator the real trace of its square is the negative
squared Hilbert–Schmidt norm used by the existing Wilson assets. -/
theorem re_trace_sq_eq_neg_hsNormSq_of_skew {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : Aᴴ = -A) : (A ^ 2).trace.re = -TruthMines.Core.LinearAlgebra.hsNormSq A := by
  have h := congrArg Complex.re (TruthMines.Core.LinearAlgebra.hsInner_self_eq_hsNormSq A)
  simp [TruthMines.Core.LinearAlgebra.hsInner, hA, pow_two, Matrix.trace_neg] at h ⊢
  linarith

end TruthMines.Core.MeasureTheory.GaugeTheory
