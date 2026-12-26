module

public import TruthMines.Results.AlphabetReduction.Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The cost of replacing one child by its parent, after an arbitrary measurement. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.AlphabetReduction

open Finset Matrix TruthMines.Core TruthMines.Core.InformationTheory
open TruthMines.Core.InformationTheory.Quantum
open scoped Classical MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Functional calculus in the given classical outcome coordinates. -/
private theorem log_diagonal (p : Law I) :
    CFC.log (lawDensity p).mat = diagonal (fun i => (Real.log (p.w i) : ℂ)) := by
  let H := (lawDensity p).isHermitian
  let U : Matrix I I ℂ := H.eigenvectorUnitary
  have hu : star U * U = 1 := H.eigenvectorUnitary.property.1
  have hv : U * star U = 1 := H.eigenvectorUnitary.property.2
  have hs := H.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hs
  have h : diagonal (fun i => (p.w i : ℂ)) * U =
      U * diagonal (fun i => (H.eigenvalues i : ℂ)) := by
    change (lawDensity p).mat * U = _
    exact (congrArg (· * U) hs).trans (by
      change U * diagonal (fun i => (H.eigenvalues i : ℂ)) * star U * U = _
      rw [Matrix.mul_assoc, hu, Matrix.mul_one])
  have he : diagonal (fun i => (Real.log (p.w i) : ℂ)) * U =
      U * diagonal (fun i => (Real.log (H.eigenvalues i) : ℂ)) := by
    ext i j
    have hij := congrArg (fun A : Matrix I I ℂ => A i j) h
    simp only [diagonal_mul, mul_diagonal] at hij ⊢
    by_cases hz : U i j = 0
    · simp [hz]
    rw [mul_comm (U i j)] at hij ⊢
    rw [Complex.ofReal_injective (mul_right_cancel₀ hz hij)]
  rw [CFC.log, H.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  change U * diagonal (fun i => (Real.log (H.eigenvalues i) : ℂ)) * star U = _
  rw [← he, Matrix.mul_assoc, hv, Matrix.mul_one]

private theorem law_raw (p q : Law I) :
    posDefRelativeEntropy (lawDensity p).mat (lawDensity q).mat =
      ∑ i, p.w i * (Real.log (p.w i) - Real.log (q.w i)) := by
  rw [posDefRelativeEntropy, log_diagonal, log_diagonal, diagonal_sub]
  unfold lawDensity
  simp only [diagonal_mul_diagonal, trace_diagonal, Complex.re_sum, 
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_re]

/-- Scalar log inequality with the support convention of relative entropy. -/
private theorem scalar_root (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : y = 0 → x = 0) :
    (Real.sqrt x - Real.sqrt y)^2 ≤
      x * (Real.log x - Real.log y) + y - x := by
  rcases hx.eq_or_lt with h | h
  · subst x
    simp [Real.sq_sqrt hy]
  have k : 0 < y := hy.lt_of_ne (fun h' => h.ne (hs h'.symm).symm)
  have ht := Real.log_le_sub_one_of_pos
    (div_pos (Real.sqrt_pos.2 k) (Real.sqrt_pos.2 h))
  rw [Real.log_div (Real.sqrt_pos.2 k).ne' (Real.sqrt_pos.2 h).ne',
    Real.log_sqrt hy, Real.log_sqrt hx, le_sub_iff_add_le,
    le_div_iff₀ (Real.sqrt_pos.2 h)] at ht
  have he := mul_le_mul_of_nonneg_right ht (Real.sqrt_nonneg x)
  rw [mul_assoc, Real.mul_self_sqrt hx] at he
  rw [sub_sq, Real.sq_sqrt hx, Real.sq_sqrt hy]
  linarith

theorem measured_root (p q : Law I)
    (hs : ∀ i, q.w i = 0 → p.w i = 0) (i : I) :
    (Real.sqrt (p.w i) - Real.sqrt (q.w i)) ^ 2 ≤
      posDefRelativeEntropy (lawDensity p).mat (lawDensity q).mat := by
  rw [law_raw]
  apply (single_le_sum (s := univ)
    (f := fun j => (Real.sqrt (p.w j) - Real.sqrt (q.w j))^2)
    (fun _ _ => sq_nonneg _) (mem_univ i)).trans
  have h := sum_le_sum (s := univ)
    (fun j _ => scalar_root _ _ (p.nonneg j) (q.nonneg j) (hs j))
  rwa [sum_sub_distrib, sum_add_distrib, p.total, q.total, add_sub_cancel_right] at h

end TruthMines.Results.AlphabetReduction
