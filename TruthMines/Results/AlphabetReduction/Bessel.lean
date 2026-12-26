module

public import TruthMines.Results.AlphabetReduction.Column
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The number of discarded coordinates and the Schmidt rank do not enter the variance. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.AlphabetReduction

open Finset Matrix TruthMines.Core TruthMines.Core.InformationTheory
open TruthMines.Core.InformationTheory.Quantum
open scoped Classical MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

namespace Code

variable {D Q E R : Type} [Fintype D] [Fintype Q] [Fintype E] [Fintype R]
  (C : Code D (Q × E) R)

/-- Leave out the second Schmidt amplitude, to be charged to the POVM. -/
def kernel (x y : D) (u v : Q × R) : ℂ :=
  ∑ e, C.col x u e * star (C.V (v.1,e) (y,v.2))

theorem cross_kernel (x y : D) (u v : Q × R) :
    C.cross x y u v = C.kernel x y u v * C.s v.2 := by
  simp only [cross, mul_apply, conjTranspose_apply, kernel, Finset.sum_mul]
  refine sum_congr rfl fun e _ => ?_
  simp only [col, unfoldState, of_apply, pre_apply, star_mul', Complex.star_def,
    Complex.conj_ofReal, mul_assoc]

private theorem fix_target (x : D) (u : Q × R) (j : Q) :
    ∑ y, ∑ r, ‖C.kernel x y u (j,r)‖^2 ≤ ∑ e, ‖C.col x u e‖^2 := by
  let w : Q × E → ℂ := fun i => if i.1 = j then C.col x u i.2 else 0
  have h := project_col C.V C.iso w
  have ha (y : D) (r : R) : ∑ i, w i * star (C.V i (y,r)) = C.kernel x y u (j,r) := by
    rw [Fintype.sum_prod_type, sum_eq_single j]
    · simp [w,kernel]
    · intro k _ hk
      simp [w,hk]
    simp
  have hb : ∑ i, ‖w i‖^2 = ∑ e, ‖C.col x u e‖^2 := by
    rw [Fintype.sum_prod_type, sum_eq_single j]
    · simp [w]
    · intro k _ hk
      simp [w,hk]
    simp
  rw [hb, Fintype.sum_prod_type] at h
  simpa only [ha] using h

private theorem fix_source (x : D) (u : Q × R) :
    ∑ y, ∑ v, ‖C.kernel x y u v‖^2 ≤
      (Fintype.card Q : ℝ) * ∑ e, ‖C.col x u e‖^2 := by
  simp only [Fintype.sum_prod_type]
  rw [sum_comm]
  exact (sum_le_sum (s := univ) (fun j _ => C.fix_target x u j)).trans_eq (by simp)

theorem row_mass (x : D) :
    ∑ y, ∑ u, ∑ v, ‖C.kernel x y u v‖^2 ≤ (Fintype.card Q : ℝ) := by
  have h : ∑ u, ∑ e, ‖C.col x u e‖^2 = 1 := by
    have ht := (C.out x).trace_one
    simp only [out, cross, Matrix.trace, diag_apply, mul_apply, conjTranspose_apply,
      complex_mul_star_eq_norm_sq, ← Complex.ofReal_sum] at ht
    exact_mod_cast ht
  rw [sum_comm]
  refine (sum_le_sum (s := univ) fun u _ => C.fix_source x u).trans_eq ?_
  rw [← Finset.mul_sum, h, mul_one]

theorem kernel_mass (s : Finset D) :
    ∑ u, ∑ v, ∑ p ∈ s.offDiag, ‖C.kernel p.1 p.2 u v‖^2 ≤
      (s.card : ℝ) * Fintype.card Q := by
  let h (p : D × D) := ∑ u, ∑ v, ‖C.kernel p.1 p.2 u v‖^2
  have he : ∑ u, ∑ v, ∑ p ∈ s.offDiag, ‖C.kernel p.1 p.2 u v‖^2 =
      ∑ p ∈ s.offDiag, h p := by
    unfold h
    rw [sum_comm (s := s.offDiag)]
    exact sum_congr rfl fun u _ => sum_comm
  rw [he]
  have hsub : s.offDiag ⊆ s ×ˢ (univ : Finset D) := by
    intro p hp
    exact mem_product.mpr ⟨(mem_offDiag.mp hp).1,mem_univ _⟩
  refine (sum_le_sum_of_subset_of_nonneg hsub (f := h) (fun _ _ _ =>
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)).trans ?_
  rw [sum_product]
  exact (sum_le_sum fun x _ => C.row_mass x).trans_eq (by simp)

theorem test_mass (M : FinitePOVM Bool (Q × R)) :
    ∑ u, ∑ v, ‖M.effect true v u * (C.s v.2 : ℂ)‖^2 ≤ (Fintype.card Q : ℝ) := by
  rw [sum_comm]
  calc
    _ ≤ ∑ v : Q × R, (C.s v.2)^2 := by
      refine sum_le_sum fun v _ => ?_
      simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [← Finset.sum_mul]
      exact (mul_le_mul_of_nonneg_right (povm_row M v) (sq_nonneg _)).trans_eq (one_mul _)
    _ = _ := by simp [Fintype.sum_prod_type, C.unit]

end Code

end TruthMines.Results.AlphabetReduction
