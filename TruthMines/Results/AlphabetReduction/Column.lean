module

public import TruthMines.Results.AlphabetReduction.Encoding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Bessel's inequality for a rectangular isometry, and the size of a binary effect. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.AlphabetReduction

open Finset Matrix TruthMines.Core TruthMines.Core.InformationTheory
open TruthMines.Core.InformationTheory.Quantum
open scoped Classical MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

variable {I J : Type} [Fintype I] [Fintype J]

omit [Fintype J] in
private theorem normGram (A : Matrix I J ℂ) (j : J) :
    (Aᴴ * A) j j = ((∑ i, ‖A i j‖^2 : ℝ) : ℂ) := by
  rw [mul_apply, Complex.ofReal_sum]
  exact sum_congr rfl fun i _ => complex_star_mul_eq_norm_sq _

/-- Squared overlaps with orthogonal columns. -/
theorem project_col [DecidableEq J] (V : Matrix I J ℂ) (hv : Vᴴ * V = 1) (w : I → ℂ) :
    ∑ j, ‖∑ i, w i * star (V i j)‖ ^ 2 ≤ ∑ i, ‖w i‖ ^ 2 := by
  let W : Matrix I Unit ℂ := Matrix.of fun i _ => w i
  have h := posSemidef_conjTranspose_mul_self (W - V * (Vᴴ * W))
  have h1 : (W - V * (Vᴴ * W))ᴴ * (W - V * (Vᴴ * W)) =
      Wᴴ * W - (Vᴴ * W)ᴴ * (Vᴴ * W) := by
    simp only [conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᴴ V, hv, Matrix.one_mul, sub_self, sub_zero]
  rw [h1] at h
  have hp := h.diag_nonneg (i := ())
  rw [Matrix.sub_apply, normGram, normGram, ← Complex.ofReal_sub, Complex.zero_le_real,
    sub_nonneg] at hp
  refine le_trans ?_ hp
  apply le_of_eq
  apply sum_congr rfl
  intro j _
  simp [W, mul_apply, mul_comm]

private theorem povm_remainder [DecidableEq I] (M : FinitePOVM Bool I) :
    (M.effect true - M.effect true * M.effect true).PosSemidef := by
  let P := M.effect true
  let F := M.effect false
  have h : P + F = 1 := by simpa only [Fintype.sum_bool] using M.complete
  have hP : P.PosSemidef := M.positive _
  have hF : F.PosSemidef := M.positive _
  have hil := (hF.mul_mul_conjTranspose_same P).add (hP.mul_mul_conjTranspose_same F)
  rw [hP.isHermitian.eq, hF.isHermitian.eq, show F = 1 - P by
    rw [← h, add_sub_cancel_left]] at hil
  change (P - P * P).PosSemidef
  convert hil using 1
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  abel

theorem povm_row [DecidableEq I] (M : FinitePOVM Bool I) (i : I) :
    ∑ j, ‖M.effect true i j‖ ^ 2 ≤ 1 := by
  have hp := (povm_remainder M).diag_nonneg (i := i)
  have hf := (M.positive false).diag_nonneg (i := i)
  have he := congrArg (fun m : Matrix I I ℂ => m i i) M.complete
  simp only [Fintype.sum_bool, Matrix.add_apply, one_apply_eq] at he
  have ha : (M.effect true * M.effect true) i i =
      ((∑ j, ‖M.effect true i j‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_apply, Complex.ofReal_sum]
    apply sum_congr rfl
    intro j _
    have h := congrArg (fun m : Matrix I I ℂ => m j i) (M.positive true).isHermitian.eq
    simp only [conjTranspose_apply] at h
    rw [← h, complex_mul_star_eq_norm_sq]
  rw [Matrix.sub_apply, ha, sub_nonneg] at hp
  have ht := hp.trans (le_of_le_of_eq (le_add_of_nonneg_right hf) he)
  exact_mod_cast ht

end TruthMines.Results.AlphabetReduction
