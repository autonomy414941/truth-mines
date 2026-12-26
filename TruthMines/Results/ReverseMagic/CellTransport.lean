module

public import TruthMines.Results.ReverseMagic.Statement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Transfer through a two-qubit crossing

The real matrix of f ZI + g IZ + c XX + b YY is expressed in its local
Pauli frames.  The external input is a general traceless matrix in the
real basis X, iY, Z. The two output blocks are normalized partial traces.
The final estimate gives uniform control even when the limiting gate has
a vanishing transfer coefficient. See Combined.md, sections 4 and 5.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ReverseMagic.CellTransport

open Matrix

abbrev Two := Matrix (Fin 2) (Fin 2) ℝ
abbrev Four := Matrix (Fin 4) (Fin 4) ℝ

def cell (f g c b : ℝ) : Four :=
  !![f+g, 0, 0, c-b; 0, f-g, c+b, 0; 0, c+b, g-f, 0; c-b, 0, 0, -f-g]

def traceless (x y z : ℝ) : Two := !![z, x+y; x-y, -z]

def external (A : Two) : Four :=
  !![A 0 0, A 0 1, 0, 0; A 1 0, A 1 1, 0, 0;
    0, 0, A 0 0, A 0 1; 0, 0, A 1 0, A 1 1]

def toSystem (A : Four) : Two :=
  !![(A 0 0 + A 1 1)/2, (A 0 2 + A 1 3)/2;
     (A 2 0 + A 3 1)/2, (A 2 2 + A 3 3)/2]

def toExternal (A : Four) : Two :=
  !![(A 0 0 + A 2 2)/2, (A 0 1 + A 2 3)/2;
     (A 1 0 + A 3 2)/2, (A 1 1 + A 3 3)/2]

def retain (f g c b : ℝ) := f^2 + g^2 - c^2 - b^2
def transmit (f g : ℝ) := 4*f*g

variable (f g c b : ℝ)

set_option maxHeartbeats 1800000 in
theorem cell_square (h : f*g = c*b) (hu : f^2 + g^2 + c^2 + b^2 = 1) :
    cell f g c b * cell f g c b = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [cell, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_succ] <;>
    linarith

set_option maxHeartbeats 3600000 in
theorem external_diagonal (x y z : ℝ) :
    toExternal (cell f g c b * external (traceless x y z) * cell f g c b) =
      traceless ((f^2+c^2-g^2-b^2)*x) ((f^2+b^2-g^2-c^2)*y) (retain f g c b*z) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [cell, toExternal, external, traceless, retain, Matrix.mul_apply,
      Fin.sum_univ_succ, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_succ] <;>
    ring

set_option maxHeartbeats 3600000 in
theorem system_transfer (h : f*g = c*b) (x y z : ℝ) :
    toSystem (cell f g c b * external (traceless x y z) * cell f g c b) =
      traceless 0 0 (transmit f g*z) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [cell, toSystem, external, traceless, transmit, Matrix.mul_apply,
      Fin.sum_univ_succ, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_succ] <;>
    linarith [congrArg (fun t : ℝ => t*z) h]

theorem transfer_loss (h : f*g = c*b) (hu : f^2 + g^2 + c^2 + b^2 = 1) :
    |transmit f g| ≤ 1 - (retain f g c b)^2 := by
  have h₁ : |transmit f g| ≤ 2*(f^2+g^2) := by
    unfold transmit
    rw [abs_le]
    constructor <;> linarith [sq_nonneg (f-g), sq_nonneg (f+g)]
  have h₂ : |transmit f g| ≤ 2*(c^2+b^2) := by
    unfold transmit
    rw [abs_le]
    constructor <;> linarith [sq_nonneg (c-b), sq_nonneg (c+b)]
  have h₃ : 1 - (retain f g c b)^2 = 4*(f^2+g^2)*(c^2+b^2) := by
    unfold retain
    linear_combination -(1 + (f^2 + g^2 + c^2 + b^2)) * hu
  rw [h₃]
  rcases le_total (f^2+g^2) (c^2+b^2) with hfg | hcb
  · have hh : 1 ≤ 2*(c^2+b^2) := by linarith
    linarith [mul_le_mul_of_nonneg_left hh (add_nonneg (sq_nonneg f) (sq_nonneg g))]
  · have hh : 1 ≤ 2*(f^2+g^2) := by linarith
    linarith [mul_le_mul_of_nonneg_left hh (add_nonneg (sq_nonneg c) (sq_nonneg b))]

/-- Bounds an injected coefficient by the actual squared leakage, times a
factor vanishing with the transfer. The variable r is the product of squared
retained eigenvalues at the other positions in an external label. -/
theorem injection_bound (h : f*g = c*b) (hu : f^2 + g^2 + c^2 + b^2 = 1)
    (a r : ℝ) (hr : r ≤ 1) :
    (a * transmit f g)^2 ≤
      a^2 * (1 - (retain f g c b)^2 * r) * |transmit f g| := by
  have hc := transfer_loss f g c b h hu
  have hx : |transmit f g| ≤ 1 - (retain f g c b)^2 * r := by
    linarith [mul_le_mul_of_nonneg_left hr (sq_nonneg (retain f g c b))]
  rw [mul_pow, ← sq_abs (transmit f g), pow_two |transmit f g|, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hx (abs_nonneg _)) (sq_nonneg a)

end TruthMines.Results.ReverseMagic.CellTransport
