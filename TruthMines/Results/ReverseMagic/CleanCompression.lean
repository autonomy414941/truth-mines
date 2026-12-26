module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Abel

/-!
# Multiplication defect of compression to a clean subspace

For the isometry including a fixed external string, the failure of the
compressed observables to multiply factors through two leakage maps. A
separate trace identity converts defects of the Pauli relations into a
trace estimate without presupposing that a unital map preserves trace.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.ReverseMagic.CleanCompression

open Matrix

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def comp (J : Matrix κ ι ℂ) (A : Matrix κ κ ℂ) : Matrix ι ι ℂ :=
  Jᴴ * A * J

def spill (J : Matrix κ ι ℂ) (A : Matrix κ κ ℂ) : Matrix κ ι ℂ :=
  (1 - J * Jᴴ) * A * J

theorem complement_square (J : Matrix κ ι ℂ) (hJ : Jᴴ * J = 1) :
    (1 - J * Jᴴ) * (1 - J * Jᴴ) = 1 - J * Jᴴ := by
  have he : J * Jᴴ * (J * Jᴴ) = J * Jᴴ := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc J Jᴴ J, hJ, Matrix.mul_one]
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, he, Matrix.one_mul, sub_self,
    sub_zero]

theorem comp_defect (J : Matrix κ ι ℂ) (hJ : Jᴴ * J = 1)
    (A B : Matrix κ κ ℂ) :
    comp J (A * B) - comp J A * comp J B = (spill J Aᴴ)ᴴ * spill J B := by
  have h : (1 - J * Jᴴ)ᴴ = 1 - J * Jᴴ := by simp
  unfold comp spill
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, h,
    Matrix.conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (1 - J * Jᴴ) (1 - J * Jᴴ),
    complement_square J hJ, Matrix.sub_mul, Matrix.one_mul]
  simp only [Matrix.mul_sub, Matrix.mul_assoc]

omit [Fintype κ] [DecidableEq κ] in
theorem trace_defect (A B : Matrix ι ι ℂ) :
    ((A * B + B * A) * B).trace =
      (A.trace + A.trace) - ((A * (1 - B * B)).trace + (A * (1 - B * B)).trace) := by
  have h : (B * A * B).trace = (A * (B * B)).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [Matrix.add_mul, Matrix.trace_add, h, Matrix.mul_assoc, Matrix.mul_sub,
    Matrix.mul_one, Matrix.trace_sub]
  abel

end TruthMines.Results.ReverseMagic.CleanCompression
