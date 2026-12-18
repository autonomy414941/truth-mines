module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TruthMines.Core.InformationTheory.BinaryAdder

/-!
# Frobenius estimates for real square matrices
-/

@[expose] public section

noncomputable section

namespace TruthMines.BinarySidon

open Finset Function Real
open scoped Classical

open Matrix

variable {ι : Type} [Fintype ι]

abbrev Mat (ι : Type) := Matrix ι ι ℝ
abbrev Word := Core.InformationTheory.BinaryAdder.Word
abbrev Cube (n : ℕ) := Mat (Word n)

def pair (A B : Mat ι) : ℝ := (Aᵀ * B).trace

def mass (A : Mat ι) : ℝ := pair A A

theorem pair_eq (A B : Mat ι) : pair A B = ∑ i, ∑ j, A i j * B i j := by
  rw [pair, trace, sum_comm]
  simp [mul_apply]

theorem mass_eq (A : Mat ι) : mass A = ∑ i, ∑ j, A i j ^ 2 := by
  simp only [mass, pair_eq, sq]

theorem mass_nonneg (A : Mat ι) : 0 ≤ mass A := by
  rw [mass_eq]
  exact sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _

theorem mass_zero {A : Mat ι} : mass A = 0 ↔ A = 0 := by
  rw [mass, pair, ← conjTranspose_eq_transpose_of_trivial, trace_conjTranspose_mul_self_eq_zero_iff]

theorem pair_comm (A B : Mat ι) : pair A B = pair B A := by
  simp only [pair_eq, mul_comm]

theorem mass_transpose (A : Mat ι) : mass Aᵀ = mass A := by
  rw [mass, pair, transpose_transpose, trace_mul_comm]
  rfl

theorem pair_add (A B C : Mat ι) : pair (A + B) C = pair A C + pair B C := by
  simp [pair, add_mul]

theorem pair_sub (A B C : Mat ι) : pair (A - B) C = pair A C - pair B C := by
  simp [pair, sub_mul]

theorem pair_smul (t : ℝ) (A B : Mat ι) : pair (t • A) B = t * pair A B := by
  simp [pair]

theorem pair_add_right (A B C : Mat ι) : pair A (B + C) = pair A B + pair A C := by
  simp [pair, mul_add]

theorem pair_smul_right (t : ℝ) (A B : Mat ι) : pair A (t • B) = t * pair A B := by
  simp [pair]

theorem mass_smul (t : ℝ) (A : Mat ι) : mass (t • A) = t ^ 2 * mass A := by
  rw [mass, pair_smul, pair_smul_right, mass, sq, mul_assoc]

theorem mass_add (A B : Mat ι) : mass (A + B) = mass A + 2 * pair A B + mass B := by
  rw [mass, pair_add, pair_add_right, pair_add_right, pair_comm B A]
  unfold mass
  ring

theorem mass_sub (A B : Mat ι) : mass (A - B) = mass A - 2 * pair A B + mass B := by
  simp only [mass_eq, pair_eq, Matrix.sub_apply, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

theorem mass_add_le (A B : Mat ι) : mass (A+B) ≤ 2 * (mass A + mass B) := by
  rw [mass_add]
  linarith [mass_nonneg (A-B), mass_sub A B]

theorem pair_sq (A B : Mat ι) : pair A B ^ 2 ≤ mass A * mass B := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun z : ι × ι ↦ A z.1 z.2)
    (fun z : ι × ι ↦ B z.1 z.2)
  simpa only [pair_eq, mass_eq, Fintype.sum_prod_type] using h

omit [Fintype ι] in
theorem transpose_of_psd {A : Mat ι} (h : A.PosSemidef) : Aᵀ = A := by
  rw [← conjTranspose_eq_transpose_of_trivial, h.1.eq]

theorem sandwich_psd {A : Mat ι} (h : A.PosSemidef) (B : Mat ι) :
    (B * A * Bᵀ).PosSemidef := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact h.mul_mul_conjTranspose_same _

end TruthMines.BinarySidon
