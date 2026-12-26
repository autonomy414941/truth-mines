module

public import TruthMines.Results.BinarySidon.Compression

/-!
# Tensor products of binary matrices and their Hamming correlation
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.BinarySidon

open Finset Function Real
open scoped Classical

open Matrix

def tensor (n : ℕ) (B : Mat Bool) : Cube n :=
  Matrix.of fun x y ↦ ∏ i, B (x i) (y i)

def product (v : Bool → ℝ) {n : ℕ} (x : Word n) : ℝ := ∏ i, v (x i)

variable {n : ℕ}

theorem product_cons (v : Bool → ℝ) (a : Bool) (x : Word n) :
    product v (Fin.cons a x) = v a * product v x := by
  simp [product, Fin.prod_univ_succ]

theorem fixed_tensor (n : ℕ) (B : Mat Bool) : Fixed (tensor n B) :=
  fixed_of fun σ x y ↦ Equiv.prod_comp σ (fun i ↦ B (x i) (y i))

theorem tensor_mul (n : ℕ) (B C : Mat Bool) :
    tensor n (B * C) = tensor n B * tensor n C := by
  ext x y
  simp only [tensor, of_apply, mul_apply]
  simpa only [prod_mul_distrib] using Fintype.prod_sum
    (fun (i : Fin n) (b : Bool) ↦ B (x i) b * C b (y i))

theorem tensor_transpose (n : ℕ) (B : Mat Bool) :
    tensor n Bᵀ = (tensor n B)ᵀ := rfl

theorem tensor_diagonal (n : ℕ) (d : Bool → ℝ) :
    tensor n (diagonal d) = diagonal (fun x ↦ product d x) := by
  ext x y
  by_cases h : x = y
  · subst y
    simp [tensor, product]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [diagonal_apply_ne _ h]
    exact prod_eq_zero (mem_univ i) (diagonal_apply_ne d hi)

theorem tensor_one (n : ℕ) : tensor n 1 = 1 := by
  have he : (1 : Mat Bool) = diagonal (fun _ ↦ 1) := by simp
  rw [he, tensor_diagonal]
  simp [product]

theorem tensor_orthogonal {U : Mat Bool} (hu : Uᵀ * U = 1) (n : ℕ) :
    (tensor n U)ᵀ * tensor n U = 1 := by
  rw [← tensor_transpose, ← tensor_mul, hu, tensor_one]

theorem tensor_trace (n : ℕ) (B : Mat Bool) : (tensor n B).trace = B.trace ^ n := by
  have h := Fintype.prod_sum (fun (_ : Fin n) (b : Bool) ↦ B b b)
  simpa [trace, tensor] using h.symm

theorem tensor_mass {B : Mat Bool} (hb : mass B = 1) (n : ℕ) : mass (tensor n B) = 1 := by
  rw [mass, pair, ← tensor_transpose, ← tensor_mul, tensor_trace]
  change mass B ^ n = 1
  rw [hb, one_pow]

def contrast (B : Mat Bool) : ℝ :=
  ∑ a, ∑ b, bitSign a * bitSign b * B a b ^ 2

theorem tilt_formula (A : Cube n) :
    pair A (tilt A) = ∑ x, ∑ y, corr x y * A x y ^ 2 := by
  simp only [pair_eq, tilt_apply]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

theorem sum_two_cons (f : Word (n+1) → Word (n+1) → ℝ) :
    ∑ x, ∑ y, f x y = ∑ a : Bool, ∑ b : Bool, ∑ x : Word n, ∑ y : Word n,
      f (Fin.cons a x) (Fin.cons b y) := by
  rw [Core.InformationTheory.BinaryAdder.sum_cons]
  refine sum_congr rfl fun a _ ↦ ?_
  simp_rw [Core.InformationTheory.BinaryAdder.sum_cons (n := n) (f := f _)]
  rw [sum_comm]

theorem tensor_tilt {B : Mat Bool} (hb : mass B = 1) (n : ℕ) :
    pair (tensor n B) (tilt (tensor n B)) = n * contrast B := by
  induction n with
  | zero => simp [tilt_formula, corr]
  | succ n ih =>
    let A := tensor n B
    have hc (a b : Bool) (x y : Word n) :
        tensor (n+1) B (Fin.cons a x) (Fin.cons b y) = B a b * A x y := by
      simp [A, tensor, Fin.prod_univ_succ]
    have h (a b : Bool) :
        ∑ x : Word n, ∑ y : Word n, corr (Fin.cons a x) (Fin.cons b y) *
          tensor (n+1) B (Fin.cons a x) (Fin.cons b y) ^ 2 =
        bitSign a * bitSign b * B a b ^ 2 * mass A + B a b ^ 2 * pair A (tilt A) := by
      simp only [corr_cons, hc, mass_eq, tilt_formula, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
    rw [tilt_formula, sum_two_cons]
    simp only [h, sum_add_distrib, ← sum_mul]
    rw [← mass_eq B]
    change contrast B * mass A + mass B * pair A (tilt A) = _
    rw [show mass A = 1 from tensor_mass hb n, hb, ih, Nat.cast_add, Nat.cast_one]
    ring

end TruthMines.Results.BinarySidon
