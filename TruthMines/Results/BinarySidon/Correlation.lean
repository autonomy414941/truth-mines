module

public import TruthMines.Results.BinarySidon.Invariant

/-!
# The positivity-preserving Hamming correlation multiplier
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.BinarySidon

open Finset Function Real
open scoped Classical

open Matrix

variable {n : ℕ}

def bitSign (b : Bool) : ℝ := if b then -1 else 1

def corr (x y : Word n) : ℝ := ∑ i, bitSign (x i) * bitSign (y i)

def shift (x y : Word n) : Word n := fun i ↦ x i ^^ y i

def wt (x : Word n) : ℕ := ∑ i, (x i).toNat

theorem corr_eq (x y : Word n) : corr x y = n - 2 * (wt (shift x y) : ℝ) := by
  have he (a b : Bool) : bitSign a * bitSign b = 1 - 2 * ((a ^^ b).toNat : ℝ) := by
    cases a <;> cases b <;> norm_num [bitSign]
  simp [corr, wt, shift, he, sum_sub_distrib, ← mul_sum]

theorem corr_bound (x y : Word n) : |corr x y| ≤ n := by
  have he (a b : Bool) : |bitSign a * bitSign b| = 1 := by
    cases a <;> cases b <;> norm_num [bitSign]
  exact (abs_sum_le_sum_abs _ _).trans_eq (by simp [he])

theorem corr_cons (a b : Bool) (x y : Word n) :
    corr (Fin.cons a x) (Fin.cons b y) = bitSign a * bitSign b + corr x y := by
  simp [corr, Fin.sum_univ_succ]

def tilt (A : Cube n) : Cube n := Matrix.of fun x y ↦ corr x y * A x y

theorem tilt_apply (A : Cube n) (x y : Word n) : tilt A x y = corr x y * A x y := rfl

theorem tilt_add (A B : Cube n) : tilt (A+B) = tilt A + tilt B := by
  ext i j
  simp only [tilt_apply, Matrix.add_apply, mul_add]

theorem tilt_smul (t : ℝ) (A : Cube n) : tilt (t • A) = t • tilt A := by
  ext i j
  simp only [tilt_apply, Matrix.smul_apply, smul_eq_mul, mul_left_comm]

theorem tilt_pair (A B : Cube n) : pair A (tilt B) = pair B (tilt A) := by
  simp only [pair_eq, tilt_apply]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

theorem tilt_bound (A : Cube n) : mass (tilt A) ≤ (n:ℝ)^2 * mass A := by
  simp only [mass_eq, tilt_apply, mul_sum, mul_pow]
  exact sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_right
    (by simpa using pow_le_pow_left₀ (abs_nonneg _) (corr_bound x y) 2) (sq_nonneg _)

theorem Fixed.tilted {A : Cube n} (ha : Fixed A) : Fixed (tilt A) := by
  apply fixed_of
  intro σ x y
  have he : corr (shuffle σ x) (shuffle σ y) = corr x y :=
    Equiv.sum_comp σ (fun i ↦ bitSign (x i) * bitSign (y i))
  rw [tilt_apply, tilt_apply, he, ha.eq]

theorem tilt_psd {A : Cube n} (ha : A.PosSemidef) : (tilt A).PosSemidef := by
  let D (i : Fin n) : Cube n := diagonal fun x ↦ bitSign (x i)
  have he : tilt A = ∑ i, D i * A * (D i)ᵀ := by
    ext x y
    simp only [tilt_apply, corr, sum_mul, Matrix.sum_apply, D, diagonal_transpose,
      Matrix.mul_diagonal, Matrix.diagonal_mul]
    exact sum_congr rfl fun i _ ↦ by ring
  rw [he]
  exact posSemidef_sum _ fun i _ ↦ sandwich_psd ha _

theorem tilt_diagonal (d : Word n → ℝ) (A : Cube n) :
    tilt (diagonal d * A) = diagonal d * tilt A := by
  ext x y
  simp only [tilt_apply, diagonal_mul, mul_left_comm]

end TruthMines.Results.BinarySidon
