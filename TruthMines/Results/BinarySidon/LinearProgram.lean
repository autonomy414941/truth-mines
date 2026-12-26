module

public import TruthMines.Results.BinarySidon.Witness
public import TruthMines.Results.BinarySidon.Average

/-!
# A positive distance certificate with controlled positive part
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.BinarySidon

open Finset Function Real
open scoped Classical

open Matrix

variable {n : ℕ} {X : Cube n} {ρ : ℝ}

def kernel (X : Cube n) (z : Word n) : ℝ := displacement (X ⊙ X) z

def slope (z : Word n) : ℝ := 0.29889396 * n - 2 * (wt z : ℝ)

def form (X : Cube n) (ρ : ℝ) : Cube n :=
  ((tilt X - ρ • X) ⊙ X) + (ρ - 0.70110604 * n) • (X ⊙ X)

theorem kernel_nonneg (X : Cube n) (z : Word n) : 0 ≤ kernel X z :=
  sum_nonneg fun _ _ ↦ mul_self_nonneg _

theorem Witness.kernel_sum (hw : Witness X ρ) : ∑ z, kernel X z = 1 := by
  unfold kernel
  rw [sum_displacement]
  exact (pair_eq X X).symm.trans hw.unit

theorem Witness.kernel_bound (hw : Witness X ρ) : kernel X (origin n) ≤ diagBound n := by
  have he (x : Word n) : shift x (origin n) = x := by funext i; simp [origin, shift]
  simpa only [kernel, displacement, he, hadamard_apply, sq] using
    (show (∑ x, X x x ^ 2) ≤ diagBound n from hw.bound)

theorem Witness.form_psd (hw : Witness X ρ) : (form X ρ).PosSemidef := by
  apply (hw.positive.hadamard hw.psd).add
  exact (hw.psd.hadamard hw.psd).smul (by linarith [hw.high, Nat.cast_nonneg (α := ℝ) n])

theorem Witness.form_total (hw : Witness X ρ) :
    0.00000002 * n ≤ ∑ z, displacement (form X ρ) z := by
  have he : ∑ x, ∑ y, (X ⊙ X) x y = 1 := (sum_displacement _).symm.trans hw.kernel_sum
  have ht := psd_sum (hw.positive.hadamard hw.psd)
  rw [sum_displacement]
  simp only [form, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, sum_add_distrib,
    ← mul_sum, he, mul_one]
  linarith [hw.high]

theorem weighted (X : Cube n) (ρ : ℝ) (z : Word n) :
    displacement (form X ρ) z = slope z * kernel X z := by
  have he (x : Word n) : shift x (shift x z) = z := (translate x).left_inv z
  rw [displacement, kernel, displacement, Finset.mul_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  simp only [form, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    hadamard_apply, tilt_apply, corr_eq, he, slope]
  ring

theorem Witness.lower (hw : Witness X ρ) (C : Finset (Word n)) :
    (C.card : ℝ)^2 * (0.00000002 * n) ≤
      (2:ℝ)^n * ∑ z, (pairsAt C z).card * (slope z * kernel X z) := by
  have h := center_bound C _ (displacement_psd hw.form_psd)
  rw [pair_count] at h
  simp only [weighted] at h
  have hl := hw.form_total
  simp only [weighted] at hl
  exact (mul_le_mul_of_nonneg_left hl (sq_nonneg _)).trans h

end TruthMines.Results.BinarySidon
