module

public import TruthMines.Results.BinarySidon.Difference

/-!
# Translation averaging a positive semidefinite matrix on the binary cube
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.BinarySidon

open Finset Function Real
open scoped Classical

open Matrix

variable {n : ℕ}

def displacement (H : Cube n) (z : Word n) : ℝ := ∑ x, H x (shift x z)

def translate (x : Word n) : Equiv.Perm (Word n) where
  toFun := shift x
  invFun := shift x
  left_inv y := by funext i; simp [shift]
  right_inv y := by funext i; simp [shift]

theorem shift_comm (x y : Word n) : shift x y = shift y x :=
  funext fun _ ↦ Bool.xor_comm _ _

theorem sum_displacement (H : Cube n) :
    ∑ z, displacement H z = ∑ x, ∑ y, H x y := by
  unfold displacement
  rw [sum_comm]
  exact sum_congr rfl fun x _ ↦ Equiv.sum_comp (translate x) (H x)

theorem displacement_psd {H : Cube n} (hp : H.PosSemidef) :
    (Matrix.of fun x y ↦ displacement H (shift x y)).PosSemidef := by
  have he : (Matrix.of fun x y ↦ displacement H (shift x y)) =
      ∑ u : Word n, H.submatrix (shift u) (shift u) := by
    ext x y
    rw [of_apply, displacement, Matrix.sum_apply, ← Equiv.sum_comp (translate x)]
    refine sum_congr rfl fun u _ ↦ ?_
    have h : shift (shift u x) (shift x y) = shift u y := by
      funext i
      simp only [shift]
      cases u i <;> cases x i <;> cases y i <;> rfl
    change H (shift x u) (shift (shift x u) _) = H _ _
    rw [shift_comm x u, h]
  rw [he]
  exact posSemidef_sum _ fun u _ ↦ hp.submatrix _

theorem psd_sum {H : Cube n} (hp : H.PosSemidef) : 0 ≤ ∑ x, ∑ y, H x y := by
  simpa [dotProduct, mulVec] using hp.dotProduct_mulVec_nonneg (fun _ ↦ 1)

private theorem weighted_sum (C : Finset (Word n)) (f : Word n → ℝ) :
    ∑ x, ((if x ∈ C then (2:ℝ)^n else 0) - C.card) * f x =
      (2:ℝ)^n * ∑ x ∈ C, f x - C.card * ∑ x, f x := by
  simp [sub_mul, ite_mul, sum_ite_mem, sum_sub_distrib, ← mul_sum]

/-- Test the translation-invariant form against the centered indicator
of C. We keep the factor 2ⁿ on the right to avoid normalization. -/
theorem center_bound (C : Finset (Word n)) (f : Word n → ℝ)
    (hp : (Matrix.of fun x y ↦ f (shift x y)).PosSemidef) :
    (C.card : ℝ)^2 * ∑ z, f z ≤ (2:ℝ)^n * ∑ x ∈ C, ∑ y ∈ C, f (shift x y) := by
  let v (x : Word n) : ℝ := (if x ∈ C then (2:ℝ)^n else 0) - C.card
  let g (x : Word n) := ∑ y ∈ C, f (shift x y)
  let t := ∑ z, f z
  have h1 (x : Word n) : ∑ y, f (shift x y) * v y = (2:ℝ)^n * g x - C.card * t := by
    have e : ∑ y, f (shift x y) = t := Equiv.sum_comp (translate x) f
    simp_rw [mul_comm _ (v _)]
    rw [show (∑ y, v y * f (shift x y)) = _ from weighted_sum C (fun y ↦ f (shift x y)), e]
  have h2 : ∑ x, g x = C.card * t := by
    unfold g
    rw [sum_comm]
    have he (y : Word n) : ∑ x, f (shift x y) = t := by
      simp_rw [shift_comm _ y]
      exact Equiv.sum_comp (translate y) f
    simp [he]
  have h := hp.dotProduct_mulVec_nonneg v
  have hv : ∑ x, v x = 0 := by
    simp [v, sum_sub_distrib, sum_ite_mem, mul_comm]
  change 0 ≤ ∑ x, star (v x) * ∑ y, f (shift x y) * v y at h
  simp only [star_trivial, h1, mul_sub, sum_sub_distrib, ← sum_mul, hv, zero_mul,
    sub_zero, mul_left_comm (v _) ((2:ℝ)^n), ← mul_sum] at h
  have h' := nonneg_of_mul_nonneg_right h (by positivity : 0 < (2:ℝ)^n)
  change 0 ≤ ∑ x, ((if x ∈ C then (2:ℝ)^n else 0) - C.card) * g x at h'
  rw [weighted_sum, h2, ← mul_assoc, ← sq, sub_nonneg] at h'
  exact h'

end TruthMines.Results.BinarySidon
