module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul

/-!
# Coordinatewise mode tensors on rectangles

The dependent-index matrix tensor combines the vertex and edge path
eigenbases, which have different local sizes in the distinguished
orientation of a one-form.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open Matrix
open scoped Matrix BigOperators

/-- The matrix tensor of coordinate operators, on a finite dependent product. -/
def rectangleTensor {ι R : Type*} [Fintype ι] [CommMonoid R]
    {s t : ι → Type*} (A : ∀ i, Matrix (s i) (t i) R) :
    Matrix (∀ i, s i) (∀ i, t i) R :=
  fun x y => ∏ i, A i (x i) (y i)

theorem rectangleTensor_mul {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    {s t u : ι → Type*} [∀ i, Fintype (t i)]
    (A : ∀ i, Matrix (s i) (t i) R) (B : ∀ i, Matrix (t i) (u i) R) :
    rectangleTensor A * rectangleTensor B = rectangleTensor (fun i => A i * B i) := by
  classical
  ext x y
  simp only [Matrix.mul_apply, rectangleTensor, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i z => A i (x i) z * B i z (y i))).symm

theorem rectangleTensor_diagonal {ι R : Type*} [Fintype ι] [CommMonoidWithZero R]
    {s : ι → Type*} [∀ i, DecidableEq (s i)] [DecidableEq (∀ i, s i)]
    (d : ∀ i, s i → R) :
    rectangleTensor (fun i => Matrix.diagonal (d i)) =
      Matrix.diagonal (fun x => ∏ i, d i (x i)) := by
  classical
  ext x y
  by_cases h : x = y
  · subst y
    simp [rectangleTensor]
  · have hx : ∃ i, x i ≠ y i := by
      by_contra! hn
      exact h (funext hn)
    obtain ⟨i, hi⟩ := hx
    rw [Matrix.diagonal_apply_ne _ h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.diagonal_apply_ne _ hi)

/-- Coordinate mode decompositions tensor to an intertwining for a sum
of finite product operators, including a sum of single-coordinate Laplacians. -/
theorem rectangleModes_intertwine_sum {ι τ R : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ]
    [CommSemiring R] {s t : ι → Type*} [∀ i, Fintype (s i)] [∀ i, Fintype (t i)]
    [∀ i, DecidableEq (t i)] [DecidableEq (∀ i, t i)]
    (M : τ → ∀ i, Matrix (s i) (s i) R)
    (P : ∀ i, Matrix (s i) (t i) R)
    (d : τ → ∀ i, t i → R)
    (h : ∀ j i, M j i * P i = P i * Matrix.diagonal (d j i)) :
    (∑ j, rectangleTensor (M j)) * rectangleTensor P =
      rectangleTensor P * Matrix.diagonal (fun x => ∑ j, ∏ i, d j i (x i)) := by
  classical
  have hdiag :
      (∑ j, Matrix.diagonal (fun x : ∀ i, t i => ∏ i, d j i (x i))) =
        Matrix.diagonal (fun x => ∑ j, ∏ i, d j i (x i)) := by
    ext x y
    by_cases hxy : x = y
    · subst y
      simp [Matrix.sum_apply]
    · simp [Matrix.sum_apply, Matrix.diagonal_apply_ne _ hxy]
  calc
    _ = ∑ j, rectangleTensor (M j) * rectangleTensor P := Matrix.sum_mul _ _ _
    _ = ∑ j, rectangleTensor P *
        Matrix.diagonal (fun x : ∀ i, t i => ∏ i, d j i (x i)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [rectangleTensor_mul]
      simp_rw [h j]
      rw [← rectangleTensor_mul, rectangleTensor_diagonal]
    _ = _ := by rw [← Matrix.mul_sum, hdiag]

end TruthMines.Core.MeasureTheory.GaugeTheory
