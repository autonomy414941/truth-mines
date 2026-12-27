module
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Combining a positive low sector and a Hilbert-Schmidt remainder

The cubic trace of the sum has the same expansion as the third moment
of the sum of the eigenvalues coupled by squared basis overlaps.
This file takes the nonnegative weights and their two marginals as input.

Adapted to this namespace from w-7d21 at fork 702c1e770, SpectralMixture.lean.
-/

@[expose] public section
namespace TruthMines.Core.MeasureTheory.GaugeTheory.SpectralMixture
open Finset
noncomputable section

def price (l R : ℝ) := 1+9*l/(4*R)
def rate (l R : ℝ) := R+3*l+3*l^2/R

theorem pointwise (l R a b : ℝ) (hr : 0 < R)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : a ≤ l) (hu : b ≤ R) :
    (a+b)^3 ≤ price l R*a^3 + rate l R*b^2 := by
  have hp : 0 ≤ l := ha.trans hl
  have h1 := mul_le_mul_of_nonneg_right hl (sq_nonneg b)
  have h2 := mul_le_mul_of_nonneg_left h1 hr.le
  unfold price rate
  field_simp
  rcases le_total (R*b) (3*l^2) with h|h
  · linarith only [sq_nonneg (3*a^2 - 2*R*b), h2,
      mul_le_mul_of_nonneg_right hl (pow_nonneg ha 3),
      mul_le_mul_of_nonneg_right h (sq_nonneg b)]
  · have e := mul_nonneg hb (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr h))
    linarith only [e, h2, mul_nonneg hp (pow_nonneg ha 3),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hl 2) (mul_nonneg hr.le hb)]

variable {I J : Type*} [Fintype I] [Fintype J]

theorem marginals (w : I → J → ℝ) (r : I → ℝ) (s : J → ℝ)
    (hi : ∀ i, ∑ j, w i j = 1) (hj : ∀ j, ∑ i, w i j = 1) :
    (∑ i, ∑ j, w i j * (r i + s j)) = (∑ i, r i) + ∑ j, s j := by
  simp only [mul_add, sum_add_distrib]
  congr 1
  · simp_rw [← sum_mul, hi, one_mul]
  · rw [sum_comm]
    simp_rw [← sum_mul, hj, one_mul]

theorem cubic (w : I → J → ℝ) (a : I → ℝ) (b : J → ℝ)
    (hw : ∀ i j, 0 ≤ w i j)
    (hi : ∀ i, ∑ j, w i j = 1) (hj : ∀ j, ∑ i, w i j = 1)
    (l R s : ℝ) (hr : 0 < R) (hl : 0 ≤ l)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ l)
    (hb : ∀ j, 0 ≤ b j ∧ b j ≤ R)
    (hs : (∑ i, (a i)^3) ≤ s^3)
    (ht : (∑ j, (b j)^2) ≤ R^2) :
    (∑ i, ∑ j, w i j * (a i + b j)^3) ≤
      price l R*s^3 + R^3 + 3*l*R^2 + 3*l^2*R := by
  calc
    _ ≤ ∑ i, ∑ j, w i j * (price l R*(a i)^3 + rate l R*(b j)^2) := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hw i j)
      exact pointwise l R _ _ hr (ha i).1 (hb j).1 (ha i).2 (hb j).2
    _ = price l R * (∑ i, (a i)^3) + rate l R * (∑ j, (b j)^2) := by
      rw [marginals w (fun i => price l R*(a i)^3) (fun j => rate l R*(b j)^2) hi hj,
        mul_sum, mul_sum]
    _ ≤ price l R*s^3 + rate l R*R^2 :=
      add_le_add (mul_le_mul_of_nonneg_left hs (by unfold price; positivity))
        (mul_le_mul_of_nonneg_left ht (by unfold rate; positivity))
    _ = _ := by unfold rate; field_simp; ring


open Matrix
section Matrices
variable [DecidableEq I] [DecidableEq J]

def rotated (U : Matrix I J ℝ) (b : J → ℝ) := U * diagonal b * Uᵀ

omit [DecidableEq I] in
theorem rotated_mul (U : Matrix I J ℝ) (hu : Uᵀ * U = 1) (b c : J → ℝ) :
    rotated U b * rotated U c = rotated U (fun j => b j*c j) := by
  unfold rotated
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ Uᵀ U, hu]
  simp [Matrix.mul_assoc]

omit [DecidableEq I] in
theorem rotated_trace (U : Matrix I J ℝ) (hu : Uᵀ * U = 1) (b : J → ℝ) :
    trace (rotated U b) = ∑ j, b j := by
  unfold rotated
  rw [trace_mul_comm, ← Matrix.mul_assoc, hu, one_mul, trace_diagonal]

theorem mixed (U : Matrix I J ℝ) (a : I → ℝ) (b : J → ℝ) :
    trace (diagonal a * rotated U b) = ∑ i, ∑ j, (U i j)^2 * (a i*b j) := by
  unfold rotated
  simp only [trace, diag_apply, diagonal_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply, mul_sum]
  simp only [mul_diagonal, transpose_apply]
  exact sum_congr rfl fun j _ => by ring

omit [DecidableEq J] in
theorem trace_sum (A B : Matrix I I ℝ) :
    trace ((A+B)^3) = trace (A^3) + 3*trace (A^2 * B)
      + 3*trace (A * B^2) + trace (B^3) := by
  have a := trace_mul_cycle A A B
  have b := trace_mul_cycle A B A
  have c := trace_mul_cycle B B A
  have d := trace_mul_cycle B A B
  simp only [show (3 : ℕ) = 2+1 from rfl, pow_succ, pow_zero, one_mul,
    Matrix.add_mul, Matrix.mul_add, trace_add]
  rw [← Matrix.mul_assoc A B B]
  linarith only [a,b,c,d]

theorem spectral (U : Matrix I J ℝ) (hu : Uᵀ * U = 1) (hv : U * Uᵀ = 1)
    (a : I → ℝ) (b : J → ℝ) :
    trace ((diagonal a + rotated U b)^3) =
      ∑ i, ∑ j, (U i j)^2 * (a i + b j)^3 := by
  let w := fun i j => (U i j)^2
  have hi : ∀ i, ∑ j, w i j = 1 := by
    intro i
    have e := congrFun (congrFun hv i) i
    simpa [Matrix.mul_apply, w, sq] using e
  have hj : ∀ j, ∑ i, w i j = 1 := by
    intro j
    have e := congrFun (congrFun hu j) j
    simpa [Matrix.mul_apply, w, sq] using e
  have dm : (diagonal a)^2 = diagonal (fun i => a i*a i) := by
    simp [sq]
  have dn : (diagonal a)^3 = diagonal (fun i => a i^3) := by
    simp [pow_succ]
  have cm : (rotated U b)^2 = rotated U (fun j => b j*b j) :=
    (sq _).trans (rotated_mul U hu b b)
  have cn : (rotated U b)^3 = rotated U (fun j => b j^3) := by
    rw [show (3 : ℕ) = 2+1 by rfl, pow_succ, cm, rotated_mul U hu]
    simp [pow_succ]
  rw [trace_sum, dm, dn, cm, cn, rotated_trace U hu, trace_diagonal, mixed, mixed]
  rw [show ((∑ i, a i^3) + 3*(∑ i, ∑ j, (U i j)^2 * (a i*a i*b j)) +
      3*(∑ i, ∑ j, (U i j)^2 * (a i*(b j*b j))) + ∑ j, b j^3) =
      ((∑ i, a i^3) + ∑ j, b j^3) + 3*(∑ i, ∑ j, (U i j)^2 * (a i*a i*b j)) +
      3*(∑ i, ∑ j, (U i j)^2 * (a i*(b j*b j))) by ring]
  rw [← marginals w (fun i => a i ^ 3) (fun j => b j ^ 3) hi hj]
  simp only [mul_sum, ← sum_add_distrib, w]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- Cubic estimate in an orthogonal eigenbasis of the low part. -/
theorem trace_bound (U : Matrix I J ℝ) (hu : Uᵀ * U = 1) (hv : U * Uᵀ = 1)
    (a : I → ℝ) (b : J → ℝ)
    (l R s : ℝ) (hr : 0 < R) (hl : 0 ≤ l)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ l)
    (hb : ∀ j, 0 ≤ b j)
    (hs : (∑ i, (a i)^3) ≤ s^3)
    (ht : (∑ j, (b j)^2) ≤ R^2) :
    trace ((diagonal a + rotated U b)^3) ≤
      price l R*s^3 + R^3 + 3*l*R^2 + 3*l^2*R := by
  rw [spectral U hu hv]
  refine cubic (fun i j => U i j^2) a b (fun _ _ => sq_nonneg _) ?_ ?_
    l R s hr hl ha ?_ hs ht
  · intro i
    simpa [Matrix.mul_apply, sq] using congrFun (congrFun hv i) i
  · intro j
    simpa [Matrix.mul_apply, sq] using congrFun (congrFun hu j) j
  · intro j
    have h : b j ^ 2 ≤ ∑ k, b k ^ 2 :=
      single_le_sum (f := fun k => b k ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j)
    exact ⟨hb j, by nlinarith only [h.trans ht, hr]⟩

end Matrices
end
end TruthMines.Core.MeasureTheory.GaugeTheory.SpectralMixture
