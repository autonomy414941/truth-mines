module
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Joint estimates on square and rectangle features

The two families of centered observables may be dependent. A bound on
the Frobenius norm of their cross covariance controls both mixed cubic
traces. The second result estimates a cross covariance by the variance
comparison with the plane law, for arbitrary symmetric bilinear forms.
-/

@[expose] public section
namespace RectangleGram
open Matrix Finset
noncomputable section

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

def cap (A : Matrix J J ℝ) (L : ℝ) : Prop :=
  ∀ v : J → ℝ, dotProduct v (A.mulVec v) ≤ L * dotProduct v v

def mass (U : Matrix J K ℝ) := ∑ j, ∑ k, (U j k)^2

theorem mass_transpose (U : Matrix J K ℝ) : mass Uᵀ = mass U := by
  unfold mass
  rw [sum_comm]
  rfl

theorem compress (A : Matrix J J ℝ) (U : Matrix J K ℝ) (L : ℝ)
    (h : cap A L) : trace (Uᵀ * (A * U)) ≤ L * mass U := by
  unfold mass trace
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun k _ => ?_
  simpa only [diag_apply, Matrix.mul_apply, transpose_apply, mulVec, dotProduct,
    sq] using h (fun j => U j k)

theorem mixed [DecidableEq I] (P : Matrix I J ℝ) (Q : Matrix I K ℝ) (L : ℝ)
    (h : cap (Pᵀ * P) L) :
    trace ((P * Pᵀ)^2 * (Q * Qᵀ)) ≤ L * mass (Pᵀ * Q) := by
  have b := compress _ (Pᵀ * Q) _ h
  rw [sq, ← Matrix.mul_assoc, trace_mul_comm]
  simpa only [transpose_mul, transpose_transpose, Matrix.mul_assoc] using b

theorem both [DecidableEq I] (P : Matrix I J ℝ) (Q : Matrix I K ℝ)
    (L R : ℝ) (h : cap (Pᵀ * P) L) (g : cap (Qᵀ * Q) R) :
    trace ((P * Pᵀ + Q * Qᵀ)^3) ≤
      trace ((P * Pᵀ)^3) + trace ((Q * Qᵀ)^3) + 3*(L+R)*mass (Pᵀ * Q) := by
  have hi := mixed P Q L h
  have hj := mixed Q P R g
  rw [show Qᵀ * P = (Pᵀ * Q)ᵀ by simp, mass_transpose, trace_mul_comm] at hj
  let A := P * Pᵀ
  let B := Q * Qᵀ
  have e : trace ((A+B)^3) = trace (A^3) + 3*trace (A^2 * B)
        + 3*trace (A * B^2) + trace (B^3) := by
    have a := trace_mul_cycle A A B
    have b := trace_mul_cycle A B A
    have c := trace_mul_cycle B B A
    have d := trace_mul_cycle B A B
    simp only [show (3 : ℕ) = 2+1 from rfl, pow_succ, pow_zero, one_mul,
      Matrix.add_mul, Matrix.mul_add, trace_add]
    rw [← Matrix.mul_assoc A B B]
    linarith only [a,b,c,d]
  dsimp [A,B] at e
  linarith only [e, hi, hj]

section Forms

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem polarized (A B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (T : ℝ)
    (ha : ∀ x y, A x y = A y x) (hb : ∀ x y, B x y = B y x)
    (h : ∀ z, 0 ≤ A z z ∧ A z z ≤ T * B z z) (x y : V) :
    4 * A x y ≤ T * (B x x + B y y + 2*B x y) := by
  have p := (h (x+y)).2
  have q := (h (x-y)).1
  simp only [map_add, LinearMap.add_apply, map_sub, LinearMap.sub_apply,
    ha y x, hb y x] at p q
  linarith only [p,q]

theorem cross (A B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (T r s d : ℝ)
    (ht : 0 ≤ T) (hr : 0 < r) (hs : 0 < s)
    (ha : ∀ x y, A x y = A y x) (hb : ∀ x y, B x y = B y x)
    (h : ∀ z, 0 ≤ A z z ∧ A z z ≤ T * B z z)
    (x y : V) (hx : B x x ≤ r^2) (hy : B y y ≤ s^2) (hz : |B x y| ≤ d) :
    |A x y| ≤ T * (r*s+d) / 2 := by
  have upper (u : V) (hu : B u u ≤ s^2) (hxu : B x u ≤ d) :
      A x u ≤ T * (r*s+d) / 2 := by
    have p := polarized A B T ha hb h (s • x) (r • u)
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at p
    apply le_of_mul_le_mul_left _ (mul_pos hr hs)
    linarith only [p, mul_le_mul_of_nonneg_left hx (mul_nonneg ht (sq_nonneg s)),
      mul_le_mul_of_nonneg_left hu (mul_nonneg ht (sq_nonneg r)),
      mul_le_mul_of_nonneg_left hxu (mul_nonneg ht (mul_pos hr hs).le)]
  refine abs_le.mpr ⟨?_, upper y hy (abs_le.mp hz).2⟩
  have b := upper (-y) (by simpa using hy)
    (by rw [map_neg]; exact neg_le.mpr (abs_le.mp hz).1)
  rw [map_neg] at b
  exact neg_le.mp b

end Forms
end
end RectangleGram

