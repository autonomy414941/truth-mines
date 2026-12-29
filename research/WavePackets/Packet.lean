import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Real algebra used in the packet argument. This file does not prove any
integral formula or estimates for a vacuum metric. -/
namespace WavePackets
open Finset

/-- The capped radial contribution has coefficient in [0,1]. -/
theorem escape {b d t : ℝ} (h : 2 + |d| < b) (lo : 0 ≤ t) (hi : t ≤ 1) :
    2 < b + t * d := by
  have h1 := mul_le_mul_of_nonneg_left (neg_le_abs d) lo
  have h2 := mul_le_mul_of_nonneg_right hi (abs_nonneg d)
  linarith

/-- Weight comparison for high frequencies that nearly cancel. -/
theorem twoLarge {a b w D : ℝ} (hd : D ≤ 2)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : w ≤ D*a) (k : w ≤ D*b) :
    w ≤ a+b := by
  have u := mul_le_mul_of_nonneg_right hd ha
  have v := mul_le_mul_of_nonneg_right hd hb
  linarith

/-- The center integral first completes this scalar square in each
coordinate. The index type includes the target center. -/
theorem center {ι : Type*} [Fintype ι] (m y : ι → ℝ) (a z : ℝ)
    (h : (∑ i, m i * y i) = (∑ i, m i) * a) :
    (∑ i, m i * (z - y i)^2) =
    (∑ i, m i * (a - y i)^2) + (∑ i, m i) * (z-a)^2 := by
  have e (i : ι) : m i * (z - y i)^2 =
      m i * (a - y i)^2 + m i * (z - a)^2 +
      (m i * a - m i * y i) * (2*(z-a)) := by ring
  simp only [e, sum_add_distrib, ← sum_mul, sum_sub_distrib, h, sub_self,
    zero_mul, add_zero]

/-- Uniform lower bound on the low-frequency Taylor squares
even at the endpoint t = 0. -/
theorem taylor {L m t z y : ℝ} (hm : 0 ≤ m) (hs : 4*m ≤ L)
    (hl : 0 ≤ t) (hu : t ≤ 1) :
    L*z^2/2 + m*y^2/2 ≤ L*z^2 + m*(t*z-y)^2 := by
  have a : 0 ≤ m * (2*t*z-y)^2 := mul_nonneg hm (sq_nonneg _)
  have b : t^2 ≤ 1 := by nlinarith
  have c := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b hm)
    (sq_nonneg z)
  have d := mul_le_mul_of_nonneg_right hs (sq_nonneg z)
  have e := mul_nonneg hm (sq_nonneg z)
  nlinarith only [a,b,c,d,e]

/-- The two log-derivative identities turn the imaginary part of the
principal term into the negative Hamilton derivative plus errors. -/
theorem imaginary {ι : Type*} [Fintype ι]
    (l : ℝ) (px pq wx wq r i e f : ι → ℝ)
    (a : ∀ j, l * r j = - wx j + e j)
    (b : ∀ j, i j = - wq j + f j) :
    (∑ j, (l * pq j * r j - px j * i j)) =
    -(∑ j, (pq j * wx j - px j * wq j)) +
       ∑ j, (pq j * e j - px j * f j) := by
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_right_comm, a j, b j]
  ring

/-- A nonzero null tangent has negative pairing with a temporal
covector on the selected component. The example has the stated norm. -/
theorem temporal {v u z x y A B : ℝ} (ha : A ≠ 0) (hb : B ≠ 0)
    (null : -2*u*v + A^2*x^2+B^2*y^2+z^2 = 0) (time : v+u=0) :
    v=0 ∧ u=0 ∧ x=0 ∧ y=0 ∧ z=0 := by
  have E : 2*u^2 + (A*x)^2 + (B*y)^2 + z^2 = 0 := by
    linear_combination null + 2*u*time
  have hu : u = 0 := by nlinarith [sq_nonneg (A*x), sq_nonneg (B*y), sq_nonneg z]
  have hx : A*x = 0 := by nlinarith [sq_nonneg (B*y), sq_nonneg z]
  have hy : B*y = 0 := by nlinarith [sq_nonneg (A*x), sq_nonneg z]
  have hz : z = 0 := by nlinarith [sq_nonneg (A*x), sq_nonneg (B*y)]
  exact ⟨by linarith,hu,(mul_eq_zero.mp hx).resolve_left ha,
                      (mul_eq_zero.mp hy).resolve_left hb,hz⟩

end WavePackets
