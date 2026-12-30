module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Two systems of weights on a rectangle

One matrix has column sums at most one, the other row sums
at most one. If their entrywise product is rᵢsⱼ, its total
mass is at most one. Use the arithmetic-geometric mean
inequality with a common scale equal to the sum of the rᵢ.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Cancellative.Density

open Finset Real
open scoped Classical

private theorem point {p r s m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) (hr : 0 ≤ r)
    (hs : 0 ≤ s) (h : m*n = r*s) :
    2*p*r*s ≤ p^2*m*s + n*r := by
  have hh : (2*p*r*s)^2 ≤ (p^2*m*s+n*r)^2 := by
    calc
      _ = 4*(p^2*m*s)*(n*r) := by
        linear_combination -4*p^2*r*s*h
      _ ≤ _ := by linarith only [sq_nonneg (p^2*m*s - n*r)]
  exact le_of_sq_le_sq hh (by positivity)

theorem rectangle {I J : Type*} (F : Finset I) (G : Finset J)
    (r : I → ℝ) (s : J → ℝ) (m : I → J → ℝ) (n : J → I → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hs : ∀ j, 0 ≤ s j)
    (hm : ∀ i j, 0 ≤ m i j) (hn : ∀ j i, 0 ≤ n j i)
    (hc : ∀ j ∈ G, ∑ i ∈ F, m i j ≤ 1) (hd : ∀ i ∈ F, ∑ j ∈ G, n j i ≤ 1)
    (he : ∀ i ∈ F, ∀ j ∈ G, m i j * n j i = r i * s j) :
    (∑ i ∈ F, r i) * (∑ j ∈ G, s j) ≤ 1 := by
  let p := ∑ i ∈ F, r i
  have hp : 0 ≤ p := sum_nonneg fun i _ ↦ hr i
  rcases hp.eq_or_lt with h|h
  · rw [show ∑ i ∈ F, r i = 0 from h.symm,zero_mul]; norm_num
  have ht : 2*p*p * (∑ j ∈ G, s j) ≤ p^2 * (∑ j ∈ G, s j) + p := by
    calc
      _ = ∑ i ∈ F, ∑ j ∈ G, 2*p*r i*s j := by
        change 2*p*(∑ i ∈ F, r i) * _ = _
        rw [mul_sum F,sum_mul]
        simp_rw [mul_sum]
      _ ≤ ∑ i ∈ F, ∑ j ∈ G, (p^2*m i j*s j + n j i*r i) := by
        exact sum_le_sum fun i hi ↦ sum_le_sum fun j hj ↦
          point (hm i j) (hn j i) (hr i) (hs j) (he i hi j hj)
      _ ≤ _ := by
        simp_rw [sum_add_distrib]
        apply add_le_add
        · rw [sum_comm,mul_sum]
          apply sum_le_sum
          intro j hj
          rw [← sum_mul,← mul_sum]
          exact mul_le_mul_of_nonneg_right
            (by simpa using mul_le_mul_of_nonneg_left (hc j hj) (sq_nonneg p)) (hs j)
        apply sum_le_sum
        intro i hi
        rw [← sum_mul]
        simpa using mul_le_mul_of_nonneg_right (hd i hi) (hr i)
  change p * _ ≤ _
  apply le_of_mul_le_mul_left _ h
  linarith only [ht]


end TruthMines.Cancellative.Density
