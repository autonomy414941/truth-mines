module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
The finite-dimensional terminal step of SymmetricBridge.md.
The hypotheses on these nine transported marks are obtained by
a separate reflection and convergence argument in the paper.
-/

namespace NineMarks

open Finset

public def dot {m n : ℕ} (v : Fin m → Fin n → ℝ) (i j : Fin m) : ℝ :=
  ∑ a, v i a * v j a

private theorem pairs {m n : ℕ} (f : Fin m → Fin m → Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, ∑ a, ∑ b, f i j a b =
      ∑ a, ∑ b, ∑ i, ∑ j, f i j a b := by
  let F (ij : Fin m × Fin m) (ab : Fin n × Fin n) := f ij.1 ij.2 ab.1 ab.2
  have h : ∑ ij, ∑ ab, F ij ab = ∑ ab, ∑ ij, F ij ab := sum_comm
  simpa only [Fintype.sum_prod_type, F] using h

/-- Squared Gram norm in either coordinate order. -/
public theorem interchange {m n : ℕ} (v : Fin m → Fin n → ℝ) :
    ∑ i, ∑ j, dot v i j ^ 2 =
      ∑ a, ∑ b, (∑ i, v i a * v i b) ^ 2 := by
  simp only [dot, pow_two, sum_mul_sum]
  rw [pairs]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

/-- The sum of all entries of a Gram matrix is nonnegative. -/
public theorem total {m n : ℕ} (v : Fin m → Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, dot v i j := by
  have h : 0 ≤ ∑ a, (∑ i, v i a) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  simp only [pow_two, sum_mul_sum] at h
  unfold dot
  rw [sum_comm] at h
  simp_rw [show ∀ i, ∑ a, ∑ j, v i a * v j a = ∑ j, ∑ a, v i a * v j a
    from fun _ => sum_comm] at h
  exact h

/-- Four coordinates give a lower bound on the squared Gram norm. -/
public theorem gram_lower (v : Fin 9 → Fin 4 → ℝ) (d : ℝ)
    (hlen : ∀ i, dot v i i = d) :
    81*d^2 ≤ 4*(∑ i, ∑ j, dot v i j ^ 2) := by
  let B (a b : Fin 4) := ∑ i, v i a * v i b
  have ht : ∑ a, B a a = 9*d := by
    unfold B
    rw [sum_comm]
    change ∑ i, dot v i i = 9*d
    simp [hlen]
  have hl : ∑ a, B a a ^ 2 ≤ ∑ a, ∑ b, B a b ^ 2 :=
    sum_le_sum fun a _ => single_le_sum (f := fun b => B a b ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ a)
  have hs : 0 ≤ ∑ a, (B a a - 9*d/4) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, ht] at hs
  simp at hs
  rw [interchange]
  change 81*d^2 ≤ 4*(∑ a, ∑ b, B a b ^ 2)
  nlinarith only [hs, hl]

/-- Any nine equal-length vectors in four dimensions with all
    off-diagonal dot products nonpositive have length zero. -/
public theorem nine (v : Fin 9 → Fin 4 → ℝ) (d : ℝ)
    (hlen : ∀ i, dot v i i = d)
    (hoff : ∀ i j, i ≠ j → dot v i j ≤ 0) : d = 0 := by
  have hd : 0 ≤ d := by
    rw [← hlen 0]
    exact sum_nonneg fun _ _ => mul_self_nonneg _
  have hb (i j : Fin 9) : 0 ≤ d + dot v i j := by
    have h : 0 ≤ ∑ a, (v i a + v j a)^2 := sum_nonneg fun _ _ => sq_nonneg _
    simp only [add_sq] at h
    simp only [pow_two, mul_assoc, sum_add_distrib, ← mul_sum] at h
    change 0 ≤ dot v i i + 2 * dot v i j + dot v j j at h
    linarith only [h, hlen i, hlen j]
  have he (i j : Fin 9) :
      dot v i j ^ 2 + d * dot v i j ≤ if i = j then 2*d^2 else 0 := by
    split
    · rename_i h
      subst j
      rw [hlen]
      exact le_of_eq (by ring)
    · rename_i h
      nlinarith only [mul_nonpos_of_nonneg_of_nonpos (hb i j) (hoff i j h)]
  have hs := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => he i j
  simp only [sum_add_distrib, ← mul_sum] at hs
  simp at hs
  have hupper : (∑ i, ∑ j, dot v i j ^ 2) ≤ 9*(2*d^2) :=
    (le_add_of_nonneg_right (mul_nonneg hd (total v))).trans hs
  have hend : 81*d^2 ≤ 4*(9*(2*d^2)) :=
    (gram_lower v d hlen).trans (mul_le_mul_of_nonneg_left hupper (by norm_num))
  have hsq : d^2 ≤ 0 := by linarith only [hend]
  by_contra hn
  exact (not_lt.mpr hsq) (sq_pos_of_ne_zero hn)

end NineMarks
