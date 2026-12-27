module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# A summable envelope for the two halves of the dyadic shell estimate

The low-frequency side decays by 1/2. On the high-frequency side the
square root of 3/4 is sufficient. Both fit in 7/8. No time horizon
or lattice size appears in the constant.
-/
@[expose] public section
namespace DyadicShells
open Finset

noncomputable def w (i j : ℕ) : ℝ := (7/8:ℝ)^(i-j+(j-i))

private theorem geo (n : ℕ) : ∑ j ∈ range n, (7/8:ℝ)^j ≤ 8 := by
  have h : ∑ j ∈ range n, (7/8:ℝ)^j = 8 - 8 * (7/8:ℝ)^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,ih,pow_succ]; ring
  rw [h]
  exact sub_le_self _ (by positivity)

private theorem half (s : Finset ℕ) (i n : ℕ)
    (hh : ∀ x ∈ s, i-x+(x-i) < n)
    (h : (∀ x ∈ s, x ≤ i) ∨ (∀ x ∈ s, i < x)) :
    ∑ x ∈ s, w i x ≤ 8 := by
  apply le_trans _ (geo n)
  apply sum_le_sum_of_injOn (fun x : ℕ => i-x+(x-i))
  · intro a ha b hb e
    change a ∈ s at ha
    change b ∈ s at hb
    change i-a+(a-i) = i-b+(b-i) at e
    rcases h with h|h <;> have := h a ha <;> have := h b hb <;> omega
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_range.mpr (hh x hx)
  · intro x _
    exact le_rfl
  · intro x _ _
    positivity

theorem row {n i : ℕ} (hi : i ∈ range n) :
    ∑ j ∈ range n, w i j ≤ 16 := by
  have h := mem_range.mp hi
  rw [← sum_filter_add_sum_filter_not (range n) (fun j => j ≤ i)]
  refine le_trans (add_le_add (half _ i n ?_ (Or.inl ?_)) (half _ i n ?_ (Or.inr ?_))) (by norm_num)
  all_goals
    intro x hx
    simp only [mem_filter,mem_range] at hx
    omega

theorem col {n j : ℕ} (hj : j ∈ range n) :
    ∑ i ∈ range n, w i j ≤ 16 := by
  have e (i : ℕ) : w i j = w j i := by simp only [w,add_comm]
  simp_rw [e]
  exact row hj

theorem square {n : ℕ} (x y : ℕ → ℝ)
    (hy : ∀ i ∈ range n, |y i| ≤ ∑ j ∈ range n, w i j * |x j|) :
    ∑ i ∈ range n, y i ^2 ≤ 256 * ∑ j ∈ range n, x j ^2 := by
  have raw (i : ℕ) (hi : i ∈ range n) :
      y i ^2 ≤ 16 * ∑ j ∈ range n, w i j * x j ^2 := by
    have h : 2 * |y i| * (∑ j ∈ range n, w i j * |x j|) ≤
        (∑ j ∈ range n, w i j)*(y i ^2/16) + 16 * ∑ j ∈ range n, w i j * x j ^2 := by
      rw [mul_sum,sum_mul,mul_sum,← sum_add_distrib]
      refine sum_le_sum fun j _ => ?_
      have k := mul_nonneg (show 0 ≤ w i j by unfold w; positivity)
          (sq_nonneg (|y i|-16*|x j|))
      rw [sub_sq,mul_pow,sq_abs,sq_abs] at k
      linarith only [k]
    have e := mul_le_mul_of_nonneg_left (hy i hi) (show 0 ≤ 2*|y i| by positivity)
    rw [mul_assoc,← sq,sq_abs] at e
    linarith only [e,h,mul_le_mul_of_nonneg_right (row hi) (show 0 ≤ y i ^2/16 by positivity)]
  refine (sum_le_sum raw).trans ?_
  rw [← mul_sum,sum_comm]
  conv_rhs => rw [show (256:ℝ) = 16*16 by norm_num,mul_assoc]
  gcongr
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (col hj) (sq_nonneg _)

end DyadicShells

