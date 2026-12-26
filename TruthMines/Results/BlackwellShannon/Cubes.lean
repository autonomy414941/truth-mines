module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Tactic.LinearCombination

/-!
# Two uses of the cubic Hölder inequality

Cubic budgets for path weights L,R control the sum of L²R. We also
use the same estimate with two coordinates to interpolate between
adjacent vertices of the amplitude polygon.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Asymmetric

open Finset Filter Real
open scoped Classical

private theorem mixed_square {I : Type} (s : Finset I) (l r : I → ℝ)
    (hl : ∀ i ∈ s, 0 ≤ l i) :
    (∑ i ∈ s, (l i)^2 * r i)^2 ≤ (∑ i ∈ s, (l i)^3) * ∑ i ∈ s, (r i)^2 * l i := by
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun i hi ↦ pow_nonneg (hl i hi) _
  · exact fun i hi ↦ mul_nonneg (sq_nonneg _) (hl i hi)
  · intro i _
    exact le_of_eq (by ring)

theorem mixed_cube {I : Type} (s : Finset I) (l r : I → ℝ)
    (hl : ∀ i ∈ s, 0 ≤ l i) (hr : ∀ i ∈ s, 0 ≤ r i) :
    (∑ i ∈ s, (l i)^2 * r i)^3 ≤ (∑ i ∈ s, (l i)^3)^2 * ∑ i ∈ s, (r i)^3 := by
  have hn := sum_nonneg (s := s) (fun i hi ↦ mul_nonneg (sq_nonneg (l i)) (hr i hi))
  rcases hn.eq_or_lt with he | hp
  · rw [← he]
    simp only [zero_pow (by decide : (3:ℕ) ≠ 0)]
    exact mul_nonneg (sq_nonneg _) (sum_nonneg (fun i hi ↦ pow_nonneg (hr i hi) _))
  apply le_of_mul_le_mul_right _ hp
  refine le_trans (le_of_eq ?_) ((pow_le_pow_left₀ (sq_nonneg _) (mixed_square s l r hl) 2).trans ?_)
  · ring
  · rw [mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mixed_square s r l hr) (sq_nonneg _)

def Cone (u v r : ℝ) : Prop := 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ r ∧ u^3 + v^3 ≤ r^3

namespace Cone

variable {u v r u' v' r' : ℝ}

theorem scale (h : Cone u v r) {a : ℝ} (ha : 0 ≤ a) : Cone (a*u) (a*v) (a*r) := by
  obtain ⟨hu,hv,hr,he⟩ := h
  refine ⟨by positivity,by positivity,by positivity,?_⟩
  rw [mul_pow,mul_pow,mul_pow,← mul_add]
  exact mul_le_mul_of_nonneg_left he (by positivity)

private theorem cross (h : Cone u v r) (h' : Cone u' v' r') : u^2*u' + v^2*v' ≤ r^2*r' := by
  obtain ⟨hu,hv,hr,he⟩ := h
  obtain ⟨hu',hv',hr',he'⟩ := h'
  have hc := mixed_cube univ (fun d : Bool ↦ if d then u else v)
    (fun d : Bool ↦ if d then u' else v') (by intro i _; split <;> assumption)
    (by intro i _; split <;> assumption)
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false] at hc
  apply le_of_pow_le_pow_left₀ (show (3:ℕ) ≠ 0 by decide) (by positivity)
  refine hc.trans ?_
  rw [mul_pow,← pow_mul, Nat.mul_comm, pow_mul]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) he 2) he' (by positivity) (by positivity)

theorem add (h : Cone u v r) (h' : Cone u' v' r') :
    Cone (u+u') (v+v') (r+r') := by
  refine ⟨add_nonneg h.1 h'.1,add_nonneg h.2.1 h'.2.1,add_nonneg h.2.2.1 h'.2.2.1,?_⟩
  linear_combination h.2.2.2 + h'.2.2.2 + 3 * cross h h' + 3 * cross h' h

end Cone


end TruthMines.BMC.Asymmetric
