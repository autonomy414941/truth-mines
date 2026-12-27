module
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# A two-color bound for projected kinetic Gram entries

Treat a complex Hilbert space as real. The two families below act
on opposite vertex colors. They may act on entangled vectors. We
only use a sum-of-squares estimate within each color.
-/

@[expose] public section
namespace GramColor
open Finset
open scoped RealInnerProductSpace
noncomputable section

variable {I : Type*} [Fintype I] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

theorem twice (x y : E) : 2 * ⟪x, y⟫ ≤ ‖x‖^2 + ‖y‖^2 := by
  have h := real_inner_le_norm x y
  nlinarith only [h, sq_nonneg (‖x‖ - ‖y‖)]

/-- Two contractions control a coherent sum. -/
theorem matched (A B : I → E) (c : ℝ) (ha : ∑ i, ‖A i‖^2 ≤ c)
    (hb : ∑ i, ‖B i‖^2 ≤ c) : ∑ i, ⟪A i, B i⟫ ≤ c := by
  have h : ∑ i, 2 * ⟪A i, B i⟫ ≤ ∑ i, (‖A i‖^2 + ‖B i‖^2) :=
    sum_le_sum fun i _ => twice _ _
  rw [← mul_sum, sum_add_distrib] at h
  linarith

/-- Test the sum of the projected channels against itself. The
per-channel inequality is valid for every vector, so the two-color
bounds can be taken on the original full index set. -/
theorem coherent (X : I → E) (A B : I → E → E) (cost : I → ℝ)
    (ha : ∀ y, ∑ i, ‖A i y‖^2 ≤ ‖y‖^2)
    (hb : ∀ y, ∑ i, ‖B i y‖^2 ≤ ‖y‖^2)
    (hc : ∀ i y, 2 * ⟪X i, y⟫ ≤ cost i + ⟪A i y, B i y⟫) :
    ‖∑ i, X i‖^2 ≤ ∑ i, cost i := by
  let y := ∑ i, X i
  have h : ∑ i, 2 * ⟪X i, y⟫ ≤ ∑ i, (cost i + ⟪A i y, B i y⟫) :=
    sum_le_sum fun i _ => hc i y
  rw [← mul_sum, ← sum_inner, sum_add_distrib] at h
  have hs := matched (fun i => A i y) (fun i => B i y) (‖y‖^2) (ha y) (hb y)
  change 2 * ⟪y,y⟫ ≤ _ at h
  rw [real_inner_self_eq_norm_sq] at h
  change ‖y‖^2 ≤ _
  linarith

/-- The unweighted adjoint relation followed by scalar Young. -/
theorem one {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (x a b y : E) (u v : F) (k : ℝ) (hk : 0 < k)
    (h : ⟪x,y⟫ = ⟪u,v⟫) (hr : ‖v‖^2 ≤ k * ⟪a,b⟫) :
    2 * ⟪x,y⟫ ≤ k * ‖u‖^2 + ⟪a,b⟫ := by
  rw [h]
  apply le_of_mul_le_mul_left _ hk
  have hi := mul_le_mul_of_nonneg_left (real_inner_le_norm u v) hk.le
  nlinarith only [hr, hi, sq_nonneg (k * ‖u‖ - ‖v‖)]

/-- Convert a vertexwise bound to the matching-color sum, with a
dual scalar price for the incidence outcomes. -/
theorem marginal {J : Type*} [Fintype J] [DecidableEq J] (P : I → E → E)
    (price : I → ℝ) (index : I → J) (dual : J → ℝ) (p : J → ℝ)
    (hd : ∀ y i, price i * ‖P i y‖^2 ≤ dual (index i) * ⟪P i y,y⟫)
    (hm : ∀ y j, ∑ i ∈ univ.filter (fun i => index i = j), ⟪P i y,y⟫ = p j * ‖y‖^2)
    (h : ∑ j, dual j * p j ≤ 1) (y : E) :
    ∑ i, price i * ‖P i y‖^2 ≤ ‖y‖^2 := by
  classical
  calc
    _ ≤ ∑ i, dual (index i) * ⟪P i y,y⟫ := sum_le_sum fun i _ => hd y i
    _ = ∑ j, dual j * (p j * ‖y‖^2) := by
      rw [← sum_fiberwise univ index]
      refine sum_congr rfl fun j _ => ?_
      rw [← hm y j, mul_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [(mem_filter.mp hi).2]
    _ ≤ _ := by
      simp_rw [← mul_assoc]
      rw [← sum_mul]
      exact mul_le_of_le_one_left (sq_nonneg _) h

end
end GramColor

