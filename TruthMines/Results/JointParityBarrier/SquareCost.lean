module
public import TruthMines.Results.JointParityBarrier.SquarePlan
public import TruthMines.Results.JointParityBarrier.Score
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The row and column estimates for a squared test use no dimension bound. -/

open scoped Matrix InnerProductSpace
open Finset

namespace TruthMines.Results.JointParityBarrier
noncomputable section

variable {n k : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {I σ : Type} [Fintype I] [Fintype σ] [DecidableEq σ]
local notation "EndE" => E →L[ℂ] E

omit [CompleteSpace E] in
private theorem cost_two (b : Bool) (A : I → E →L[ℂ] E) (S : I → Finset σ)
    {c : ℝ} (hc : 0 ≤ c) (hs : ∀ i, (S i).card ≤ k)
    (h : ∀ x : E, ∑ i, ‖A i x‖^2 ≤ c * ‖x‖^2) (x : E) :
    ∑ i, ∑ j, ∑ q, ‖feature b (S j) q • A j (A i x)‖^2 ≤ (3^k * c^2) * ‖x‖^2 := by
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← sum_mul, feature_sq]
  calc
    _ ≤ ∑ i, ∑ j, 3^k * ‖A j (A i x)‖^2 := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (hs j)) (sq_nonneg _)
    _ ≤ ∑ i, 3^k * (c * ‖A i x‖^2) := by
      refine sum_le_sum fun i _ => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (h (A i x)) (by positivity)
    _ ≤ _ := by
      simp only [← mul_sum]
      have hx := mul_le_mul_of_nonneg_left (h x) (show 0 ≤ (3:ℝ)^k * c by positivity)
      linarith only [hx]

public theorem Plan.Valid.square {D : Plan n E I σ} {c : ℝ} (h : D.Valid k c) (hc : 0 ≤ c) :
    D.square.Valid (2*k) (3^k * c^2) where
  lsize _ s := mark_size (h.lsize _ s) (h.lsize _ s)
  rsize _ t := mark_size (h.rsize _ t) (h.rsize _ t)
  swap := h.square_swap
  row s x := by
    simp only [Plan.square, Fintype.sum_prod_type, star_smul, star_trivial, star_mul,
      smul_apply, eval_product]
    exact cost_two false (fun i => star (D.L i s)) (fun i => D.left i s)
      hc (fun i => h.lsize i s) (h.row s) x
  col t y := by
    simp only [Plan.square, Fintype.sum_prod_type, smul_apply, eval_product]
    rw [sum_comm]
    exact cost_two true (fun i => D.R i t) (fun i => D.right i t)
      hc (fun i => h.rsize i t) (h.col t) y

end
end TruthMines.Results.JointParityBarrier
