module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Clock
public import TruthMines.Results.DistributedReadoutBarrier.FormNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel
/-! A single weighted Cauchy inequality on the path, including its joined endpoints. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section


namespace Clock

open Real
variable {α : Type} [Fintype α]

private theorem cs (s : Finset ℕ) (v : ℕ → ℂ) (w : ℕ → ℝ) (hw : ∀ i ∈ s, 0 < w i) :
    ‖∑ i ∈ s, v i‖^2 ≤ (∑ i ∈ s, w i) * ∑ i ∈ s, ‖v i‖^2 / w i := by
  have he : (∑ i ∈ s, √(w i) * (‖v i‖ / √(w i))) = ∑ i ∈ s, ‖v i‖ := by
    refine sum_congr rfl fun i hi => mul_div_cancel₀ _ ?_
    exact (sqrt_pos.mpr (hw i hi)).ne'
  have h1 : (∑ i ∈ s, √(w i)^2) = ∑ i ∈ s, w i :=
    sum_congr rfl fun i hi => sq_sqrt (hw i hi).le
  have h2 : (∑ i ∈ s, (‖v i‖ / √(w i))^2) = ∑ i ∈ s, ‖v i‖^2 / w i := by
    refine sum_congr rfl fun i hi => ?_
    rw [div_pow,sq_sqrt (hw i hi).le]
  have hc := sum_mul_sq_le_sq_mul_sq s (fun i => √(w i)) (fun i => ‖v i‖ / √(w i))
  rw [he,h1,h2] at hc
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s v) 2).trans hc

private theorem vector_cs (s : Finset ℕ) (v : ℕ → α → ℂ) (w : ℕ → ℝ)
    (hw : ∀ i ∈ s, 0 < w i) :
    vectorNormSq (∑ i ∈ s, v i) ≤ (∑ i ∈ s, w i) * ∑ i ∈ s, vectorNormSq (v i) / w i := by
  simp only [vectorNormSq,Finset.sum_apply,Finset.sum_div]
  rw [sum_comm (s:=s),mul_sum]
  exact sum_le_sum fun i _ => cs s (fun j => v j i) w hw

private def jumps (x : ℕ → α → ℂ) (d k : ℕ) : ℕ → α → ℂ
  | 0 => x 0 + x d
  | t+1 => if t < k then x (t+1)-x t else x t-x (t+1)

private def length (d : ℕ) (p : ℕ → ℝ) : ℕ → ℝ
  | 0 => 4 / p 0
  | t+1 => resistance d p t

omit [Fintype α] in
private theorem jump_sum (x : ℕ → α → ℂ) {d k : ℕ} (hk : k ≤ d) :
    ∑ i ∈ range (d+1), jumps x d k i = x k + x k := by
  rw [sum_range_succ',← sum_range_add_sum_Ico _ hk]
  have h1 : (∑ t ∈ range k, jumps x d k (t+1)) = x k - x 0 := by
    rw [← sum_range_sub x k]
    refine sum_congr rfl fun t ht => ?_
    rw [jumps,ite_eq_left (mem_range.mp ht)]
  have h2 : (∑ t ∈ Ico k d, jumps x d k (t+1)) =
      ∑ t ∈ Ico k d, (x t - x (t+1)) := by
    apply sum_congr rfl
    intro t ht
    rw [jumps,ite_eq_right (not_lt.mpr (mem_Ico.mp ht).1)]
  rw [h1,h2,sum_Ico_eq_sub _ hk,sum_range_sub',sum_range_sub',jumps]
  abel

private theorem jump_norm (x : ℕ → α → ℂ) (d k i : ℕ) :
    vectorNormSq (jumps x d k (i+1)) = vectorNormSq (x (i+1) - x i) := by
  rw [jumps]
  split
  · rfl
  · simp only [vectorNormSq,Pi.sub_apply,norm_sub_rev (x i _) (x (i+1) _)]

private theorem double_norm (x : α → ℂ) :
    vectorNormSq (x+x) = 4 * vectorNormSq x := by
  simp only [← norm_self,overlap,star_add,add_dotProduct,dotProduct_add,Complex.add_re]
  ring

public theorem path_bound (x : ℕ → α → ℂ) {d k : ℕ} (hk : k ≤ d) (p : ℕ → ℝ)
    (hp : 0 < p 0) (hr : ∀ i < d, 0 < resistance d p i) :
    4 * vectorNormSq (x k) ≤ (4 / p 0 + ∑ i ∈ range d, resistance d p i) *
      (vectorNormSq (x 0 + x d) / (4 / p 0) + walk d p x) := by
  have hw : ∀ i ∈ range (d+1), 0 < length d p i := by
    intro i hi
    cases i with
    | zero => rw [length]; positivity
    | succ i => exact hr i (Nat.lt_of_succ_lt_succ (mem_range.mp hi))
  have hc := vector_cs (range (d+1)) (jumps x d k) (length d p) hw
  rw [jump_sum x hk, double_norm, sum_range_succ', sum_range_succ' (f:=fun i =>
    vectorNormSq (jumps x d k i) / length d p i)] at hc
  rw [jumps] at hc
  simp only [length,jump_norm] at hc
  rwa [add_comm (4/p 0), add_comm (_ / (4/p 0))]


end Clock

end
end TruthMines.Results.DistributedReadoutBarrier
