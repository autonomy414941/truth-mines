module
public import TruthMines.Results.DistributedReadoutBarrier.FormNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! The square-root form of the averaged estimate for projectors. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section


namespace FormNorm

private theorem scalar_root {X Y δ : ℝ} (hd : 0 < δ) (hy : 0 ≤ Y)
    (h : ∀ t : ℝ, 0 < t → t * X ≤ (t+t^2) * Y + (1+t) * δ^2) :
    Real.sqrt X ≤ Real.sqrt Y + δ := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rcases hy.eq_or_lt with hz | hp
  · subst Y
    simp only [Real.sqrt_zero, zero_add]
    by_contra! hx
    let t := (δ^2+1)/(X-δ^2)
    have ht : 0 < t := div_pos (by positivity) (sub_pos.mpr hx)
    have ht' : t*(X-δ^2) = δ^2+1 := div_mul_cancel₀ _ (sub_pos.mpr hx).ne'
    linarith [h t ht]
  · have hs := Real.sqrt_pos.mpr hp
    let t := δ / Real.sqrt Y
    have ht : 0 < t := div_pos hd hs
    apply le_of_mul_le_mul_left _ ht
    apply (h t ht).trans_eq
    calc
      _ = (t+t^2) * (Real.sqrt Y)^2 + (1+t) * δ^2 := by rw [Real.sq_sqrt hp.le]
      _ = _ := by unfold t; field_simp

variable {α : Type} [Fintype α] {m : ℕ} {δ : ℝ}

public theorem root_sum {p : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i) (hm : ∑ i, p i = 1)
    (hd : 0 < δ) {u v : Fin m → α → ℂ} (hu : ∀ i, vectorNormSq (u i - v i) ≤ δ^2) :
    Real.sqrt (∑ i, p i * vectorNormSq (u i)) ≤
      Real.sqrt (∑ i, p i * vectorNormSq (v i)) + δ := by
  apply scalar_root hd (sum_nonneg (fun i _ => mul_nonneg (hp i) (vnorm_nonneg _)))
  intro t ht
  have hδ : (1+t)*δ^2 = ∑ i, p i * ((1+t)*δ^2) := by rw [← sum_mul,hm,one_mul]
  rw [mul_sum, mul_sum, hδ, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have h := two_vector (v i) (u i - v i) t ht
  rw [add_sub_cancel] at h
  rw [mul_left_comm t, mul_left_comm (t+t^2), ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hp i)
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hu i) (by positivity)))

public theorem root_both {p : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i) (hm : ∑ i, p i = 1)
    (hd : 0 < δ) {u v : Fin m → α → ℂ} (hu : ∀ i, vectorNormSq (u i - v i) ≤ δ^2) :
    |Real.sqrt (∑ i, p i * vectorNormSq (u i)) -
      Real.sqrt (∑ i, p i * vectorNormSq (v i))| ≤ δ := by
  have hv (i : Fin m) : vectorNormSq (v i - u i) ≤ δ^2 := by
    convert hu i using 1
    exact sum_congr rfl fun _ _ => by rw [Pi.sub_apply, Pi.sub_apply,norm_sub_rev]
  have h1 := root_sum hp hm hd (u := u) (v := v) hu
  have h2 := root_sum hp hm hd (u := v) (v := u) hv
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end FormNorm

end
end TruthMines.Results.DistributedReadoutBarrier
