module

public import TruthMines.Results.FiniteSums.Moment
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Power sum inequalities below order one
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.FiniteSums

open Finset Function Real
open scoped Classical

namespace Law

variable {A B C G : Type} [AddCommGroup G]

theorem power_mean (q : Law A) {a : ℝ} (ha : 0 < a) (hu : a ≤ 1) (f : A → ℝ)
    (hf : ∀ x, 0 ≤ f x) :
    q.E (fun x ↦ f x ^ a) ≤ q.E f ^ a := by
  simpa only [smul_eq_mul,E] using
    (Real.concaveOn_rpow ha.le hu).le_map_sum (fun x _ ↦ q.nn x) q.total
      (fun x _ ↦ Set.mem_Ici.mpr (hf x))

theorem power_sum (s : Finset A) {a : ℝ} (ha : 0 < a) (hu : a ≤ 1) (f : A → ℝ)
    (hf : ∀ x, 0 ≤ f x) :
    (∑ x ∈ s, f x) ^ a ≤ ∑ x ∈ s, f x ^ a := by
  let z := ∑ x ∈ s, f x
  have hn : 0 ≤ z := sum_nonneg fun x _ ↦ hf _
  rcases hn.eq_or_lt with he|hp
  · rw [show (∑ x ∈ s, f x) = 0 from he.symm, zero_rpow ha.ne']
    exact sum_nonneg fun x _ ↦ rpow_nonneg (hf _) _
  have he : z ^ a = z * z^(a-1) := by
    rw [rpow_sub_one hp.ne',mul_div_cancel₀ _ hp.ne']
  change z ^ a ≤ _
  rw [he,show z = ∑ x ∈ s, f x from rfl,sum_mul]
  apply sum_le_sum
  intro x hx
  rcases (hf x).eq_or_lt with hh | ht
  · simp [← hh, zero_rpow ha.ne']
  have hb : f x ≤ z := single_le_sum (fun i _ ↦ hf i) hx
  have hh := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos ht hb (by linarith : a-1 ≤ 0)) ht.le
  rwa [rpow_sub_one ht.ne',mul_div_cancel₀ _ ht.ne'] at hh

theorem min_power {x y a : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 < a) :
    min x y ^ a ≤ x^(a/2) * y^(a/2) := by
  have he : min x y ^ a = min x y ^ (a/2) * min x y ^ (a/2) := by
    rcases (le_min hx hy).eq_or_lt with h | h
    · simp [← h, zero_rpow ha.ne', zero_rpow (by linarith : a/2 ≠ 0)]
    · rw [← rpow_add h, add_halves]
  rw [he]
  have hb := le_min hx hy
  exact mul_le_mul (rpow_le_rpow hb (min_le_left x y) (by linarith))
    (rpow_le_rpow hb (min_le_right x y) (by linarith))
    (rpow_nonneg hb _) (rpow_nonneg hx _)

end Law

end TruthMines.Results.FiniteSums
