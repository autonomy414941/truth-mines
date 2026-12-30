module

public import TruthMines.Results.RepeatedSites.Statement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

noncomputable section

namespace TruthMines.Results.RepeatedSites

open Finset
open scoped BigOperators Classical

theorem palette_bound : Claim.palette := by
  intro I C _ _ χ b hb hn
  let y : C → ℝ := fun j => if ∃ i, χ i = j then 1 / b else 0
  have hp : 0 < b := by linarith
  have hseen (i : I) : y (χ i) = 1 / b := ite_eq_left (show ∃ k, χ k = χ i from ⟨i, rfl⟩)
  have hsq : (∑ j, y j ^ 2) ≤ 1 / b := by
    have hI : ((univ.image χ).card : ℝ) ≤ b := by
      have ht := card_image_le (s := (univ : Finset I)) (f := χ)
      rw [card_univ] at ht
      exact (Nat.cast_le.mpr ht).trans hn
    calc
      _ = ∑ j ∈ univ.image χ, (1 / b) ^ 2 := by
        rw [← sum_subset (subset_univ (univ.image χ)) (f := fun j => y j ^ 2)]
        · refine sum_congr rfl fun j hj => ?_
          obtain ⟨i, _, rfl⟩ := mem_image.mp hj
          rw [hseen]
        intro j _ h
        have h' : ¬∃ i, χ i = j := by simpa using h
        simp [y, h']
      _ ≤ b * (1 / b) ^ 2 := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hI (sq_nonneg _)
      _ = _ := by field_simp
  refine ⟨hsq, fun i => ?_⟩
  change √(1 - 2 * y (χ i) + ∑ j, y j ^ 2) ≤ 1 - 1 / (2 * b)
  rw [Real.sqrt_le_iff, hseen]
  have he : 1 / b ≤ 1 := (div_le_one hp).mpr hb
  have hed : 1 / (2 * b) = 1 / b / 2 := by ring
  rw [hed]
  constructor
  · linarith
  nlinarith [sq_nonneg (1 / b)]

end TruthMines.Results.RepeatedSites
