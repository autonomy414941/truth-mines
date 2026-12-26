module

public import TruthMines.Results.NaiveCorners.Sampling
import Mathlib.Tactic.FieldSimp

/-! # The three-edge path lower bound for the main term -/
@[expose] public section

noncomputable section
namespace TruthMines.Results.NaiveCorners
open Finset
open scoped BigOperators

private lemma tangent (a b d : ℝ) (ha : 0 < a) (hb : 0 < b) (hd : 0 ≤ d) :
    3*d^2 ≤ a*b + d^3/a + d^3/b := by
  let t := Real.sqrt (a*b)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t^2 = a*b := Real.sq_sqrt (by positivity)
  have h : 0 ≤ a+b-2*t := by nlinarith [sq_nonneg (a-b)]
  apply le_of_mul_le_mul_right _ (mul_pos ha hb)
  calc
    _ ≤ 3*d^2*(a*b) + (d^3*(a+b-2*t) + t*(t-d)^2*(t+2*d)) :=
      le_add_of_nonneg_right (by positivity)
    _ = _ := by
      field_simp
      linear_combination (t^2 + a*b - 3*d^2)*ht2

variable {X : Type*} [Fintype X] [Nonempty X]

omit [Nonempty X] in
private lemma divide_mean (d : ℝ) (hd : 0 ≤ d) (f : X → ℝ) :
    (𝔼 x, f x * (d^3 / (𝔼 z, f z))) ≤ d^3 := by
  rw [← expect_mul]
  by_cases h : (𝔼 z, f z) = 0
  · rw [h,zero_mul]
    positivity
  rw [mul_div_cancel₀ _ h]

private lemma pos_mean (f : X → ℝ) (hf : ∀ i, 0 ≤ f i) (i : X) (hi : 0 < f i) :
    0 < 𝔼 j, f j := by
  rw [Fintype.expect_eq_sum_div_card]
  exact div_pos (sum_pos' (fun j _ => hf j) ⟨i,mem_univ _,hi⟩) (Nat.cast_pos.mpr Fintype.card_pos)

lemma path_bound (f : X → X → ℝ) (hf : ∀ x y, 0 ≤ f x y) :
    (𝔼 x, 𝔼 y, f x y)^3 ≤ 𝔼 x, 𝔼 y, f x y * ((𝔼 z, f z y) * (𝔼 z, f x z)) := by
  let d := 𝔼 x, 𝔼 y, f x y
  let a := fun y => 𝔼 z, f z y
  let b := fun x => 𝔼 z, f x z
  have hd : 0 ≤ d := expect_nonneg fun x _ => expect_nonneg fun y _ => hf x y
  have p (x y : X) : f x y * (3*d^2) ≤ f x y * (a y * b x) +
      f x y * (d^3 / a y) + f x y * (d^3 / b x) := by
    rcases (hf x y).eq_or_lt with he|hp
    · simp [← he]
    rw [← mul_add,← mul_add]
    exact mul_le_mul_of_nonneg_left (tangent _ _ _ (pos_mean _ (fun z => hf z y) x hp)
      (pos_mean _ (hf x) y hp) hd) (hf x y)
  have h := avg_le fun x => avg_le fun y => p x y
  have ca : (𝔼 x, 𝔼 y, f x y * (d^3 / a y)) ≤ d^3 := by
    rw [expect_comm]
    exact bound fun y => divide_mean _ hd (fun x => f x y)
  have cb : (𝔼 x, 𝔼 y, f x y * (d^3 / b x)) ≤ d^3 :=
    bound fun x => divide_mean _ hd (f x)
  simp only [expect_add_distrib] at h
  rw [show (𝔼 x, 𝔼 y, f x y * (3*d^2)) = d*(3*d^2) by
        simp_rw [← expect_mul]; rfl] at h
  change d^3 ≤ 𝔼 x, 𝔼 y, f x y * (a y * b x)
  linarith only [h,ca,cb]

end TruthMines.Results.NaiveCorners
