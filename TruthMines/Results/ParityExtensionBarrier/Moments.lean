module
public import TruthMines.Results.ParityExtensionBarrier.Blocks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Second moments of a balanced nonnegative matrix and of signed characters. -/

open scoped Matrix InnerProductSpace
open Finset

namespace TruthMines.Results.ParityExtensionBarrier
noncomputable section

open TruthMines.Core.Complexity.Threshold
variable {I : Type} [Fintype I] {n : ℕ}

public theorem orthogonal_cols (t u : Label n) :
    ∑ s, pattern s t * pattern s u = if t = u then (2:ℝ)^n else 0 := by
  have hs (s t : Label n) : sign s t = sign t s := by
    simp [sign,ipSign,Bool.and_comm]
  have h : ∑ s, sign t s * sign u s = if t = u then (2:ℝ)^n else 0 := by
    unfold sign
    have he := sum_ipSign_mul t u
    rw [Fintype.card_fin] at he
    exact_mod_cast he
  calc
    _ = (∑ s, sign t s * sign u s) * (sign t t * sign u u) := by
      rw [sum_mul]
      refine sum_congr rfl fun s _ => ?_
      unfold pattern
      rw [hs s t,hs s u]
      ring
    _ = _ := by
      rw [h]
      split
      · subst u; rw [← sq,sign_sq, mul_one]
      · simp

public theorem pattern_moment (x : Label n → ℝ) (hx : ∑ t, x t ^ 2 = 1) :
    ∑ s, (∑ t, pattern s t * x t)^2 = (2:ℝ)^n := by
  calc
    _ = ∑ t, ∑ u, (∑ s, pattern s t * pattern s u) * (x t * x u) := by
      simp only [sq,sum_mul,mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun t _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun u _ => sum_congr rfl fun s _ => ?_
      ring
    _ = _ := by
      simp only [orthogonal_cols,ite_mul,zero_mul,Fintype.sum_ite_eq,← sq,← mul_sum,hx,mul_one]

private theorem row_bound (b x : I → ℝ) (hb : ∀ i, 0 ≤ b i) (hr : ∑ i, b i = 1) :
    (∑ i, b i * x i)^2 ≤ ∑ i, b i * x i^2 := by
  let y := ∑ i, b i * x i
  have h : 0 ≤ ∑ i, (b i * x i^2 - (b i * x i) * (2*y) + b i * y^2) := by
    exact sum_nonneg fun i _ => by nlinarith only [mul_nonneg (hb i) (sq_nonneg (x i - y))]
  rw [sum_add_distrib,sum_sub_distrib,← sum_mul,← sum_mul,hr] at h
  change 0 ≤ (∑ i, b i * x i^2) - y * (2*y) + 1*y^2 at h
  change y^2 ≤ _
  nlinarith only [h]

public theorem balanced_moment (B : I → I → ℝ) {a : ℝ}
    (hb : ∀ s t, 0 ≤ B s t) (hr : ∀ s, ∑ t, B s t = 1) (hc : ∀ t, ∑ s, B s t ≤ a)
    (x : I → ℝ) (hx : ∑ t, x t^2 = 1) : ∑ s, (∑ t, B s t * x t)^2 ≤ a := by
  calc
    _ ≤ ∑ s, ∑ t, B s t * x t^2 := sum_le_sum fun s _ => row_bound _ x (hb s) (hr s)
    _ = ∑ t, (∑ s, B s t) * x t^2 := by rw [sum_comm]; simp only [sum_mul]
    _ ≤ ∑ t, a * x t^2 := sum_le_sum fun t _ =>
      mul_le_mul_of_nonneg_right (hc t) (sq_nonneg _)
    _ = a := by rw [← mul_sum,hx,mul_one]

end
end TruthMines.Results.ParityExtensionBarrier
