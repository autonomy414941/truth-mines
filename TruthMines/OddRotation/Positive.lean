module

public import TruthMines.OddRotation.Chart

/-!
# Positivity and the full period domain
-/

@[expose] public section

namespace TruthMines.OddRotation

noncomputable section

open Module

theorem lagrange_three (a b t x y z : ℝ) :
    x ^ 2 + y ^ 2 + z ^ 2 - (a * x + b * y + t * z) ^ 2 =
    (1 - (a ^ 2 + b ^ 2 + t ^ 2)) * (x ^ 2 + y ^ 2 + z ^ 2) +
      (a * y - b * x) ^ 2 + (b * z - t * y) ^ 2 + (t * x - a * z) ^ 2 := by ring

theorem first_three {x : V} {a b t : ℝ} (hx : x ∈ triple a b t) (hne : x ≠ 0) :
    0 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  by_contra! h
  have h₀ : x 0 = 0 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
  have h₁ : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 2)]
  have h₂ : x 2 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have h₃ : x 3 = 0 := by simpa [h₀, h₁, h₂] using mem_triple.mp hx
  apply hne
  funext i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃

theorem triple_pos {a b t : ℝ} (h : a ^ 2 + b ^ 2 + t ^ 2 < 1) :
    positiveSpace (triple a b t) 3 := by
  refine ⟨dim_triple a b t, ?_⟩
  intro x hx hne
  rw [lorentz_apply, mem_triple.mp hx, ← sq, ← sq, ← sq, ← sq, lagrange_three]
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
    (mul_pos (sub_pos.mpr h) (first_three hx hne)) (sq_nonneg _))
    (sq_nonneg _)) (sq_nonneg _)

theorem period_pos {a b : ℝ} (h : a ^ 2 + b ^ 2 < 1) :
    positiveSpace (period a b) 2 := by
  refine ⟨dim_period a b, fun x hx => ?_⟩
  exact (triple_pos (t := 0) (by simpa using h)).2 x (period_le a b 0 hx)

theorem period_radius {a b : ℝ} (h : positiveSpace (period a b) 2) :
    a ^ 2 + b ^ 2 < 1 := by
  let x : V := ![a,b,0,a * a + b * b]
  by_contra! h'
  have hp : 0 < a * a + b * b := by nlinarith
  have hx : x ∈ period a b := mem_period.mpr ⟨rfl, rfl⟩
  have hne : x ≠ 0 := fun hz => hp.ne' (congrFun hz 3)
  have hh := h.2 x hx hne
  change 0 < a * a + b * b + 0 * 0 - (a * a + b * b) * (a * a + b * b) at hh
  have hu : 0 ≤ (a * a + b * b) - 1 := by nlinarith
  nlinarith [mul_nonneg hp.le hu]

end

end TruthMines.OddRotation
