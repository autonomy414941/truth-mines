module

public import TruthMines.Results.UserGap.Cube

/-!
# Bounds for the fourth elementary symmetric polynomial in four and five variables
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.UserGap

open Finset Function Real
open scoped Classical

theorem four_product (a b c d : ℝ) :
    -(a^2+b^2+c^2+d^2)^2/16 ≤ a*b*c*d := by
  linarith only [sq_nonneg (a*b+c*d),
    mul_nonneg (add_nonneg (sq_nonneg (a-b)) (sq_nonneg (c+d)))
      (add_nonneg (sq_nonneg (a+b)) (sq_nonneg (c-d)))]

private theorem triple (a b c d : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    a*b*c+a*b*d+a*c*d+b*c*d ≤ (a+b+c+d)^3/16 := by
  calc
    _ ≤ (a+b)^2/4*(c+d)+(a+b)*((c+d)^2/4) := by
      linarith only [mul_nonneg (sq_nonneg (a-b)) (add_nonneg hc hd),
        mul_nonneg (add_nonneg ha hb) (sq_nonneg (c-d))]
    _ ≤ _ := by
      linarith only [mul_nonneg (sq_nonneg (a+b-c-d)) (show 0 ≤ a+b+c+d by positivity)]

private theorem four_terms (u a b c d : ℝ) :
    u*a*b*c+u*a*b*d+u*a*c*d+u*b*c*d ≤ 3*(u^2+a^2+b^2+c^2+d^2)^2/16 := by
  let t := (|a|+|b|+|c|+|d|)/4
  have he : 4*t^2 ≤ a^2+b^2+c^2+d^2 := by
    unfold t
    nlinarith [sq_nonneg (|a|-|b|),sq_nonneg (|a|-|c|),sq_nonneg (|a|-|d|),
      sq_nonneg (|b|-|c|),sq_nonneg (|b|-|d|),sq_nonneg (|c|-|d|),sq_abs a,
      sq_abs b,sq_abs c,sq_abs d]
  calc
    _ ≤ |u*a*b*c|+|u*a*b*d|+|u*a*c*d|+|u*b*c*d| :=
      add_le_add (add_le_add (add_le_add (le_abs_self _) (le_abs_self _)) (le_abs_self _))
        (le_abs_self _)
    _ ≤ 4*|u| *t^3 := by
      simp only [abs_mul]
      unfold t
      linarith only [mul_le_mul_of_nonneg_left
        (triple _ _ _ _ (abs_nonneg a) (abs_nonneg b) (abs_nonneg c) (abs_nonneg d))
        (abs_nonneg u)]
    _ ≤ 3*(u^2+4*t^2)^2/16 := by
      have hh := sq_nonneg (3*|u| *t-4*t^2)
      rw [sub_sq, mul_pow, mul_pow, sq_abs] at hh
      nlinarith [sq_nonneg (u^2), sq_nonneg (t^2)]
    _ ≤ _ := by
      have hl : u^2+4*t^2 ≤ u^2+a^2+b^2+c^2+d^2 := by linarith
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hl 2) (by norm_num)) (by norm_num)

private theorem with_nonneg (u a b c d : ℝ) (hp : 0 ≤ a*b*c*d) :
    -3*(u^2+a^2+b^2+c^2+d^2)^2/16 ≤
      u*a*b*c+u*a*b*d+u*a*c*d+u*b*c*d+a*b*c*d := by
  linarith only [four_terms (-u) a b c d,hp]

/-- At least one of the five fourfold products has nonnegative sign.
The other four have a common factor. -/
theorem five_products (a b c d e : ℝ) :
    -3*(a^2+b^2+c^2+d^2+e^2)^2/16 ≤
      a*b*c*d+a*b*c*e+a*b*d*e+a*c*d*e+b*c*d*e := by
  rcases le_or_gt 0 (b*c*d*e) with h₁|h₁
  · exact with_nonneg a b c d e h₁
  rcases le_or_gt 0 (a*c*d*e) with h₂|h₂
  · linarith only [with_nonneg b a c d e h₂]
  rcases le_or_gt 0 (a*b*d*e) with h₃|h₃
  · linarith only [with_nonneg c a b d e h₃]
  rcases le_or_gt 0 (a*b*c*e) with h₄|h₄
  · linarith only [with_nonneg d a b c e h₄]
  rcases le_or_gt 0 (a*b*c*d) with h₅|h₅
  · linarith only [with_nonneg e a b c d h₅]
  have hn := mul_neg_of_pos_of_neg
    (mul_pos (mul_pos_of_neg_of_neg h₁ h₂) (mul_pos_of_neg_of_neg h₃ h₄)) h₅
  linarith only [hn,show 0 ≤ (a*b*c*d*e)^4 by positivity]

end TruthMines.Results.UserGap
