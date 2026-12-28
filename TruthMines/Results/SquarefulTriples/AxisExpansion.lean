module

public import TruthMines.Results.SquarefulTriples.Statement
public import TruthMines.Results.SquarefulTriples.AxisBijection

/-!
# The secondary term from the two axes

Adding one counts the single degenerate factorization. It is convenient
to retain it until combining with the count off the axes.
-/

open Filter Finset Real Topology

@[expose] public noncomputable section

namespace SquarefulTriples

open Hyperbola

def axisSlope := 2*slope false + 2*slope true

def axisCost := ((2:ℝ)^((7:ℝ)/10)+2) * pairCost

lemma axisSlope_pos : 0 < axisSlope := add_pos (mul_pos (by norm_num) (slope_pos _))
  (mul_pos (by norm_num) (slope_pos _))

theorem secondaryConstant_neg : secondaryConstant < 0 :=
  add_neg (mul_neg_of_pos_of_neg (by positivity) (correction_neg _))
    (mul_neg_of_pos_of_neg (by norm_num) (correction_neg _))

lemma axisCost_nonneg : 0 ≤ axisCost := mul_nonneg (by positivity) pairCost_nonneg

lemma axis_expansion {B : ℝ} (hB : 1 ≤ B) :
    |2*(#(axis B):ℝ) + 1 - axisSlope * √B - secondaryConstant * B^((5:ℝ)/12)| ≤
      axisCost * B^((7:ℝ)/20) := by
  have hp := zero_le_one.trans hB
  have ht := one_le_sqrt.mpr hB
  have ha := primitive_estimate false (show 1 ≤ 2*√B by linarith)
  have hb := primitive_estimate true ht
  have he : 2*(#(axis B):ℝ) + 1 =
      (#(primitivePairs false (2*√B)):ℝ) + 2*(#(primitivePairs true (√B)):ℝ) := by
    exact_mod_cast axis_count hB
  rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2) (sqrt_nonneg _),
    mul_rpow (by norm_num : (0:ℝ) ≤ 2) (sqrt_nonneg _)] at ha
  have h₁ : (√B)^((5:ℝ)/6) = B^((5:ℝ)/12) := by
    rw [sqrt_eq_rpow,← rpow_mul hp]; norm_num
  have h₂ : (√B)^((7:ℝ)/10) = B^((7:ℝ)/20) := by
    rw [sqrt_eq_rpow,← rpow_mul hp]; norm_num
  rw [h₁,h₂,abs_le] at ha hb
  rw [he,axisSlope,secondaryConstant,axisCost,abs_le]
  constructor <;> linarith

end SquarefulTriples
