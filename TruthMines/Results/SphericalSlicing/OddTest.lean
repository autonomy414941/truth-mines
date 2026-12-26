module

public import TruthMines.Results.SphericalSlicing.Decay

/-!
# Odd homogeneous tests

The radial factor damps the test at infinity. Its cancellation under a
reflection is stronger than its global Lipschitz bound.
-/

@[expose] public section

open Set Metric MeasureTheory Real ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SphericalSlicing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure OddTest (f : E → ℝ) : Prop where
  bound : ∀ y, |f y| ≤ ‖y‖
  lip : ∀ y z, |f y - f z| ≤ 5 * ‖y-z‖
  hom : ∀ (c : ℝ) y, f (c • y) = c * f y

def coat (f : E → ℝ) (y : E) := f y / (1 + ‖y‖ ^ 2)

namespace OddTest

variable {f : E → ℝ} (hf : OddTest f)
include hf

lemma continuous : Continuous f := by
  refine LipschitzWith.continuous (K := 5) (lipschitzWith_iff_dist_le_mul.mpr fun y z => ?_)
  simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs, NNReal.coe_ofNat] using hf.lip y z

lemma coat_bound (y : E) : |coat f y| ≤ 1 := by
  rw [coat, abs_div, abs_of_pos (by positivity : 0 < 1 + ‖y‖ ^ 2), div_le_iff₀ (by positivity)]
  nlinarith [hf.bound y, sq_nonneg (‖y‖-1)]

lemma coat_lip (y z : E) : |coat f y - coat f z| ≤ 7 * ‖y-z‖ := by
  have h : |‖z‖^2 - ‖y‖^2| ≤ ‖y-z‖ * (‖y‖+‖z‖) := by
    rw [abs_sub_comm, sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg y) (norm_nonneg z)),
      mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le y z) (by positivity)
  have he : |f z / (1+‖z‖^2) * (‖z‖^2 - ‖y‖^2)| ≤ 2 * ‖y-z‖ * (1+‖y‖^2) := by
    rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < 1 + ‖z‖^2)]
    refine (mul_le_mul (div_le_div_of_nonneg_right (hf.bound z) (by positivity)) h
      (abs_nonneg _) (by positivity)).trans ?_
    have hl : ‖z‖ * (‖y‖ + ‖z‖) ≤ 2 * ((1+‖y‖^2)*(1+‖z‖^2)) := by
      nlinarith [sq_nonneg (‖z‖-‖y‖), sq_nonneg (‖z‖*‖y‖)]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hl (norm_nonneg (y-z))]
  unfold coat
  rw [show f y / (1 + ‖y‖ ^ 2) - f z / (1 + ‖z‖ ^ 2) =
    ((f y-f z) + (f z/(1+‖z‖^2)) * (‖z‖^2-‖y‖^2)) / (1+‖y‖^2) by field_simp; ring,
    abs_div, abs_of_pos (by positivity : 0 < 1 + ‖y‖ ^ 2), div_le_iff₀ (by positivity)]
  refine (abs_add_le ..).trans ?_
  nlinarith [hf.lip y z, mul_nonneg (norm_nonneg (y-z)) (sq_nonneg ‖y‖)]

lemma coat_axis {x : E} (hx : ‖x‖ = 1) (c : ℝ) :
    c * coat f (c • x) = c ^ 2 / (1+c^2) * f x := by
  rw [coat, hf.hom, norm_smul, hx, mul_one, Real.norm_eq_abs, sq_abs]
  ring

end OddTest

end TruthMines.SphericalSlicing
