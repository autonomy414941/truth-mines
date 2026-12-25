module

public import TruthMines.Results.PlanarSlicing.Difference
public import TruthMines.Results.PlanarSlicing.Potential

/-!
# A bounded density from circular means

Using a whole circle of increments preserves the second difference
bound and allows an exact potential identity after translation.
-/

@[expose] public section

open Set Metric MeasureTheory Real
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.Results.PlanarSlicing

namespace Obstacle

variable (b : Obstacle) {s : ℝ}

def mean (s : ℝ) (y : ℂ) := ∫ z, b.envelope (y+s • z) ∂directions

def density (s : ℝ) (y : ℂ) := (b.mean s y - b.envelope y) / s^2

lemma mean_continuous (s : ℝ) : Continuous (b.mean s) := by
  have hc := b.envelope_continuous
  apply angular_continuous
  unfold Function.uncurry
  fun_prop

lemma mean_neg (s : ℝ) (y : ℂ) :
    (∫ z, b.envelope (y-s • z) ∂directions) = b.mean s y := by
  have hc := b.envelope_continuous
  have hm : Measurable (fun z => b.envelope (y+z)) := by fun_prop
  have H := angular_scaled hm (-s)
  rw [circleAverage_neg_radius, ← angular_scaled hm s] at H
  simpa only [neg_smul, ← sub_eq_add_neg, mean] using H

lemma mean_difference (s : ℝ) (y : ℂ) :
    |b.mean s y - b.envelope y| ≤ 2*s^2 := by
  have hc := b.envelope_continuous
  have hi : Integrable (fun z => b.envelope (y+s • z)) directions :=
    angular_integrable (Continuous.continuousOn (by fun_prop))
  have hj : Integrable (fun z => b.envelope (y-s • z)) directions :=
    angular_integrable (Continuous.continuousOn (by fun_prop))
  have H : ‖∫ z, b.envelope (y+s • z) + b.envelope (y-s • z) -
      2*b.envelope y ∂directions‖ ≤ ∫ _ : ℂ, 4*s^2 ∂directions := by
    refine norm_integral_le_of_norm_le (integrable_const _) ?_
    filter_upwards [unit_ae] with z hz
    rw [Real.norm_eq_abs]
    simpa only [norm_smul, Real.norm_eq_abs, hz, mul_one, sq_abs] using
      b.envelope_difference y (s • z)
  rw [integral_sub (f := fun z => b.envelope (y+s • z) + b.envelope (y-s • z)) (hi.add hj)
    (integrable_const _), integral_add hi hj, b.mean_neg,
    integral_const, integral_const, probReal_univ, one_smul, one_smul, Real.norm_eq_abs] at H
  change |b.mean s y + b.mean s y - 2*b.envelope y| ≤ _ at H
  rw [abs_le] at H ⊢
  constructor <;> linarith

theorem density_bounded (hs : 0 < s) : Bounded (b.density s) where
  continuous := ((b.mean_continuous s).sub b.envelope_continuous).div_const _
  bound := fun y => by
    rw [density, abs_div, abs_of_nonneg (sq_nonneg s), div_le_iff₀ (by positivity)]
    exact b.mean_difference s y

end Obstacle

end TruthMines.Results.PlanarSlicing
