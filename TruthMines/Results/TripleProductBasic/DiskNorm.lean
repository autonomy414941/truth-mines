/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Bounds

/-!
# Uniform L¹ cost of a single Fourier level

Either normalized disk has mass one even at large negative order.
This estimate precedes all oscillatory cancellation.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open MeasureTheory

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open IsUltrametricDist
open scoped Classical

public lemma disk_integrable (n : ℤ) : Integrable (disk v n) (unitAdditiveHaar v) := by
  rw [disk,integrable_indicator_iff (lattice_measurable v n),lattice_eq_ball]
  exact ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) continuousOn_const

private lemma disk_norm (n : ℤ) :
    (∫ t, ‖disk v n t‖ ∂unitAdditiveHaar v) = ‖q v ^ n‖ := by
  have he : (fun t => ‖disk v n t‖) =
      (lattice v n : Set (LocalField v)).indicator (fun _ => (1 : ℝ)) := by
    funext t
    simp [disk,Set.indicator,apply_ite norm]
  rw [he,integral_indicator (lattice_measurable v n),setIntegral_const,smul_eq_mul,mul_one,
    Measure.real,cutoff_mass,ENNReal.toReal_ofReal (by positivity),q,norm_zpow,
    Complex.norm_natCast]

private lemma mass_one (n : ℤ) :
    (∫ t, ‖q v ^ (-n) * disk v n t‖ ∂unitAdditiveHaar v) = 1 := by
  simp_rw [norm_mul]
  rw [integral_const_mul,disk_norm,← norm_mul,← zpow_add₀ (q_ne_zero v),
    neg_add_cancel,zpow_zero,norm_one]

private lemma band_norm (n : ℤ) :
    (∫ t, ‖band v n t‖ ∂unitAdditiveHaar v) ≤ 2 := by
  have hi (k : ℤ) := ((disk_integrable v k).const_mul (q v ^ (-k))).norm
  apply (integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
    ((hi n).add (hi (n+1))) (Filter.Eventually.of_forall (fun _ => norm_sub_le _ _))).trans
  simp only [Pi.add_apply]
  rw [integral_add (hi n) (hi (n+1)),mass_one,mass_one]
  norm_num

namespace Raw

variable (r : Raw) (w : Angles v) (y : Triple v)

public lemma shape_norm :
    (∫ d, ‖r.shapeFunction v w y d‖ ∂unitAdditiveHaar v) ≤ 2 := by
  by_cases he : r.early
  · simp only [shapeFunction,ite_eq_left he,joint]
    rw [integral_add_right_eq_self (fun t => ‖band v r.level t‖)]
    exact band_norm v _
  · simp only [shapeFunction,ite_eq_right he,disk_norm,zpow_zero,norm_one]
    norm_num

public lemma shape_integrable :
    Integrable (r.shapeFunction v w y) (unitAdditiveHaar v) := by
  unfold shapeFunction
  by_cases he : r.early
  · have h (n : ℤ) := (disk_integrable v n).const_mul (q v ^ (-n))
    simp only [ite_eq_left he]
    exact ((h r.level).sub (h (r.level+1))).comp_add_right
      (∑ i, fiber v r.point w i * y i)
  · simp only [ite_eq_right he]
    exact disk_integrable v 0

end Raw

end TruthMines.Results.TripleProductBasic
