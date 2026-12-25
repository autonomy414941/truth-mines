module

public import TruthMines.Results.PlanarSlicing.Factor

/-!
# An exact identity for the angular square function

The regularized logarithmic derivative is the real part of an analytic
function vanishing at zero. Its conjugate is dominated by the Poisson
kernel on the line. After integrating in angle we may replace products
of two derivatives by products of the two conjugates, with no error.
-/

@[expose] public section

open Set Metric MeasureTheory Real
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.Results.PlanarSlicing

open scoped ComplexConjugate

variable {h : ℝ} {a z : ℂ}

def slope (h t : ℝ) := t / (h^2+t^2)

def poisson (h t : ℝ) := h / (h^2+t^2)

def partner (h : ℝ) (a z : ℂ) :=
  ((z * conj a).im / radius h a) * poisson h ⟪a,z⟫

def analyticSlope (h : ℝ) (a z : ℂ) := (z * conj a / factor h a z) / (radius h a : ℂ)

theorem slope_re (hh : 0 < h) (a : ℂ) (hz : ‖z‖ = 1) :
    (analyticSlope h a z).re = slope h ⟪a,z⟫ := by
  have hs := shift_pos hh a
  have hr := radius_pos hh a
  rw [analyticSlope, Complex.div_ofReal_re, Complex.div_re, factor_re hh a hz, factor_im hh,
    factor_norm hh a hz, slope]
  change (⟪a,z⟫ * _ / _ + _ / _) / _ = _
  field_simp
  have H := (coordinate_sq a hz).trans (shift_identity h a).symm
  linear_combination ⟪a,z⟫ * H

theorem slope_im (hh : 0 < h) (a : ℂ) (hz : ‖z‖ = 1) :
    (analyticSlope h a z).im = partner h a z := by
  have hs := shift_pos hh a
  have hr := radius_pos hh a
  rw [analyticSlope, Complex.div_ofReal_im, Complex.div_im, factor_re hh a hz, factor_im hh,
    factor_norm hh a hz, partner, poisson, Complex.inner]
  field_simp
  ring

lemma partner_le (hh : 0 < h) (a : ℂ) (hz : ‖z‖ = 1) :
    |partner h a z| ≤ poisson h ⟪a,z⟫ := by
  have h1 : |(z * conj a).im| ≤ radius h a := by
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [norm_mul, hz, Complex.norm_conj, one_mul]
    exact le_radius _ _
  have hp : 0 ≤ poisson h ⟪a,z⟫ := by unfold poisson; positivity
  rw [partner, abs_mul, abs_div, abs_of_nonneg hp, abs_of_pos (radius_pos hh a)]
  exact mul_le_of_le_one_left hp ((div_le_one (radius_pos hh a)).mpr h1)

lemma slope_analytic (hh : 0 < h) (a : ℂ) :
    AnalyticOnNhd ℂ (analyticSlope h a) (closedBall 0 |1|) := by
  intro z hz
  have hn : ‖z‖ ≤ 1 := by simpa [mem_closedBall] using hz
  exact ((show AnalyticAt ℂ (fun w : ℂ => w * conj a) z from by fun_prop).div
    (factor_analytic hh a z (mem_univ _)) (factor_ne hh a hn)).div analyticAt_const
      (Complex.ofReal_ne_zero.mpr (radius_pos hh a).ne')

lemma slope_product_zero (hh : 0 < h) (a b : ℂ) :
    (∫ z, analyticSlope h a z * analyticSlope h b z ∂directions) = 0 := by
  have ha := (slope_analytic hh a).mul (slope_analytic hh b)
  have hc : DiffContOnCl ℂ (fun z => analyticSlope h a z * analyticSlope h b z)
      (ball 0 |(1 : ℝ)|) :=
    (ha.differentiableOn.mono closure_ball_subset_closedBall).diffContOnCl
  rw [angular (by unfold analyticSlope factor; fun_prop), hc.circleAverage]
  simp [analyticSlope]

lemma angular_integrable {F : Type*} [NormedAddCommGroup F] {f : ℂ → F}
    (hc : ContinuousOn f (closedBall 0 |1|)) : Integrable f directions := by
  have h : directions.restrict (closedBall 0 |1|) = directions :=
    Measure.restrict_eq_self_of_ae_mem (unit_ae.mono fun z hz => by simp [mem_closedBall, hz])
  have hi := hc.integrableOn_compact (μ := directions) (isCompact_closedBall _ _)
  rwa [IntegrableOn, h] at hi

theorem square_identity (hh : 0 < h) (a b : ℂ) :
    (∫ z, slope h ⟪a,z⟫ * slope h ⟪b,z⟫ ∂directions) =
    ∫ z, partner h a z * partner h b z ∂directions := by
  have ha := (slope_analytic hh a).mul (slope_analytic hh b)
  have H := integral_re (angular_integrable ha.continuousOn)
  change (∫ z, (analyticSlope h a z * analyticSlope h b z).re ∂directions) =
    (∫ z, analyticSlope h a z * analyticSlope h b z ∂directions).re at H
  rw [slope_product_zero hh, Complex.zero_re] at H
  have hj (c : ℂ) : Continuous (partner h c) := by
    unfold partner poisson
    have := radius_pos hh c
    fun_prop (disch := intros; positivity)
  have hk (c : ℂ) : Continuous (fun z => slope h ⟪c,z⟫) := by
    unfold slope
    fun_prop (disch := intros; positivity)
  apply sub_eq_zero.mp
  rw [← integral_sub (f := fun z => slope h ⟪a,z⟫ * slope h ⟪b,z⟫)
    (g := fun z => partner h a z * partner h b z) (angular_integrable ((hk a).mul (hk b)).continuousOn)
    (angular_integrable ((hj a).mul (hj b)).continuousOn), ← H]
  apply integral_congr_ae
  filter_upwards [unit_ae] with z hz
  rw [Complex.mul_re, slope_re hh a hz, slope_re hh b hz, slope_im hh a hz, slope_im hh b hz]

end TruthMines.Results.PlanarSlicing
