module

public import TruthMines.Results.PlanarSlicing.Energy

/-!
# The regularized logarithm as an angular average

The derivative is the slope from the square function estimate. For a
finite increment its remainder can be paid for by two Poisson kernels
at the endpoints.
-/

@[expose] public section

open Set Metric MeasureTheory Real
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.Results.PlanarSlicing

variable {h : ℝ} {g : ℂ → ℝ} {z : ℂ}

def ridge (h t : ℝ) := log (h^2+t^2)/2 + log 2

lemma ridge_continuous (hh : 0 < h) : Continuous (ridge h) := by
  unfold ridge
  fun_prop (disch := intros; positivity)

lemma ridge_eq (hh : 0 < h) (a : ℂ) (hz : ‖z‖ = 1) :
    ridge h ⟪a,z⟫ = log ‖factor h a z‖ + log 2 := by
  rw [ridge, ← factor_norm hh a hz, Complex.normSq_eq_norm_sq, log_pow]
  push_cast
  ring

theorem ridge_average (hh : 0 < h) (a : ℂ) :
    (∫ z, ridge h ⟪a,z⟫ ∂directions) = log (shift h a) := by
  have ha := (factor_analytic hh a).mono (subset_univ (closedBall 0 |1|))
  have hn : ∀ z ∈ closedBall (0:ℂ) |1|, factor h a z ≠ 0 :=
    fun z hz => factor_ne hh a (by simpa [mem_closedBall] using hz)
  have hc : ContinuousOn (fun z => log ‖factor h a z‖) (closedBall 0 |1|) :=
    ha.continuousOn.norm.log (fun z hz => norm_ne_zero_iff.mpr (hn _ hz))
  have hs := shift_pos hh a
  have he : factor h a 0 = ((shift h a / 2 : ℝ) : ℂ) := by
    simp only [factor, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_div]
    field_simp
  calc
    _ = ∫ z, log ‖factor h a z‖ + log 2 ∂directions :=
      integral_congr_ae (unit_ae.mono fun _ hz => ridge_eq hh a hz)
    _ = _ := by
      rw [integral_add (angular_integrable hc) (integrable_const _),
        angular (by unfold factor; fun_prop), ha.circleAverage_log_norm_of_ne_zero hn,
        integral_const, probReal_univ, one_smul, he, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity), log_div hs.ne' (by norm_num), sub_add_cancel]

lemma shift_error (hh : 0 < h) {a : ℂ} (ha : a ≠ 0) :
    |log (shift h a) - log ‖a‖| ≤ (2*h) * ‖a‖⁻¹ := by
  have hn := norm_pos_iff.mpr ha
  have hs := shift_pos hh a
  have hr : radius h a ≤ ‖a‖ + h := by
    apply (sq_le_sq₀ (radius_pos hh a).le (by positivity : 0 ≤ ‖a‖+h)).mp
    rw [radius_sq]
    nlinarith
  have hle : ‖a‖ ≤ shift h a := (le_radius _ _).trans (le_add_of_nonneg_right hh.le)
  rw [abs_of_nonneg (sub_nonneg.mpr (log_le_log hn hle)), ← log_div hs.ne' hn.ne']
  refine (log_le_sub_one_of_pos (by positivity)).trans ?_
  unfold shift
  field_simp
  linarith

private lemma one_side (hh : 0 < h) (x y : ℝ) :
    h * (ridge h x - ridge h y - (x-y)*slope h y) ≤ (x-y)^2 * poisson h y / 2 := by
  have he : h * (ridge h x - ridge h y - (x-y)*slope h y) =
      (h/2) * log ((h^2+x^2)/(h^2+y^2)) - h*(x-y)*slope h y := by
    rw [ridge, ridge, log_div (by positivity) (by positivity)]
    ring
  rw [he]
  have H := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
    (by positivity : 0 < (h^2+x^2)/(h^2+y^2))) (by positivity : 0 ≤ h/2)
  refine (sub_le_sub H (le_refl (h*(x-y)*slope h y))).trans ?_
  unfold slope poisson
  field_simp
  exact le_of_eq (by ring)

private lemma change_slope (hh : 0 < h) (x y : ℝ) :
    h * (x-y) * (slope h y - slope h x) ≤
      (x-y)^2 * (poisson h x + poisson h y) / 2 := by
  unfold slope poisson
  field_simp
  nlinarith only [mul_nonneg (sq_nonneg (x-y)) (show 0 ≤ (x-y)^2 + 4*h^2 by positivity)]

theorem ridge_remainder (hh : 0 < h) (x y : ℝ) :
    |h * (ridge h x - ridge h y - (x-y)*slope h y)| ≤
      (x-y)^2 * (poisson h x + poisson h y) := by
  have hx := mul_nonneg (sq_nonneg (x-y)) (poisson_pos hh x).le
  have hy := mul_nonneg (sq_nonneg (x-y)) (poisson_pos hh y).le
  rw [abs_le]
  constructor
  · linarith only [one_side hh y x, change_slope hh x y, hy]
  · linarith only [one_side hh x y, hx, hy]

end TruthMines.Results.PlanarSlicing
