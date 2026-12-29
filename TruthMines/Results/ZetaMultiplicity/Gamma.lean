module

public import TruthMines.Results.ZetaMultiplicity.Asymptotic
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Gamma factors at large real part

The leading coefficient of `log Γ(x)` follows from convexity for the
upper bound and integration over a single unit interval for the lower
bound. The same integral controls the modulus in a half-plane.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Real Set Topology

namespace TruthMines.ZetaMultiplicity

theorem gamma_majorant {s : ℂ} (hs : 0 < s.re) : ‖Complex.Gamma s‖ ≤ Gamma s.re := by
  rw [Complex.Gamma_eq_integral hs, Complex.GammaIntegral, Gamma_eq_integral hs]
  apply (norm_integral_le_integral_norm _).trans_eq
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.one_re,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

theorem log_gamma_upper {x : ℝ} (hx : 1 < x) : log (Gamma x) ≤ scale x := by
  have hp := zero_lt_one.trans hx
  have h := (convexOn_iff_slope_mono_adjacent.mp convexOn_log_Gamma).2
    zero_lt_one (show 0 < x + 1 by linarith) hx (by linarith)
  simp only [Function.comp_apply, Gamma_one, log_one, sub_zero, Gamma_add_one hp.ne',
    log_mul hp.ne' (Gamma_pos_of_pos hp).ne', add_sub_cancel_left, add_sub_cancel_right,
    div_one] at h
  rw [div_le_iff₀ (sub_pos.mpr hx)] at h
  unfold scale
  linarith [log_pos hx]

private lemma gamma_lower {x : ℝ} (hx : 1 < x) :
    exp (-(x + 1)) * x ^ (x - 1) ≤ Gamma x := by
  have hp := zero_lt_one.trans hx
  have sub : Ioc x (x + 1) ⊆ Ioi 0 := fun _ h => hp.trans h.1
  have hi := GammaIntegral_convergent hp
  rw [Gamma_eq_integral hp]
  calc
    _ = ∫ _ in Ioc x (x + 1), exp (-(x + 1)) * x ^ (x - 1) := by
      rw [setIntegral_const, volume_real_Ioc_of_le (by linarith), add_sub_cancel_left, one_smul]
    _ ≤ ∫ t in Ioc x (x + 1), exp (-t) * t ^ (x - 1) := by
      apply setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Ioc]
                                                        exact ENNReal.ofReal_ne_top))
        (hi.mono_set sub) measurableSet_Ioc
      intro t ht
      exact mul_le_mul (exp_le_exp.mpr (neg_le_neg ht.2))
        (rpow_le_rpow hp.le ht.1.le (sub_nonneg.mpr hx.le)) (by positivity) (exp_pos _).le
    _ ≤ _ := by
      apply setIntegral_mono_set hi _ (Eventually.of_forall sub)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg (exp_pos _).le (rpow_nonneg (le_of_lt ht) _)

theorem log_gamma_lower {x : ℝ} (hx : 1 < x) : scale x - x * 3 ≤ log (Gamma x) := by
  have hp := zero_lt_one.trans hx
  have h := Real.log_le_log (by positivity) (gamma_lower hx)
  rw [log_mul (exp_pos _).ne' (rpow_pos_of_pos hp _).ne', log_exp, log_rpow hp] at h
  unfold scale
  linarith [log_le_sub_one_of_pos hp]

theorem gamma_limit : Tendsto (fun x => log (Gamma x) / scale x) atTop (𝓝 1) := by
  have hl := (tendsto_const_nhds (x := (1 : ℝ))).sub (linear_small 3)
  rw [sub_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop 1] with x hx
    have h := div_le_div_of_nonneg_right (log_gamma_lower hx) (scale_pos hx).le
    rwa [sub_div, div_self (scale_pos hx).ne'] at h
  · filter_upwards [eventually_gt_atTop 1] with x hx
    exact (div_le_one (scale_pos hx)).mpr (log_gamma_upper hx)

end TruthMines.ZetaMultiplicity
