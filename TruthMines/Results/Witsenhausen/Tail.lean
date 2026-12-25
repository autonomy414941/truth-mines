module

public import TruthMines.Results.Witsenhausen.Lattice
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Error cost of the Gaussian lattice decoder

On the tail starting at t = D/2 we dominate the quadratic times the density
by a simple exponential of slope −t/2. Integration gives a multiple of
D exp(−D²/8), with no extra power of D.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal

namespace TruthMines.Results.Witsenhausen

private def major (t : ℝ) : ℝ → ℝ :=
  (Ici t).indicator (fun z => 2 * t^2 * exp ((-t/2)*z))

private lemma major_nonneg (t z : ℝ) : 0 ≤ major t z :=
  indicator_nonneg (fun _ _ => by positivity) z

private lemma major_integrable {t : ℝ} (ht : 0 < t) : Integrable (major t) := by
  apply (integrable_indicator_iff measurableSet_Ici).mpr
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  exact (integrableOn_exp_mul_Ioi (by linarith : -t/2 < 0) t).const_mul _

private lemma major_integral {t : ℝ} (ht : 0 < t) :
    (∫ z, major t z) = 4 * t * exp (-(t^2)/2) := by
  unfold major
  rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi, integral_const_mul,
    integral_exp_mul_Ioi (by linarith : -t/2 < 0), show -t/2*t = -(t^2)/2 by ring]
  field_simp
  ring

private lemma quadratic_tail {z t : ℝ} (ht : 2 ≤ t) (hz : t ≤ z) :
    z^2 * exp (-(z^2)/2) ≤ t^2 * exp ((-t/2)*z) := by
  have he : z^2 ≤ t^2 * exp ((z^2 - t*z)/2) := by
    have hu : 4 ≤ t^2 := by nlinarith
    have hv : 0 ≤ z^2 - t*z := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp ((z^2-t*z)/2)) (sq_nonneg t),
      mul_le_mul_of_nonneg_right hu hv, sq_nonneg (z-t)]
  refine (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans (le_of_eq ?_)
  rw [mul_assoc, ← exp_add]
  congr 2
  ring

private lemma noise_bound {D : ℝ} (hd : 4 ≤ D) (z : ℝ) :
    gaussianPDFReal 0 1 z * (snap D z)^2 ≤ major (D/2) z + major (D/2) (-z) := by
  have hD : 0 < D := by linarith
  by_cases hn : |z| < D/2
  · rw [snap_zero hD hn, zero_pow (by decide : 2 ≠ 0), mul_zero]
    exact add_nonneg (major_nonneg _ _) (major_nonneg _ _)
  have ht := le_of_not_gt hn
  have hq : (snap D z)^2 ≤ 4*z^2 := by
    have hm : |z - snap D z| ≤ D/2 :=
      abs_le.mpr ⟨by linarith [(cell hD z).1], (cell hD z).2.le⟩
    have ha : |snap D z| ≤ 2*|z| := by
      have hb := abs_sub_le (snap D z) z 0
      rw [sub_zero, sub_zero, abs_sub_comm] at hb
      linarith
    have hb := pow_le_pow_left₀ (abs_nonneg _) ha 2
    rw [sq_abs, mul_pow, sq_abs] at hb
    linarith
  have he := quadratic_tail (by linarith : 2 ≤ D/2) ht
  rw [sq_abs] at he
  calc
    _ ≤ (1/2 * exp (-(z^2)/2)) * (4*z^2) := by
      rw [normal_formula, sub_zero]
      exact mul_le_mul (mul_le_mul_of_nonneg_right normal_factor_upper (exp_pos _).le)
        hq (sq_nonneg _) (by positivity)
    _ ≤ major (D/2) |z| := by
      rw [major, indicator_of_mem (show |z| ∈ Ici (D/2) from ht)]
      linarith only [he]
    _ ≤ _ := by
      rcases le_total 0 z with h|h
      · rw [abs_of_nonneg h]; exact le_add_of_nonneg_right (major_nonneg _ _)
      · rw [abs_of_nonpos h]; exact le_add_of_nonneg_left (major_nonneg _ _)

lemma lattice_risk {D : ℝ} (hd : 4 ≤ D) (t x : ℝ) :
    risk (lattice D t) (lattice D t x) ≤ ENNReal.ofReal (4 * D * exp (-(D^2)/8)) := by
  have hp : 0 < D := by linarith
  have ht : 0 < D/2 := by linarith
  rw [risk_noise (lattice_measurable D t)]
  simp_rw [lattice_error hp]
  have hm : Measurable (fun z => ENNReal.ofReal ((snap D z)^2)) :=
    ((snap_measurable D).pow_const _).ennreal_ofReal
  rw [normal_integral hm 0 one_ne_zero]
  calc
    _ ≤ ∫⁻ z, ENNReal.ofReal (major (D/2) z + major (D/2) (-z)) := by
      apply lintegral_mono
      intro z
      dsimp only
      rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
      exact ENNReal.ofReal_le_ofReal (noise_bound hd z)
    _ = _ := by
      have hi := major_integrable ht
      rw [← ofReal_integral_eq_lintegral_ofReal
        (f := fun z => major (D/2) z + major (D/2) (-z)) (hi.add hi.comp_neg)
        (ae_of_all _ (fun z => add_nonneg (major_nonneg _ _) (major_nonneg _ _)))]
      rw [integral_add hi hi.comp_neg, integral_neg_eq_self, major_integral ht]
      rw [show -((D / 2)^2) / 2 = -(D^2) / 8 by ring]
      congr 1
      ring

end TruthMines.Results.Witsenhausen
