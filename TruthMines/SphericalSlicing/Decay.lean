module

public import TruthMines.SphericalSlicing.Profile

/-!
# Integrable first moment of the reconstruction profile
-/

@[expose] public section

open Set Metric MeasureTheory Real ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SphericalSlicing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def major (k : ℕ) (s : ℝ) := (s^2)^k * exp (-1 * s^2)

private lemma major_integrable (k : ℕ) : Integrable (major k) := by
  unfold major
  simpa only [major, ← pow_mul, Real.rpow_natCast] using
    integrable_rpow_mul_exp_neg_mul_sq zero_lt_one
      (s := ((2*k : ℕ) : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) (2*k)])

private lemma decay_aux (k : ℕ) (u : ℝ) :
    √(1+u^2) * profile k 0 u ≤ ((∫ t, major k t) / √π) * ((1+u^2)^k)⁻¹ := by
  let q := √(1 + u^2)
  have hq : 0 < q := by unfold q; positivity
  have he : q^2 = 1+u^2 := sq_sqrt (by positivity)
  have hl (s : ℝ) :
      weight k 0 u (q⁻¹ * s) ≤ major k s * ((1+u^2)^k)⁻¹ := by
    have hs : -((↑(0:ℕ):ℝ)+1+u^2) * (q⁻¹ * s)^2 = -1 * s^2 := by
      rw [Nat.cast_zero, zero_add, ← he]
      field_simp
    have hm : 1 - exp (-(q⁻¹ * s)^2) ≤ (q⁻¹*s)^2 := by
      linarith [Real.add_one_le_exp (-(q⁻¹*s)^2)]
    rw [weight, hs]
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (sub_nonneg.mpr (exp_le_one_iff.mpr (by nlinarith))) hm k) (exp_pos _).le) ?_
    rw [major, mul_pow, inv_pow, he, mul_pow, inv_pow]
    exact le_of_eq (by ring)
  have hi := (major_integrable k).mul_const (((1+u^2)^k)⁻¹)
  have hj : Integrable (fun s => weight k 0 u (q⁻¹ * s)) := by
    refine hi.mono' (by unfold weight; fun_prop) (ae_of_all _ fun s => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (weight_nonneg ..)]
    exact hl s
  have H := integral_mono hj hi hl
  have hc := Measure.integral_comp_smul volume (weight k 0 u) q⁻¹
  simp only [smul_eq_mul, Module.finrank_self, pow_one, inv_inv, abs_of_pos hq] at hc
  rw [hc, integral_mul_const] at H
  rw [profile, ← mul_div_assoc, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right H (by positivity)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma integrable_decay {k : ℕ} (hk : Module.finrank ℝ E < 2*k) :
    Integrable (fun x : E => ((1+‖x‖^2)^k)⁻¹) := by
  have ht : (Module.finrank ℝ E : ℝ) < 2*(k:ℝ) := by exact_mod_cast hk
  refine (integrable_rpow_neg_one_add_norm_sq ht).congr (ae_of_all _ fun x => ?_)
  dsimp only
  rw [show -(2*(k:ℝ))/2 = -(k:ℝ) by ring, Real.rpow_neg (by positivity), Real.rpow_natCast]

lemma profile_moments {k : ℕ} (hk : Module.finrank ℝ E < 2*k) :
    Integrable (fun x : E => profile k 0 ‖x‖) ∧
    Integrable (fun x : E => ‖x‖ * profile k 0 ‖x‖) := by
  have hi := integrable_decay hk
  have hb := hi.const_mul ((∫ t, major k t) / √π)
  constructor
  · refine hb.mono' (by apply Measurable.aestronglyMeasurable; fun_prop) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (profile_pos ..)]
    exact le_trans (le_mul_of_one_le_left (profile_pos ..).le
      (Real.one_le_sqrt.mpr (by nlinarith))) (decay_aux k ‖x‖)
  · refine hb.mono' (by apply Measurable.aestronglyMeasurable; fun_prop) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (profile_pos ..).le)]
    exact le_trans (mul_le_mul_of_nonneg_right (Real.le_sqrt (norm_nonneg _)
      (by positivity) |>.mpr (by linarith)) (profile_pos ..).le) (decay_aux k ‖x‖)

end TruthMines.SphericalSlicing
