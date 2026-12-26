module

public import TruthMines.Results.FesenkoCentralZeros.Statement.Completion
public import TruthMines.Results.FesenkoCentralZeros.EulerProduct
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Comparing the right edge of the strip with the interior Euler point
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.FesenkoCentralZeros

open Filter Finset
open scoped Classical Topology

open MeasureTheory Complex NumberField

private theorem gamma_five {z : ℂ} (hz : z.re = 5) : ‖Gamma z‖ ≤ 24 := by
  have hp : 0 < z.re := by linarith
  rw [Gamma_eq_integral hp, GammaIntegral]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  calc
    _ = Real.Gamma z.re := by
      rw [Real.Gamma_eq_integral hp]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      simp only [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        norm_cpow_eq_rpow_re_of_pos (show 0 < x from hx), sub_re, one_re]
    _ = 24 := by
      rw [hz, show (5 : ℝ) = ↑(4 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num [Nat.factorial]

private theorem gamma_three : ‖Gamma 3‖ = 2 := by
  rw [show (3 : ℂ) = ↑(2 : ℕ) + 1 by norm_num, Gamma_nat_eq_factorial]
  norm_num [Nat.factorial]

variable {K : Type*} [Field K] [NumberField K]
  {W : WeierstrassCurve K} {A : ℝ} {F : ℂ → ℂ}

private theorem norm_completed (hA : 0 < A) (hf : IsCompletion W A F)
    {z : ℂ} (hz : 3 ≤ z.re) :
    ‖F z‖ = A^z.re * (‖Gamma z‖ / (2*Real.pi)^z.re)^(Module.finrank ℚ K) * ‖W.LSeries z‖ := by
  rw [hf.2.1 z (by linarith), eulerCompletion, completionWeight, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hA,
    norm_pow, norm_div, norm_cpow_eq_rpow_re_of_pos (by positivity)]

private theorem interior (hA : 0 < A) (hf : IsCompletion W A F) :
    A^3 * (2 / (2*Real.pi)^3)^(Module.finrank ℚ K) ≤
    ‖F 3‖ * 2^(2 * Module.finrank ℚ K) := by
  have h : (3 : ℂ).re = 3 := by norm_num
  rw [norm_completed hA hf h.ge, h, gamma_three, Real.rpow_ofNat, Real.rpow_ofNat]
  rw [mul_assoc]
  exact le_mul_of_one_le_right (by positivity) (series_estimates W h.ge).2

theorem interior_ne (hA : 0 < A) (hf : IsCompletion W A F) : F 3 ≠ 0 := by
  intro he
  have h := interior hA hf
  rw [he, norm_zero, zero_mul] at h
  exact (show 0 < A^3 * (2 / (2*Real.pi)^3)^(Module.finrank ℚ K) by positivity).not_ge h

theorem edge (hA : 0 < A) (hf : IsCompletion W A F)
    (z : ℂ) (hz : z.re = 5) :
    ‖F z‖ ≤ ‖F 3‖ * (A^2 * 2^(4 * Module.finrank ℚ K)) := by
  have hs : 3 ≤ z.re := by linarith
  let d := Module.finrank ℚ K
  have hγ : ‖Gamma z‖ / (2*Real.pi)^5 ≤ 2 / (2*Real.pi)^3 := by
    rw [show (2*Real.pi)^5 = (2*Real.pi)^2 * (2*Real.pi)^3 by ring, ← div_div]
    gcongr
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.two_le_pi, gamma_five hz]
  rw [norm_completed hA hf hs, hz, Real.rpow_ofNat, Real.rpow_ofNat]
  calc
    _ ≤ A^5 * (2 / (2*Real.pi)^3)^d * 2^(2*d) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hγ d)
        (by positivity)) (series_estimates W hs).1 (norm_nonneg _) (by positivity)
    _ = (A^3 * (2 / (2*Real.pi)^3)^d) * (A^2 * 2^(2*d)) := by ring
    _ ≤ (‖F 3‖ * 2^(2*d)) * (A^2 * 2^(2*d)) :=
      mul_le_mul_of_nonneg_right (interior hA hf) (by positivity)
    _ = _ := by
      rw [show 4 * Module.finrank ℚ K = 2*d + 2*d by unfold d; ring, pow_add]
      ring

end TruthMines.Results.FesenkoCentralZeros
