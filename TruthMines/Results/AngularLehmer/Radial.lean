module

public import TruthMines.Results.AngularLehmer.Escape
public import TruthMines.Core.NumberTheory.MahlerMeasure.LogarithmicKernel

/-!
# A contractive transfer to the arguments of the roots
-/

@[expose] public noncomputable section

namespace TruthMines.Results.AngularLehmer

open scoped Classical ComplexConjugate
open Finset PowerSeries Core.NumberTheory.MahlerMeasure.SeriesFilter

open Core.NumberTheory.MahlerMeasure.LogKernel (phase phase_norm)

/-- Average an inner factor with 1. Its zero is at the projected point
and the modulus of its constant is the arithmetic mean of 1 and the radius. -/
def project (b : ℂ) : Series :=
  C (1/2:ℂ) * (1 - C (-phase b) * discFactor (conj b))

variable {b : ℂ}

theorem project_contractive (hb : b ≠ 0) (hle : ‖b‖ ≤ 1) : Contractive (project b) := by
  intro d v
  have hc := contractive_discFactor (b := conj b) (by rwa [Complex.norm_conj]) d v
  rw [project,mul_assoc,sub_mul,one_mul,mul_assoc,energy_C_mul]
  have h := energy_sub d v (C (-phase b) * (discFactor (conj b) * v))
  rw [energy_C_mul,norm_neg,phase_norm hb] at h
  norm_num [norm_div] at h ⊢
  linarith

theorem radius_times_phase (hb : b ≠ 0) : (‖b‖:ℂ) * phase b = b :=
  mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hb))

theorem phase_times_conj (hb : b ≠ 0) : phase b * conj b = (‖b‖:ℂ) := by
  rw [phase,div_mul_eq_mul_div,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow,
    sq,mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hb))]

theorem project_constant (hb : b ≠ 0) :
    ‖constantCoeff (project b)‖ = (1 + ‖b‖) / 2 := by
  have he : constantCoeff (project b) = ↑((1 + ‖b‖) / 2) := by
    simp [project,phase_times_conj hb]; ring
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]

private theorem project_ray (hb : b ≠ 0) :
    project b * ray b = C ((1 + (‖b‖:ℂ)) / 2) * ray (phase b) := by
  have hd : discFactor (conj b) * ray b = C (conj b) - X := by
    simpa using discFactor_ray (conj b)
  rw [project,mul_assoc,sub_mul,one_mul,mul_assoc,hd,
    show (1 + (‖b‖:ℂ)) / 2 = 1/2 * (1 + (‖b‖:ℂ)) by ring,map_mul,map_add,map_one,map_neg,
    ray,ray]
  have h₁ := congrArg (C (R := ℂ)) (radius_times_phase hb)
  have h₂ := congrArg (C (R := ℂ)) (phase_times_conj hb)
  rw [map_mul] at h₁ h₂
  linear_combination C (1/2:ℂ) * (X * h₁ + h₂)

theorem project_log (hb : b ≠ 0) :
    project b * (moment (phase b) - moment b) = -euler (project b) := by
  have h := project_ray hb
  have h' := congrArg euler h
  let c : ℂ := (1 + (‖b‖:ℂ)) / 2
  rw [euler_mul,euler_mul,show euler (C c) = 0 by simp [euler]] at h'
  apply cancel_ray (a := b)
  linear_combination moment (phase b) * h + C c * ray_log (phase b) - project b * ray_log b + h'

end TruthMines.Results.AngularLehmer
