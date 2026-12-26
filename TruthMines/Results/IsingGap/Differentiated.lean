module

public import TruthMines.Results.IsingGap.BiasMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Discrete product rule for the interaction term. The multiplier of a
differentiated bias can be bounded in terms of a single bond. -/

@[expose] public noncomputable section

open scoped Classical
open scoped symmDiff
open Finset
namespace TruthMines.Results.IsingGap

variable {V : Type*} [Fintype V] [DecidableEq V]

variable {J : Bonds V} {W : Weight V}

private theorem reflected (hJ : Ferromagnetic J)
    (hW : Controlled J W) (k i : V) (f : Obs V) :
    mass W (refl i (multiplier J k) * f) ≤ 1 / 10 * mass W f := by
  have hh := multiplier_small hJ hW k (refl i f)
  rw [mass_refl W i f, ← mass_refl W i (multiplier J k * refl i f)] at hh
  have he : refl i (multiplier J k * refl i f) = refl i (multiplier J k) * f := by
    ext x; simp [refl]
  rwa [he] at hh

theorem bias_change (hJ : Ferromagnetic J)
    (hW : Controlled J W) {k i : V} (hne : i ≠ k) (f : Obs V) :
    mass W (diff i (bias J k) * f) ≤ 2 * strength J k i * mass W f := by
  have he : bias J k * refl i (bias J k) = multiplier J k * refl i (multiplier J k) := by
    ext x
    simp only [multiplier, refl, Pi.mul_apply, spin_other hne]
    rw [mul_mul_mul_comm (spin k x), spin_sq, one_mul]
  have hb : mass W ((1 - bias J k * refl i (bias J k)) * f) ≤ 2 * mass W f := by
    rw [he, sub_mul, one_mul, mul_assoc]
    refine (mass_sub hW.nonneg _ _).trans ?_
    linarith [multiplier_small hJ hW k (refl i (multiplier J k) * f),
      reflected hJ hW k i f, mass_nonneg hW.nonneg f]
  have hs := hJ.strength_nonneg k i
  rw [diff_bias, smul_mul_assoc, mass_scale, abs_of_nonneg (by positivity)]
  have he' := div_le_self hs (show 1 ≤ 1 + strength J k i ^ 2 by simp [sq_nonneg])
  exact (mul_le_mul he' hb (mass_nonneg hW.nonneg _) hs).trans_eq (by ring)

theorem differentiated (hJ : Ferromagnetic J)
    (hW : Controlled J W) (k i : V) (f : Obs V) :
    mass W (diff i (bias J k * diff k f)) ≤
      1 / 10 * mass W (part k (diff i f)) + 2 * strength J k i * mass W (diff k f) := by
  by_cases he : i = k
  · subst k
    have hz : diff i (bias J i * diff i f) = 0 := by
      ext x
      simp [diff_apply i (bias J i * diff i f), hJ.bias_flip]
    have hs : strength J i i = 0 := by simp [strength, hJ.diag]
    rw [hz, hs, mul_zero, zero_mul, add_zero, show mass W 0 = 0 by simp [mass, coeff]]
    exact mul_nonneg (by norm_num) (mass_nonneg hW.nonneg _)
  rw [diff_product, diff_diff]
  refine (mass_add hW.nonneg _ _).trans (add_le_add ?_ ?_)
  · let g := part k (diff i f)
    have ht : avg i (bias J k) * diff k (diff i f) =
        (2⁻¹ : ℝ) • (multiplier J k * g + refl i (multiplier J k) * g) := by
      ext x
      simp only [avg, diff_apply k (diff i f), multiplier, Pi.mul_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, refl, spin_other he, g, part]
      ring
    rw [ht, mass_scale, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
    change _ ≤ 1 / 10 * mass W g
    linarith [mass_add hW.nonneg (multiplier J k * g) (refl i (multiplier J k) * g),
      multiplier_small hJ hW k g, reflected hJ hW k i g]
  · exact (bias_change hJ hW he _).trans (mul_le_mul_of_nonneg_left
      (mass_avg hW.nonneg i (diff k f)) (mul_nonneg (by norm_num) (hJ.strength_nonneg _ _)))

end TruthMines.Results.IsingGap
