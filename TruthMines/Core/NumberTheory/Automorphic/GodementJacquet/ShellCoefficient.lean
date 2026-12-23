/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.SpectralWeight
public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.RowShellSum

/-! Exact cancellation of the last-row shell mass and the determinant weight. -/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure NumberField
open scoped ENNReal
open TruthMines.Core.NumberTheory.Arith

namespace TruthMines.Core.NumberTheory.Automorphic.GodementJacquet

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K)

/-- The mass of a primitive row in the integral cube. -/
def primitiveRowMass (n : ℕ) : ℝ :=
  1 - ((v.asIdeal.absNorm : ℝ)⁻¹) ^ n

private theorem residueCard_one_lt : 1 < (v.asIdeal.absNorm : ℝ) := by
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v

private theorem residueCard_pos : 0 < (v.asIdeal.absNorm : ℝ) :=
  zero_lt_one.trans (residueCard_one_lt v)

private theorem residueCard_inv_le_one : (v.asIdeal.absNorm : ℝ)⁻¹ ≤ 1 := by
  let q : ℝ := (v.asIdeal.absNorm : ℝ)
  have hq : 1 ≤ q := (residueCard_one_lt v).le
  have hp : 0 < q := residueCard_pos v
  have hh := mul_le_mul_of_nonneg_left hq (inv_nonneg.mpr hp.le)
  simpa [inv_mul_cancel₀ hp.ne'] using hh

theorem primitiveRowMass_nonneg (n : ℕ) : 0 ≤ primitiveRowMass v n :=
  sub_nonneg.2 (pow_le_one₀ (inv_nonneg.mpr (residueCard_pos v).le)
    (residueCard_inv_le_one v))

/-- The actual shell mass as a real scalar. -/
theorem rowUnitProbability_shell_mass_real (n e : ℕ) :
    (rowUnitProbability v n (rowShell v n e)).toReal =
      ((v.asIdeal.absNorm : ℝ)⁻¹) ^ (e * n) * primitiveRowMass v n := by
  let x : ℝ := (v.asIdeal.absNorm : ℝ)⁻¹
  have hx : 0 ≤ x := inv_nonneg.mpr (residueCard_pos v).le
  have hpow :
      x ^ ((e + 1) * n) ≤ x ^ (e * n) := by
    rw [Nat.add_mul, one_mul, pow_add]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (pow_le_one₀ hx (residueCard_inv_le_one v) (n := n)) (pow_nonneg hx _)
  have hi : (v.asIdeal.absNorm : ℝ≥0∞)⁻¹ = ENNReal.ofReal x := by
    simp [x, ENNReal.ofReal_inv_of_pos (residueCard_pos v)]
  rw [rowUnitProbability_shell_mass, hi]
  simp_rw [← ENNReal.ofReal_pow hx]
  have hsub : ENNReal.ofReal (x ^ (e * n) - x ^ ((e + 1) * n)) =
      ENNReal.ofReal (x ^ (e * n)) - ENNReal.ofReal (x ^ ((e + 1) * n)) :=
    ENNReal.ofReal_sub _ (pow_nonneg hx _)
  rw [← hsub, ENNReal.toReal_ofReal (sub_nonneg.mpr hpow)]
  change x ^ (e * n) - x ^ ((e + 1) * n) = x ^ (e * n) * (1 - x ^ n)
  rw [Nat.add_mul, one_mul, pow_add, mul_sub, mul_one]

private theorem inverseResidue_power_cancel (n e : ℕ) :
    ((v.asIdeal.absNorm : ℝ)⁻¹) ^ (e * n) * (v.asIdeal.absNorm : ℝ) ^ (n * e) = 1 := by
  rw [Nat.mul_comm n e, ← mul_pow, inv_mul_cancel₀ (residueCard_pos v).ne', one_pow]

/-- Complex shell factor with the actual row probability. The geometric
ratio is the same parameter that appears in the Euler denominator. -/
theorem shellCoefficient_eq_geometric (n e : ℕ) (α : ℂˣ) (s : ℂ) :
    ((rowUnitProbability v n (rowShell v n e)).toReal : ℂ) *
      (shellWeight v n α s (e : ℤ) : ℂ) =
      (primitiveRowMass v n : ℂ) * (((α : ℂ) * (v.asIdeal.absNorm : ℂ) ^ (-s)) ^ e) := by
  rw [rowUnitProbability_shell_mass_real, shellWeight_nat]
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_natCast]
  have h := congrArg (fun a : ℝ => (a : ℂ)) (inverseResidue_power_cancel v n e)
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_natCast,
    Complex.ofReal_one] at h
  linear_combination ((primitiveRowMass v n : ℂ) *
      ((α : ℂ) * (v.asIdeal.absNorm : ℂ) ^ (-s)) ^ e) * h

/-- Its nonnegative analogue, used for Tonelli before exchanging complex
Bochner integrals. -/
theorem shellCoefficient_norm_eq_geometric (n e : ℕ) (α : ℂˣ) (s : ℂ) :
    rowUnitProbability v n (rowShell v n e) *
      ENNReal.ofReal ‖(shellWeight v n α s (e : ℤ) : ℂ)‖ =
      ENNReal.ofReal (primitiveRowMass v n) *
        (ENNReal.ofReal ‖(α : ℂ) * (v.asIdeal.absNorm : ℂ) ^ (-s)‖) ^ e := by
  have hm : rowUnitProbability v n (rowShell v n e) ≠ ∞ := measure_ne_top _ _
  rw [← ENNReal.ofReal_toReal hm, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (primitiveRowMass_nonneg v n)]
  congr 1
  rw [rowUnitProbability_shell_mass_real, shellWeight_nat, norm_mul, norm_pow, norm_pow]
  simp only [Complex.norm_natCast]
  linear_combination
    (primitiveRowMass v n * ‖(α : ℂ) * (v.asIdeal.absNorm : ℂ) ^ (-s)‖ ^ e) *
      inverseResidue_power_cancel v n e

end TruthMines.Core.NumberTheory.Automorphic.GodementJacquet
