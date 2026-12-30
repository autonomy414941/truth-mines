/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.BlackRingRigidity.Statement
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scalar geometry of the balanced ring Cartesian chart

These are the algebraic level identities of the specified ring coordinates.
In particular the missing ring is the zero of the discriminant square root,
not either rotational axis; the axial limit of the horizon-normalized
coordinate is `ν⁻¹`.
-/

@[expose] public noncomputable section

open Set
open scoped ContDiff
namespace TruthMines.Results.BlackRingRigidity

theorem u1_nonneg (x : E) : 0 ≤ u1 x := by
  unfold u1
  positivity

theorem u2_nonneg (x : E) : 0 ≤ u2 x := by
  unfold u2
  positivity

theorem sum_u_add_one_pos (x : E) : 0 < u1 x + u2 x + 1 := by
  linarith [u1_nonneg x, u2_nonneg x]

theorem sigma0_nonneg (x : E) : 0 ≤ sigma0 x :=
  Real.sqrt_nonneg _

theorem sigma0_sq (x : E) :
    sigma0 x ^ 2 = (u1 x + u2 x - 1) ^ 2 + 4 * u1 x :=
  Real.sq_sqrt (by have := u1_nonneg x; positivity)

theorem sigma0_sq_complement (x : E) :
    (u1 x + u2 x + 1) ^ 2 - sigma0 x ^ 2 = 4 * u2 x := by
  rw [sigma0_sq]
  ring

theorem sigma0_zero_iff (x : E) :
    sigma0 x = 0 ↔ u1 x = 0 ∧ u2 x = 1 := by
  constructor
  · intro h
    have hs := sigma0_sq x
    rw [h, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hs
    have hu : u1 x = 0 := by nlinarith [u1_nonneg x, sq_nonneg (u1 x + u2 x - 1)]
    rw [hu, zero_add, mul_zero, add_zero] at hs
    have he : u2 x - 1 = 0 := by
      exact (sq_eq_zero_iff.mp hs.symm)
    exact ⟨hu, by linarith⟩
  · rintro ⟨h1, h2⟩
    simp [sigma0, h1, h2]

theorem abs_sum_sub_one_le_sigma0 (x : E) :
    |u1 x + u2 x - 1| ≤ sigma0 x := by
  apply (sq_le_sq₀ (abs_nonneg _) (sigma0_nonneg x)).mp
  rw [sq_abs, sigma0_sq]
  linarith [u1_nonneg x]

theorem sigma0_le_sum_add_one (x : E) :
    sigma0 x ≤ u1 x + u2 x + 1 := by
  apply (sq_le_sq₀ (sigma0_nonneg x) (sum_u_add_one_pos x).le).mp
  linarith [sigma0_sq_complement x, u2_nonneg x]

theorem rho_nonneg {ν : ℝ} (hν : 0 < ν) (x : E) : 0 ≤ rho ν x :=
  div_nonneg (sigma0_nonneg x) (mul_pos hν (sum_u_add_one_pos x)).le

theorem rho_pos_iff {ν : ℝ} (hν : 0 < ν) (x : E) :
    0 < rho ν x ↔ 0 < sigma0 x := by
  unfold rho
  exact div_pos_iff_of_pos_right (mul_pos hν (sum_u_add_one_pos x))

theorem rho_le_inv {ν : ℝ} (hν : 0 < ν) (x : E) : rho ν x ≤ ν⁻¹ := by
  apply (div_le_iff₀ (mul_pos hν (sum_u_add_one_pos x))).mpr
  rw [← mul_assoc, inv_mul_cancel₀ hν.ne', one_mul]
  exact sigma0_le_sum_add_one x

theorem rho_eq_inv_iff {ν : ℝ} (hν : 0 < ν) (x : E) :
    rho ν x = ν⁻¹ ↔ u2 x = 0 := by
  have hsum := sum_u_add_one_pos x
  have hσ : rho ν x = ν⁻¹ ↔ sigma0 x = u1 x + u2 x + 1 := by
    unfold rho
    rw [div_eq_iff (mul_pos hν hsum).ne', ← mul_assoc, inv_mul_cancel₀ hν.ne', one_mul]
  rw [hσ]
  constructor
  · intro h
    have he := sigma0_sq_complement x
    rw [h, sub_self] at he
    linarith
  · intro h
    have hs := sigma0_sq_complement x
    rw [h, mul_zero] at hs
    apply le_antisymm (sigma0_le_sum_add_one x)
    apply (sq_le_sq₀ hsum.le (sigma0_nonneg x)).mp
    linarith

theorem rho_lt_inv_iff {ν : ℝ} (hν : 0 < ν) (x : E) :
    rho ν x < ν⁻¹ ↔ 0 < u2 x := by
  constructor
  · intro h
    have hu : u2 x ≠ 0 := fun he => h.ne ((rho_eq_inv_iff hν x).mpr he)
    exact lt_of_le_of_ne (u2_nonneg x) hu.symm
  · intro hu
    exact lt_of_le_of_ne (rho_le_inv hν x)
      (fun h => hu.ne' ((rho_eq_inv_iff hν x).mp h))

/-- The exact level equation, with the positive global denominator retained. -/
theorem rho_level_identity {ν : ℝ} (hν : 0 < ν) (x : E) :
    (rho ν x * (ν * (u1 x + u2 x + 1))) ^ 2 =
      (u1 x + u2 x + 1) ^ 2 - 4 * u2 x := by
  have hd := (mul_pos hν (sum_u_add_one_pos x)).ne'
  rw [rho, div_mul_cancel₀ _ hd]
  linarith [sigma0_sq_complement x]

@[simp] theorem u1_shift (t : ℝ) (x : E) : u1 (shift t x) = u1 x := by
  simp [u1, shift, e]

@[simp] theorem u2_shift (t : ℝ) (x : E) : u2 (shift t x) = u2 x := by
  simp [u2, shift, e]

@[simp] theorem sigma0_shift (t : ℝ) (x : E) : sigma0 (shift t x) = sigma0 x := by
  simp [sigma0]

@[simp] theorem rho_shift (ν t : ℝ) (x : E) : rho ν (shift t x) = rho ν x := by
  simp [rho]

theorem continuous_sigma0 : Continuous sigma0 := by
  unfold sigma0 u1 u2
  fun_prop

theorem continuous_rho {ν : ℝ} (hν : 0 < ν) : Continuous (rho ν) := by
  unfold rho
  apply continuous_sigma0.div (by unfold u1 u2; fun_prop)
  exact fun x => (mul_pos hν (sum_u_add_one_pos x)).ne'

theorem open_exterior {ν : ℝ} (hν : 0 < ν) : IsOpen (exterior ν) :=
  isOpen_lt continuous_const (continuous_rho hν)

theorem contDiffOn_sigma0 : ContDiffOn ℝ ∞ sigma0 {x : E | 0 < sigma0 x} := by
  unfold sigma0
  apply ContDiffOn.sqrt (by unfold u1 u2; fun_prop)
  intro x hx
  exact (sq_pos_of_pos hx).ne' ∘ (fun h => (sigma0_sq x).trans h)

end TruthMines.Results.BlackRingRigidity
