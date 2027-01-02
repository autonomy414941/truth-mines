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
    rw [h]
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

/-- C-metric latitude and radial coordinates, as used in the fixed
Cartesian reference formula. -/
def ringXi (x : E) : ℝ := -(u1 x + u2 x - 1) * (1 / sigma0 x)

def ringEta (x : E) : ℝ := -(u1 x + u2 x + 1) * (1 / sigma0 x)

theorem ringXi_bounds {x : E} (h : 0 < sigma0 x) :
    -1 ≤ ringXi x ∧ ringXi x ≤ 1 := by
  have habs := abs_sum_sub_one_le_sigma0 x
  have haux := abs_le.mp habs
  unfold ringXi
  rw [mul_one_div]
  exact ⟨(le_div_iff₀ h).mpr (by linarith [haux.2]),
    (div_le_iff₀ h).mpr (by linarith [haux.1])⟩

theorem ringEta_le_neg_one {x : E} (h : 0 < sigma0 x) :
    ringEta x ≤ -1 := by
  unfold ringEta
  rw [mul_one_div]
  apply (div_le_iff₀ h).mpr
  linarith [sigma0_le_sum_add_one x]

theorem ring_eta_relation {ν : ℝ} (hν : 0 < ν) {x : E}
    (hx : 0 < rho ν x) : 2 * ν * ringEta x = -(2 / rho ν x) := by
  have hs := (rho_pos_iff hν x).mp hx
  have hsum := sum_u_add_one_pos x
  unfold rho ringEta
  field_simp [hν.ne', hs.ne', hsum.ne']

theorem ring_fx_bounds {ν : ℝ} (hν : 0 < ν) {x : E}
    (hx : 0 < sigma0 x) :
    (1 - ν)^2 ≤ 1 + 2*ν*ringXi x + ν^2 ∧
      1 + 2*ν*ringXi x + ν^2 ≤ (1+ν)^2 := by
  obtain ⟨hlo,hhi⟩ := ringXi_bounds hx
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hlo hν.le,
    mul_le_mul_of_nonneg_left hhi hν.le]

theorem reference_stationary (ν t : ℝ) (x : E) :
    reference ν (shift t x) = reference ν x := by
  ext i j
  have h1 : shift t x 1 = x 1 := by simp [shift, e]
  have h2 : shift t x 2 = x 2 := by simp [shift, e]
  have h3 : shift t x 3 = x 3 := by simp [shift, e]
  have h4 : shift t x 4 = x 4 := by simp [shift, e]
  simp only [reference, u1_shift, u2_shift, sigma0_shift, h1, h2, h3, h4]

theorem reference_symmetric (ν : ℝ) (x : E) :
    (reference ν x).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, reference]
  ring

theorem reference_time_component (ν : ℝ) (x : E) :
    reference ν x 0 0 =
      -(1 + 2 * ν * ringEta x + ν ^ 2) / (1 + 2 * ν * ringXi x + ν ^ 2) := by
  simp [reference, ringXi, ringEta, e]

/-- The outer shell has a uniform timelike margin; the statement does
not assert that this whole shell is near Minkowski. -/
theorem reference_outer_timelike {ν : ℝ} (hν : 0 < ν) (hν1 : ν < 1)
    {x : E} (hx : 4 / (1 + ν)^2 ≤ rho ν x) :
    reference ν x 0 0 ≤ -(1-ν)^2 / (2*(1+ν)^2) := by
  have hc : 0 < (1+ν)^2 := by positivity
  have hr : 0 < rho ν x := (div_pos (by norm_num) hc).trans_le hx
  have hs := (rho_pos_iff hν x).mp hr
  have hcut := (div_le_iff₀ hc).mp hx
  have h2 : 2 / rho ν x ≤ (1+ν)^2 / 2 := by
    apply (div_le_iff₀ hr).mpr
    nlinarith [hcut]
  have hre := ring_eta_relation hν hr
  have hfy : (1-ν)^2 / 2 ≤ 1+2*ν*ringEta x+ν^2 := by
    rw [hre]
    nlinarith
  obtain ⟨hfxL,hfxU⟩ := ring_fx_bounds hν hs
  have hfx : 0 < 1+2*ν*ringXi x+ν^2 :=
    (sq_pos_of_pos (sub_pos.mpr hν1)).trans_le hfxL
  rw [reference_time_component]
  apply (div_le_iff₀ hfx).mpr
  have hm : 0 ≤ (1-ν)^2 / (2*(1+ν)^2) := by positivity
  have hp := mul_le_mul_of_nonneg_left hfxU hm
  have he : (1-ν)^2 / (2*(1+ν)^2) * (1+ν)^2 = (1-ν)^2/2 := by
    field_simp [hc.ne']
  rw [he] at hp
  rw [neg_div]
  nlinarith [hp,hfy]

end TruthMines.Results.BlackRingRigidity
