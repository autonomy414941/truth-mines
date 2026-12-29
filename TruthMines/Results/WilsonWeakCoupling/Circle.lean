module

public import TruthMines.Results.WilsonWeakCoupling.Chord
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# One-parameter subgroups and their chord speed
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.WilsonWeakCoupling

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory SU2WilsonBessel
open scoped Quaternion
open Real

/-- A direction in the imaginary quaternions. -/
structure Pole where
  u : ℍ
  pure : u.re = 0
  unit : ‖u‖ = 1

theorem decompose (z : ℍ) : z.re • (1:ℍ) + z.im = z := by
  rw [← Quaternion.coe_mul_eq_smul, mul_one, Quaternion.re_add_im]

private theorem orthogonal (a b : ℝ) (z : ℍ) (hz : z.re = 0) :
    ‖a • (1:ℍ) + b • z‖^2 = a^2 + b^2 * ‖z‖^2 := by
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, Quaternion.inner_def,
    one_mul, Quaternion.re_star, hz, norm_smul, norm_smul, norm_one, mul_one,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, mul_pow, sq_abs]
  ring

theorem re_im_sq (U : SUN 2) : (quat U).re^2 + ‖(quat U).im‖^2 = 1 := by
  have h := orthogonal (quat U).re 1 (quat U).im (Quaternion.re_im _)
  rw [one_smul, decompose, quat_norm, one_pow, one_mul] at h
  exact h.symm

namespace Pole

variable (e : Pole)

private theorem quat_sq : e.u * e.u = -1 := by
  rw [← pow_two, Quaternion.sq_eq_neg_normSq.mpr e.pure,
    Quaternion.normSq_eq_norm_mul_self, e.unit, one_mul, Quaternion.coe_one]

theorem circle_norm (t : ℝ) : ‖cos t • (1:ℍ) + sin t • e.u‖ = 1 := by
  have h := orthogonal (cos t) (sin t) e.u e.pure
  rw [e.unit, one_pow, mul_one, cos_sq_add_sin_sq] at h
  nlinarith [norm_nonneg (cos t • (1:ℍ) + sin t • e.u)]

def atAngle (t : ℝ) : SUN 2 :=
  unquat (cos t • (1:ℍ) + sin t • e.u) (e.circle_norm t)

theorem coords (t : ℝ) : quat (e.atAngle t) = cos t • (1:ℍ) + sin t • e.u :=
  quat_unquat _ _

@[simp] theorem zero : e.atAngle 0 = 1 := by
  apply quat_inj
  simp [coords]

theorem mul (t s : ℝ) : e.atAngle t * e.atAngle s = e.atAngle (t+s) := by
  apply quat_inj
  rw [quat_mul, coords, coords, coords, cos_add, sin_add]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, e.quat_sq,
    smul_neg, smul_smul, sub_smul, add_smul, smul_add,
    mul_comm (cos s) (cos t), mul_comm (cos s) (sin t), mul_comm (sin s) (sin t),
    mul_comm (sin s) (cos t)]
  abel

theorem commute (s t : ℝ) : e.atAngle s * e.atAngle t = e.atAngle t * e.atAngle s := by
  rw [mul, mul, add_comm]

theorem pow (t : ℝ) (n : ℕ) : e.atAngle t ^ n = e.atAngle (n*t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, mul, Nat.cast_succ, add_mul, one_mul]

theorem neg (t : ℝ) : e.atAngle (-t) = (e.atAngle t)⁻¹ := by
  symm
  exact inv_eq_of_mul_eq_one_right (by rw [mul, add_neg_cancel, zero])

theorem lip (t s : ℝ) : chord (e.atAngle t) (e.atAngle s) ≤ |t-s| := by
  apply le_of_sq_le_sq _ (abs_nonneg _)
  rw [chord_sq, ← neg, mul, halfTrace_eq, coords, Quaternion.re_add, Quaternion.re_smul,
    Quaternion.re_one, Quaternion.re_smul, e.pure, smul_eq_mul, smul_eq_mul, mul_one, mul_zero,
    add_zero, sq_abs, ← sub_eq_add_neg]
  let a := (t-s)/2
  have h₁ : sin a ^ 2 ≤ a^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_sin_le_abs (x := a)) 2
  have h₂ : cos (t-s) = 2 * cos a ^ 2 - 1 := by
    simpa only [a, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] using cos_two_mul a
  have h₃ : 4*a^2 = (t-s)^2 := by unfold a; ring
  linarith only [h₁, h₂, h₃, cos_sq_add_sin_sq a]

theorem near_one (t : ℝ) : chord (e.atAngle t) 1 ≤ |t| := by
  simpa using e.lip t 0

end Pole

/-- Polar decomposition, including the two central elements. -/
theorem polar (z : ℍ) (hz : z.re = 0) : ∃ e : Pole, z = ‖z‖ • e.u := by
  by_cases h : z = 0
  · let v : ℍ := ⟨0,1,0,0⟩
    have hn : ‖v‖ = 1 := by
      have hsq : Quaternion.normSq v = 1 := by simp [v, Quaternion.normSq_def]
      rw [Quaternion.normSq_eq_norm_mul_self] at hsq
      nlinarith [norm_nonneg v]
    exact ⟨⟨v,rfl,hn⟩, by simp [h]⟩
  · have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr h
    exact ⟨⟨‖z‖⁻¹ • z, by simp [hz], by rw [norm_smul_of_nonneg (by positivity),
      inv_mul_cancel₀ hn]⟩, (smul_inv_smul₀ hn z).symm⟩

theorem angle_data (U : SUN 2) :
    ∃ t : ℝ, |t| ≤ 4 ∧ cos t = (quat U).re ∧ sin t = ‖(quat U).im‖ := by
  have h := re_im_sq U
  have he : 1 - (quat U).re ^ 2 = ‖(quat U).im‖ ^ 2 := by linarith
  refine ⟨arccos (quat U).re, ?_, cos_arccos ?_ ?_, ?_⟩
  · rw [abs_of_nonneg (arccos_nonneg _)]
    exact (arccos_le_pi _).trans pi_lt_four.le
  · nlinarith [sq_nonneg ‖(quat U).im‖]
  · nlinarith [sq_nonneg ‖(quat U).im‖]
  · rw [sin_arccos, he, sqrt_sq (norm_nonneg _)]

theorem circle_through (U : SUN 2) : ∃ (e : Pole) (t : ℝ), |t| ≤ 4 ∧ e.atAngle t = U := by
  obtain ⟨e,he⟩ := polar (quat U).im (Quaternion.re_im _)
  obtain ⟨t, ht, h₁, h₂⟩ := angle_data U
  refine ⟨e,t,ht,quat_inj ?_⟩
  rw [e.coords, h₁, h₂, ← he, decompose]

end TruthMines.WilsonWeakCoupling
