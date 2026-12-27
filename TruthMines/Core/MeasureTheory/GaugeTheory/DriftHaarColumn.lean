module

public import TruthMines.Core.MeasureTheory.GaugeTheory.DriftKernelExit
public import TruthMines.Core.MeasureTheory.GaugeTheory.DriftRadialMoment
public import TruthMines.Core.MeasureTheory.GaugeTheory.SU2DirectionalPin
public import TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.Haar
import Mathlib.Tactic

/-!
# Worst column in the actual SU(2) field integral

Shift an arbitrary spin field by a vector Y. The exact normalized
second moment is maximized at the field -Y.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.DriftHaar

open _root_.MeasureTheory SU2WilsonBessel DirectionalPin DriftRadial
open scoped RealInnerProductSpace

def tilt (H : Row) (g : SUN 2) : ℝ := Real.exp ⟪H, row g⟫

def mass (H : Row) : ℝ := ∫ g, tilt H g ∂sunHaar 2

theorem pole (H : Row) : ∃ u : SUN 2, ‖H‖ • row u = H := by
  by_cases h : H = 0
  · exact ⟨1, by simp [h]⟩
  obtain ⟨u, hu⟩ := row_surj (‖H‖⁻¹ • H) (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)])
  exact ⟨u, by rw [hu,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr h),one_smul]⟩

theorem reduceField (H : Row) :
    mass H = (2/Real.pi) * angularMoment 1 0 ‖H‖ := by
  obtain ⟨u,hu⟩ := pole H
  have e (g : SUN 2) : tilt H g = Real.exp (‖H‖ * halfTrace (g*u⁻¹)) := by
    unfold tilt
    conv_lhs => rw [← hu,real_inner_smul_left,row_inner]
  unfold mass
  simp_rw [e]
  rw [integral_mul_right_eq_self (fun g : SUN 2 => Real.exp (‖H‖ * halfTrace g)) u⁻¹,
    integral_halfTrace_sunHaar (fun x => Real.exp (‖H‖ * x)) (by fun_prop)]
  simp [angularMoment, angularWeight, mul_comm]

theorem pos (H : Row) : 0 < mass H := by
  rw [reduceField]
  exact mul_pos (by positivity) (angularMoment_zero_pos _ _)

theorem zero : mass 0 = 1 := by simp [mass, tilt]

theorem logField (H : Row) :
    Real.log (mass H) = Real.log (2/Real.pi) + radial 1 (‖H‖^2) := by
  rw [reduceField, Real.log_mul (by positivity) (angularMoment_zero_pos _ _).ne',
    radial,Real.sqrt_sq (norm_nonneg _)]

def second (H Y : Row) : ℝ := mass H * mass (H+Y+Y) / mass (H+Y)^2

theorem logSecond (H Y : Row) :
    Real.log (second H Y) = radial 1 (‖H‖^2) + radial 1 (‖H+Y+Y‖^2) -
      2 * radial 1 (‖H+Y‖^2) := by
  rw [second, Real.log_div (mul_pos (pos _) (pos _)).ne' (pow_pos (pos _) _).ne',
      Real.log_mul (pos _).ne' (pos _).ne',Real.log_pow, logField, logField, logField]
  push_cast
  ring

theorem cancel (Y : Row) : second (-Y) Y = mass Y ^ 2 := by
  have e : mass (-Y) = mass Y := by rw [reduceField,reduceField,norm_neg]
  simp only [second,e,neg_add_cancel,zero_add,zero,one_mul,div_one,sq]

theorem sharp (H Y : Row) : second H Y ≤ second (-Y) Y ∧
    second (-Y) Y ≤ Real.exp (‖Y‖^2/4) := by
  have h (K : Row) : 0 < second K Y := div_pos (mul_pos (pos _) (pos _)) (pow_pos (pos _) _)
  rw [← Real.log_le_log_iff (h H) (h (-Y)), ← Real.log_le_log_iff (h (-Y)) (Real.exp_pos _),
    logSecond, logSecond, Real.log_exp]
  simp only [neg_add_cancel, zero_add, norm_neg, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow]
  have a := parallelogram_law_with_norm ℝ (H+Y) Y
  rw [add_sub_cancel_right, add_comm (‖H+Y+Y‖^2)] at a
  have b := increment 1 (x := 0) le_rfl (sq_nonneg ‖Y‖)
  norm_num at b
  constructor
  · linarith only [worst 1 (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) a]
  · linarith only [b]

end TruthMines.Core.MeasureTheory.GaugeTheory.DriftHaar
