module

public import TruthMines.Results.NewtonResistance.Model
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Radial and tangential coordinates. We work with complex directions
instead of an angle, avoiding a choice of branch for the argument. -/

@[expose] public noncomputable section

open scoped Classical
open scoped Real
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace ComplexConjugate
namespace TruthMines.Results.NewtonResistance

def direction (x : ℂ) := ‖x‖⁻¹ • x

def offset (x y : ℂ) := (y - x) * conj (direction x)

def turn (x y : ℂ) := direction y * conj (direction x)

theorem coordinates (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]

variable {x y : ℂ}

theorem direction_unit (hx : 0 < ‖x‖) : ‖direction x‖ = 1 := by
  rw [direction, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hx.ne']

theorem direction_mul (hx : 0 < ‖x‖) : (‖x‖ : ℂ) * direction x = x := by
  rw [← Complex.real_smul, direction, smul_smul, mul_inv_cancel₀ hx.ne', one_smul]

theorem turn_unit (hx : 0 < ‖x‖) (hy : 0 < ‖y‖) : ‖turn x y‖ = 1 := by
  rw [turn, norm_mul, Complex.norm_conj, direction_unit hx, direction_unit hy, one_mul]

theorem offset_norm (hx : 0 < ‖x‖) (y : ℂ) : ‖offset x y‖ = ‖y - x‖ := by
  rw [offset, norm_mul, Complex.norm_conj, direction_unit hx, mul_one]

theorem direction_cancel (hx : 0 < ‖x‖) : direction x * conj (direction x) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, direction_unit hx, one_pow, Complex.ofReal_one]

theorem offset_turn (hx : 0 < ‖x‖) (hy : 0 < ‖y‖) :
    offset x y = (‖y‖ : ℂ) * turn x y - (‖x‖ : ℂ) := by
  have he : x * conj (direction x) = (‖x‖ : ℂ) := by
    calc
      _ = ((‖x‖ : ℂ) * direction x) * conj (direction x) := by rw [direction_mul hx]
      _ = _ := by rw [mul_assoc, direction_cancel hx, mul_one]
  rw [offset, sub_mul, he, turn, ← mul_assoc, direction_mul hy]

theorem offset_re (hx : 0 < ‖x‖) (hy : 0 < ‖y‖) :
    (offset x y).re = ‖y‖ * (turn x y).re - ‖x‖ := by
  rw [offset_turn hx hy, Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re]

theorem offset_im (hx : 0 < ‖x‖) (hy : 0 < ‖y‖) :
    (offset x y).im = ‖y‖ * (turn x y).im := by
  rw [offset_turn hx hy, Complex.sub_im, Complex.im_ofReal_mul, Complex.ofReal_im, sub_zero]

/-- Exact error term of the radial linearization. -/
theorem radius_error (hx : 0 < ‖x‖) (hy : 0 < ‖y‖) :
    ‖y - x‖ ^ 2 = (‖y‖ - ‖x‖) ^ 2 +
      2 * ‖x‖ * (‖y‖ - ‖x‖ - (offset x y).re) := by
  have h := coordinates (turn x y)
  rw [turn_unit hx hy] at h
  rw [← offset_norm hx y, coordinates, offset_re hx hy, offset_im hx hy]
  linarith [congrArg (fun z => ‖y‖ ^ 2 * z) h]

theorem radius_bounds (hx : 1 / 2 ≤ ‖x‖) (hy : 0 < ‖y‖) :
    0 ≤ ‖y‖ - ‖x‖ - (offset x y).re ∧
    ‖y‖ - ‖x‖ - (offset x y).re ≤ ‖y - x‖ ^ 2 := by
  have hx' : 0 < ‖x‖ := by linarith
  have h0 := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans_eq (turn_unit hx' hy))
  have hl : 0 ≤ ‖y‖ - ‖x‖ - (offset x y).re := by
    rw [offset_re hx' hy]
    linarith [mul_le_mul_of_nonneg_left h0 hy.le]
  exact ⟨hl, by linarith [radius_error hx' hy, sq_nonneg (‖y‖ - ‖x‖),
    mul_le_mul_of_nonneg_right hx hl]⟩

end TruthMines.Results.NewtonResistance
