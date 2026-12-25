module

public import TruthMines.Results.NewtonResistance.Turning
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A variable-frequency mode on the annulus. Its complex coefficient
encodes both the amplitude and the choice of phase. -/

@[expose] public noncomputable section

open scoped Classical
open scoped Real
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace ComplexConjugate
namespace TruthMines.Results.NewtonResistance

def mode (n : ℕ) (c x : ℂ) := c * direction x ^ n

variable {x y : ℂ}

theorem mode_norm (n : ℕ) (c : ℂ) (hx : 0 < ‖x‖) : ‖mode n c x‖ = ‖c‖ := by
  rw [mode, norm_mul, norm_pow, direction_unit hx, one_pow, mul_one]

theorem mode_re (n : ℕ) (c : ℂ) (hx : 0 < ‖x‖) : |(mode n c x).re| ≤ ‖c‖ :=
  (Complex.abs_re_le_norm _).trans_eq (mode_norm n c hx)

theorem mode_im (n : ℕ) (c : ℂ) (hx : 0 < ‖x‖) : |(mode n c x).im| ≤ ‖c‖ :=
  (Complex.abs_im_le_norm _).trans_eq (mode_norm n c hx)

private theorem mode_rotate (n : ℕ) (c : ℂ) (hx : 0 < ‖x‖) (y : ℂ) :
    mode n c y = mode n c x * turn x y ^ n := by
  have he : direction x * turn x y = direction y := by
    rw [turn, mul_left_comm, direction_cancel hx, mul_one]
  rw [mode, mode, mul_assoc, ← mul_pow, he]

theorem mode_first (n : ℕ) (c : ℂ) (hx : 1 / 2 ≤ ‖x‖) (hy : 1 / 2 ≤ ‖y‖) :
    |(mode n c y).re - (mode n c x).re| ≤ 2 * ‖c‖ * n * ‖y - x‖ := by
  have hx' : 0 < ‖x‖ := by linarith
  rw [← Complex.sub_re, mode_rotate n c hx', ← mul_sub_one]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, mode_norm n c hx']
  linarith [mul_le_mul_of_nonneg_left (turn_first hx hy n) (norm_nonneg c)]

theorem mode_second (n : ℕ) (c : ℂ) (hx : 1 / 2 ≤ ‖x‖) (hy : 1 / 2 ≤ ‖y‖) :
    |(mode n c y).re - (mode n c x).re +
      (n : ℝ) * (mode n c x).im * ((offset x y).im / ‖x‖)| ≤
        10 * ‖c‖ * n ^ 2 * ‖y - x‖ ^ 2 := by
  let z := turn x y ^ n - 1 - (n : ℂ) * (((offset x y).im / ‖x‖ : ℝ) • Complex.I)
  have hx' : 0 < ‖x‖ := by linarith
  have he : (mode n c y).re - (mode n c x).re +
      (n : ℝ) * (mode n c x).im * ((offset x y).im / ‖x‖) =
      (mode n c x * z).re := by
    rw [mode_rotate n c hx' y]
    unfold z
    rw [mul_sub, mul_sub, mul_one, Complex.sub_re, Complex.sub_re]
    simp only [Complex.mul_re, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
      Complex.smul_re, Complex.smul_im, Complex.I_re, Complex.I_im, smul_eq_mul]
    ring
  rw [he]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, mode_norm n c hx']
  unfold z
  linarith [mul_le_mul_of_nonneg_left (turn_second hx hy n) (norm_nonneg c)]

end TruthMines.Results.NewtonResistance
