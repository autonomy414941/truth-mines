module

public import TruthMines.Results.NewtonResistance.AdmissibleTrial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A polynomial lower estimate for the local saving. The exact numerator
of the Taylor error is a⁴ − 4ab² − b⁴, up to a factor four. In particular
the cost for changing the radial slope has the opposite sign from the
benefit of the tangential component. -/

@[expose] public noncomputable section

open scoped Classical
open scoped Real
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace ComplexConjugate
namespace TruthMines.Results.NewtonResistance

def quadratic (a b : ℝ) := 1 / 2 + a / 2 + (b ^ 2 - a ^ 2) / 4

variable {L a b p d N : ℝ}

theorem gain_quadratic (hL : 0 ≤ L) (hL' : L ≤ 1) (ha : a ≤ 2 * L)
    (hb : |b| ≤ 2 * L) (hp : p ^ 2 = (1 + a) ^ 2 + b ^ 2) :
    quadratic a b - 12 * L ^ 3 ≤ gain p := by
  have hb' : b ^ 2 ≤ 4 * L ^ 2 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [sq_abs] at hh
    linarith
  have he : a * b ^ 2 ≤ 8 * L ^ 3 := by
    linarith [mul_le_mul ha hb' (sq_nonneg _) (by positivity)]
  have he' : b ^ 4 ≤ 16 * L ^ 3 := by
    linarith [pow_le_pow_left₀ (sq_nonneg _) hb' 2,
      mul_le_mul_of_nonneg_right hL' (show 0 ≤ L ^ 3 by positivity)]
  rw [gain, le_div_iff₀ (by positivity : 0 < 1 + p ^ 2), hp, quadratic]
  linarith [show 0 ≤ a ^ 4 by positivity,
    show 0 ≤ L ^ 3 * ((1 + a) ^ 2 + b ^ 2) by positivity]

theorem frequency_window (hd : 0 ≤ d) (hd' : d ≤ L) (hN : 0 ≤ N) (hn : N * L ≤ 6) :
    N * window L d ≤ 3 / 2 * L := by
  linarith [mul_le_mul_of_nonneg_left (window_bounds hd hd').2 hN,
    mul_le_mul_of_nonneg_right hn (hd.trans hd')]

variable {x c : ℂ} {n : ℕ}

theorem trial_gain (hL : 0 ≤ L) (hL' : L ≤ 1 / 2) (hn : (n : ℝ) * L ≤ 6)
    (hc : ‖c‖ ≤ 1 / 1000) (hx : x ∈ disk) (hr : 1 - L < ‖x‖) :
    quadratic (shift L n c x) (transverse L n c x) - 12 * L ^ 3 ≤
      gain (speed (trial L n c) x) := by
  have hx' : 0 < ‖x‖ := by linarith
  have hd : 0 ≤ depth L x := sub_nonneg.mpr hr.le
  have hd' : depth L x ≤ L := by unfold depth; linarith [mem_disk.mp hx]
  apply gain_quadratic hL (by linarith) _ _ (trial_speed hL hL' hn hc hx hr)
  · have hh := mul_le_mul (window_slope hd hd')
      ((mode_re n c hx').trans (show ‖c‖ ≤ 1 by linarith)) (abs_nonneg _) hL
    rw [← abs_mul] at hh
    unfold shift
    linarith [(abs_le.mp hh).1]
  · have hh := mul_le_mul (frequency_window hd hd' (Nat.cast_nonneg n) hn)
      ((mode_im n c hx').trans (show ‖c‖ ≤ 1 / 2 by linarith)) (abs_nonneg _) (by positivity)
    have hw := (window_bounds hd hd').1
    rw [transverse, abs_div, abs_neg, abs_mul, abs_mul, abs_of_nonneg hw, Nat.abs_cast,
      abs_of_nonneg hx'.le, div_le_iff₀ hx']
    nlinarith

end TruthMines.Results.NewtonResistance
