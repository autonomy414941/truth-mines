module

public import TruthMines.Results.NewtonResistance.Phases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Comparison with a quartic polynomial after including the polar area
factor. The benefit is the square of the frequency times the window,
and the cost is the square of the derivative of the window. -/

@[expose] public noncomputable section

open scoped Classical
open scoped Real
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace ComplexConjugate
namespace TruthMines.Results.NewtonResistance

def comparison (L N A d : ℝ) :=
  (1 - L + d) * (1 / 2 + d / 2) - d ^ 2 / 4 +
    A ^ 2 / 8 * ((N * window L d) ^ 2 - (L - 2 * d) ^ 2) - 12 * L ^ 3

private theorem weighted_square (b : ℝ) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    b ^ 2 ≤ r * (b / r) ^ 2 := by
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hr' (sq_nonneg b)]

private theorem compare {L d N A r : ℝ} (hL : 0 ≤ L) (hr : 0 < r) (hr' : r ≤ 1)
    (he : r = 1 - L + d) :
    comparison L N A d ≤ r * (1 / 2 + d / 2 - d ^ 2 / 4 +
      A ^ 2 / 8 * ((N * window L d / r) ^ 2 - (L - 2 * d) ^ 2) - 12 * L ^ 3) := by
  have hh : (N * window L d) ^ 2 - (L - 2 * d) ^ 2 ≤
      r * ((N * window L d / r) ^ 2 - (L - 2 * d) ^ 2) := by
    linarith [weighted_square (N * window L d) hr hr',
      mul_le_mul_of_nonneg_right hr' (sq_nonneg (L - 2 * d))]
  unfold comparison
  rw [← he]
  linarith [mul_le_mul_of_nonneg_left hh (sq_nonneg A),
    mul_le_mul_of_nonneg_right hr' (sq_nonneg d),
    mul_le_mul_of_nonneg_right hr' (show 0 ≤ L ^ 3 by positivity)]

def localGain (L : ℝ) (n : ℕ) (c x : ℂ) := gain (speed (trial L n c) x)

theorem mean_pointwise {L : ℝ} {n : ℕ} {c : ℂ} (hL : 0 ≤ L)
    (hL' : L ≤ 1 / 2) (hn : (n : ℝ) * L ≤ 6) (hc : ‖c‖ ≤ 1 / 1000)
    (x : ℂ) (hx : x ∈ disk) (hx' : 0 < ‖x‖) :
    rim L (comparison L n ‖c‖) ‖x‖ ≤ ‖x‖ * mean c (fun z => localGain L n z x) := by
  unfold rim
  split
  next hr =>
    have h : mean c (expansion L n x) - 12 * L ^ 3 ≤
        mean c (fun z => localGain L n z x) :=
      mean_shift_le fun z hz => trial_gain hL hL' hn (hz.trans_le hc) hx hr
    rw [mean_expansion L n c hx'] at h
    exact (compare hL hx' (mem_disk.mp hx).le (by ring)).trans (mul_le_mul_of_nonneg_left h hx'.le)
  next =>
    exact mul_nonneg hx'.le (mean_nonneg c fun _ => gain_nonneg _)

end TruthMines.Results.NewtonResistance
