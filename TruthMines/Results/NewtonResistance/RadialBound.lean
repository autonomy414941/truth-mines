module

public import TruthMines.Results.NewtonResistance.TraceIntegral
public import TruthMines.Results.NewtonResistance.RimIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An upper bound on the possible saving under rotational symmetry, accurate
through cubic order. We let the width of the finite-difference boundary
layer tend to zero independently of the height. -/

@[expose] public noncomputable section

open scoped Classical
open scoped Real
open MeasureTheory Set Metric Filter Topology
namespace TruthMines.Results.NewtonResistance

variable {L e : ℝ} {u : ℂ → ℝ}

private def majorant (u : ℂ → ℝ) (L e r : ℝ) :=
  (1 - L) / 2 * traceSlope u e r + rim L (price L) r + rim (2 * e) (fun _ => 1) r

private theorem majorizes (hu : Admissible (height L) u) (hr : Radial u)
    (hL : 0 ≤ L) (hL' : L ≤ 1 / 100) (he : 0 < e) (x : ℂ) (hx : x ∈ disk) :
    ‖x‖ * gain (speed u x) ≤ majorant u L e ‖x‖ := by
  have hn := norm_nonneg x
  have hx' := mem_disk.mp hx
  have hc : 0 ≤ (1 - L) / 2 := by linarith
  unfold majorant
  by_cases hb : ‖x‖ + e < 1
  · have hh := priced_gain hL hL' hn hx'.le (speed_nonneg u x)
    have ht : speed u x ≤ traceSlope u e ‖x‖ := hu.trace_step hr hx he hb
    have hg : 0 ≤ rim (2 * e) (fun _ => 1) ‖x‖ := by unfold rim; split <;> simp
    linarith [mul_le_mul_of_nonneg_left ht hc]
  · have hp : 0 ≤ rim L (price L) ‖x‖ := by
      unfold rim price
      split
      next h => have : 0 ≤ ‖x‖ - (1 - L) := by linarith
                positivity
      exact le_rfl
    have hi : rim (2 * e) (fun _ => 1) ‖x‖ = 1 := ite_eq_left (by linarith)
    rw [hi]
    linarith [mul_nonneg hc (hu.traceSlope_nonneg hr he hn),
      mul_le_mul_of_nonneg_left (gain_le_one (speed u x)) hn]

theorem Admissible.radial_saving (hu : Admissible (height L) u) (hr : Radial u)
    (hL : 0 ≤ L) (hL' : L ≤ 1 / 100) :
    saving u ≤ π * (L - L ^ 3 / 3 + 4 * L ^ 4) := by
  have hc : Continuous (fun e => π * (L - L ^ 3 / 3 + 4 * L ^ 4 + 4 * e)) := by fun_prop
  have hl := (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  simp only [mul_zero, add_zero] at hl
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hl
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with e he he'
  change 0 < e at he
  change e < 1 / 2 at he'
  obtain ⟨htr, hb⟩ := hu.trace_integral hr he (by linarith)
  obtain ⟨hp, hpi⟩ := integrate_rim hL (by linarith)
    (show Continuous (price L) by unfold price; fun_prop)
  obtain ⟨hs, hsi⟩ := integrate_rim (show 0 ≤ 2 * e by positivity)
    (by linarith) (continuous_const (y := (1 : ℝ)))
  have ht := htr.const_mul ((1 - L) / 2)
  have hg : IntervalIntegrable (majorant u L e) volume 0 1 := (ht.add hp).add hs
  have h := polar_upper (gain_integrable u) hg (fun x hx _ => majorizes hu hr hL hL' he x hx)
  unfold majorant at h
  rw [intervalIntegral.integral_add (ht.add hp) hs, intervalIntegral.integral_add ht hp,
    intervalIntegral.integral_const_mul, hpi, hsi, price_integral,
    intervalIntegral.integral_const, smul_eq_mul] at h
  have hh := mul_le_mul_of_nonneg_left hb
    (mul_nonneg Real.pi_pos.le (show 0 ≤ 1 - L by linarith))
  unfold height at hh
  unfold saving
  linarith

end TruthMines.Results.NewtonResistance
