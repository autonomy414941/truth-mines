module

public import TruthMines.Results.NewtonResistance.Axis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The integral of the one-sided difference quotient is bounded by the
available height, including at the boundary of the disk. -/

@[expose] public noncomputable section

open scoped Classical
open scoped Real
open MeasureTheory Set Metric Filter Topology
namespace TruthMines.Results.NewtonResistance

def traceSlope (u : ℂ → ℝ) (e r : ℝ) := (trace u r - trace u (r + e)) / e

variable {M e : ℝ} {u : ℂ → ℝ}

theorem Admissible.traceSlope_nonneg (hu : Admissible M u) (hr : Radial u)
    (he : 0 < e) {r : ℝ} (hr' : 0 ≤ r) : 0 ≤ traceSlope u e r :=
  div_nonneg (sub_nonneg.mpr (hu.trace_anti hr hr' (by change 0 ≤ r + e; positivity)
    (by linarith))) he.le

theorem Admissible.trace_integral (hu : Admissible M u) (hr : Radial u)
    (he : 0 < e) (he' : e ≤ 1) :
    IntervalIntegrable (traceSlope u e) volume 0 1 ∧
    (∫ r in (0 : ℝ)..1, traceSlope u e r) ≤ M := by
  have hint {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
      IntervalIntegrable (trace u) volume a b := by
    apply AntitoneOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact (hu.trace_anti hr).mono (fun x hx => ha.trans hx.1)
  have h1 := hint (le_refl 0) zero_le_one
  have h2 := hint he.le (show e ≤ 1 + e by linarith)
  have h3 : IntervalIntegrable (fun r => trace u (r + e)) volume 0 1 := by
    simpa using h2.comp_add_right e
  refine ⟨(h1.sub h3).div_const e, ?_⟩
  unfold traceSlope
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub h1 h3,
    intervalIntegral.integral_comp_add_right, zero_add, div_le_iff₀ he]
  have hb := hint he.le he'
  have hc := hint zero_le_one (show 1 ≤ 1 + e by linarith)
  have h0 := hint (le_refl 0) he.le
  have hsum := intervalIntegral.integral_add_adjacent_intervals h0 hb
  have hsum' := intervalIntegral.integral_add_adjacent_intervals hb hc
  have hh : (∫ r in (0 : ℝ)..e, trace u r) ≤ (∫ _ in (0 : ℝ)..e, M) :=
    intervalIntegral.integral_mono_on he.le h0 intervalIntegrable_const
      (fun r _ => (hu.extended _).2)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hh
  have hn : 0 ≤ (∫ r in (1 : ℝ)..1 + e, trace u r) :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ => (hu.extended _).1
  linarith

end TruthMines.Results.NewtonResistance
