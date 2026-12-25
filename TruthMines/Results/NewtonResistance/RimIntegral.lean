module

public import TruthMines.Results.NewtonResistance.Polar
public import TruthMines.Results.NewtonResistance.RadialPrice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integration on the outer annulus in the coordinate d = r − (1−L). -/

@[expose] public noncomputable section

open scoped Classical
open scoped Real
open MeasureTheory Set Metric Filter Topology
namespace TruthMines.Results.NewtonResistance

theorem integrate_rim {L : ℝ} (hL : 0 ≤ L) (hL' : L ≤ 1) {f : ℝ → ℝ} (hf : Continuous f) :
    IntervalIntegrable (rim L f) volume 0 1 ∧
    (∫ r in (0 : ℝ)..1, rim L f r) = ∫ d in (0 : ℝ)..L, f d := by
  have hh : EqOn (rim L f) (fun _ => 0) (uIoc 0 (1 - L)) := by
    rw [uIoc_of_le (by linarith)]
    intro r hr
    exact ite_eq_right (not_lt.mpr hr.2)
  have he : EqOn (rim L f) (fun r => f (r - (1 - L))) (uIoc (1 - L) 1) := by
    rw [uIoc_of_le (by linarith)]
    intro r hr
    exact ite_eq_left hr.1
  have hl : IntervalIntegrable (rim L f) volume 0 (1 - L) :=
    IntervalIntegrable.congr hh.symm intervalIntegrable_const
  have hr : IntervalIntegrable (rim L f) volume (1 - L) 1 :=
    IntervalIntegrable.congr he.symm ((hf.comp (continuous_id.sub continuous_const)).intervalIntegrable _ _)
  refine ⟨hl.trans hr, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hl hr,
    intervalIntegral.integral_congr_ae (ae_of_all _ fun _ hx => hh hx),
    intervalIntegral.integral_congr_ae (ae_of_all _ fun _ hx => he hx),
    intervalIntegral.integral_zero, zero_add, intervalIntegral.integral_comp_sub_right,
    sub_self, sub_sub_cancel]

theorem integrate_quartic (L a b c d e : ℝ) :
    (∫ x in (0 : ℝ)..L, a + b * x + c * x ^ 2 + d * x ^ 3 + e * x ^ 4) =
      a * L + b * L ^ 2 / 2 + c * L ^ 3 / 3 + d * L ^ 4 / 4 + e * L ^ 5 / 5 := by
  have hint {g : ℝ → ℝ} (hg : Continuous g) := hg.intervalIntegrable (μ := volume) 0 L
  rw [intervalIntegral.integral_add (hint (by fun_prop)) (hint (by fun_prop)),
    intervalIntegral.integral_add (hint (by fun_prop)) (hint (by fun_prop)),
    intervalIntegral.integral_add (hint (by fun_prop)) (hint (by fun_prop)),
    intervalIntegral.integral_add (hint (by fun_prop)) (hint (by fun_prop)),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, integral_pow, integral_pow, integral_pow]
  norm_num [smul_eq_mul]
  ring

theorem price_integral (L : ℝ) :
    (∫ d in (0 : ℝ)..L, price L d) = L ^ 2 / 4 + L ^ 3 / 12 + 2 * L ^ 4 := by
  have he : price L = (fun x => 2 * L ^ 3 + (1 / 2) * x + (1 / 4) * x ^ 2 +
      0 * x ^ 3 + 0 * x ^ 4) := by ext x; unfold price; ring
  rw [he, integrate_quartic]
  ring

end TruthMines.Results.NewtonResistance
