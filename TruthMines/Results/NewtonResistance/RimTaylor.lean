module

public import TruthMines.Results.NewtonResistance.Competitor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! On the entire annulus the quadratic drop supplies more curvature than
the perturbation can consume. This two-sided estimate proves both global
support between rim points and differentiability in the open rim. -/

@[expose] public noncomputable section

open scoped Classical
open scoped Real
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace ComplexConjugate
namespace TruthMines.Results.NewtonResistance

variable {L : ℝ} {n : ℕ} {x y c : ℂ}

private theorem perturbation (hL : L ≤ 1 / 2) (hn : (n : ℝ) * L ≤ 6)
    (hc : ‖c‖ ≤ 1 / 1000) (hx : x ∈ disk)
    (hr : 1 - L ≤ ‖x‖) (hs : 1 - L ≤ ‖y‖) :
    |window L (depth L y) * (mode n c y).re - window L (depth L x) * (mode n c x).re -
      ((L - 2 * depth L x) * (offset x y).re * (mode n c x).re -
        window L (depth L x) * (n * (mode n c x).im * ((offset x y).im / ‖x‖)))| ≤
          ‖y - x‖ ^ 2 / 4 := by
  have hx' : 1 / 2 ≤ ‖x‖ := by linarith
  have hy' : 1 / 2 ≤ ‖y‖ := by linarith
  have hd : 0 ≤ depth L x := sub_nonneg.mpr hr
  have hd' : depth L x ≤ L := by unfold depth; linarith [mem_disk.mp hx]
  have hrad := radius_bounds hx' (show 0 < ‖y‖ by linarith)
  have he : |‖y‖ - ‖x‖ - (offset x y).re| ≤ ‖y - x‖ ^ 2 := by
    rw [abs_of_nonneg hrad.1]
    exact hrad.2
  rw [show depth L y = depth L x + (‖y‖ - ‖x‖) by unfold depth; ring]
  refine window_remainder (by linarith) hd hd' (Nat.cast_nonneg n) hn
    (abs_norm_sub_norm_le y x) he ((mode_re n c (by linarith : 0 < ‖x‖)).trans hc)
    ((mode_re n c (by linarith : 0 < ‖y‖)).trans hc) ?_ ?_
  · refine (mode_first n c hx' hy').trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith : 2 * ‖c‖ ≤ 2 / 1000) (Nat.cast_nonneg _)) (norm_nonneg _)
  · refine (mode_second n c hx' hy').trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith : 10 * ‖c‖ ≤ 10 / 1000) (sq_nonneg _)) (sq_nonneg _)

theorem rim_taylor (hL : 0 ≤ L) (hL' : L ≤ 1 / 2) (hn : (n : ℝ) * L ≤ 6)
    (hc : ‖c‖ ≤ 1 / 1000) (hx : x ∈ disk)
    (hr : 1 - L ≤ ‖x‖) (hs : 1 - L ≤ ‖y‖) :
    -(2 * ‖y - x‖ ^ 2) ≤ trial L n c y - trial L n c x - plane L n c x (y - x) ∧
    trial L n c y - trial L n c x - plane L n c x (y - x) ≤ 0 := by
  have hx' : 1 / 2 ≤ ‖x‖ := by linarith
  have hy' : 0 < ‖y‖ := by linarith
  have hr' := radius_bounds hx' hy'
  have hg := radius_error (show 0 < ‖x‖ by linarith) hy'
  have ha := mul_nonneg hL hr'.1
  have hb := mul_le_mul hL' hr'.2 hr'.1 (by norm_num)
  obtain ⟨hl, hh⟩ := abs_le.mp (perturbation hL' hn hc hx hr hs)
  rw [trial_rim n c hs, trial_rim n c hr, plane_apply]
  unfold shift transverse
  simp only [depth, div_eq_mul_inv] at hl hh ⊢
  constructor <;> linarith [sq_nonneg ‖y - x‖]

end TruthMines.Results.NewtonResistance
