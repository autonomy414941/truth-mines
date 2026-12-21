module

public import TruthMines.NewtonResistance.Infima
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The order of symmetry breaking in Newton's problem of least resistance

Let M be the height of a convex body over the unit disk. The advantage
of allowing arbitrary shapes over the best body of revolution has order
M³ at zero. In particular the unrestricted infimum equals
π(1 − M + M²/2) up to a uniform cubic error.

The classical comparison of Brock, Ferone and Kawohl (1996) is strict.
Here the upper estimate on the advantage uses a global calibration for
arbitrary concave profiles. The lower estimate compares a radial dual
bound with four explicit angular perturbations.

For the formulation of the still open shape problem see G. Wachsmuth,
“New numerical solutions to Newton's problem of least resistance via a
convex hull approach”, arXiv:2511.09177, §1. -/

@[expose] public noncomputable section

open scoped Classical
open scoped Real
open MeasureTheory Set Metric Filter Topology
namespace TruthMines.NewtonResistance

private theorem width {M : ℝ} (hM : 0 < M) (hM' : M ≤ 1) :
    ∃ L, 0 < L ∧ L ≤ M ∧ M ≤ 2 * L ∧ M = height L := by
  let L := √(1 + 2 * M) - 1
  have he : M = height L := by
    unfold height L
    linarith [Real.sq_sqrt (show 0 ≤ 1 + 2 * M by positivity)]
  have hp : 0 < L := by
    have hh := Real.sqrt_nonneg (1 + 2 * M)
    unfold L
    nlinarith [Real.sq_sqrt (show 0 ≤ 1 + 2 * M by positivity)]
  have hl : L ≤ M := by unfold height at he; nlinarith
  exact ⟨L, hp, hl, by unfold height at he; nlinarith, he⟩

private theorem cubic_comparison {M L : ℝ} (hL : 0 < L) (hl : L ≤ M)
    (hu : M ≤ 2 * L) (hM : M ≤ 1 / 1000000000) :
    π * (1 - L + L ^ 3 / 3 - L ^ 3 / 8000000 + 24 * L ^ 4) + π * M ^ 3 / 100000000 ≤
      π * (1 - L + L ^ 3 / 3 - 4 * L ^ 4) := by
  have hh := pow_le_pow_left₀ (hL.le.trans hl) hu 3
  have he := mul_le_mul_of_nonneg_right (hl.trans hM) (show 0 ≤ L ^ 3 by positivity)
  have h : 28 * L ^ 4 + M ^ 3 / 100000000 ≤ L ^ 3 / 8000000 := by
    linarith [show 0 ≤ L ^ 3 by positivity]
  linarith [mul_le_mul_of_nonneg_left h Real.pi_pos.le]

/-- Short-body sandwich for the two *infima*. The first inequality is
uniform over the unrestricted class, and the middle one quantifies
the gain from breaking symmetry. -/
theorem short_body_bounds {M : ℝ} (hM : 0 < M) (hM' : M ≤ 1 / 1000000000) :
    π * (1 - M + M ^ 2 / 2 - 10 * M ^ 3) ≤ minimum M ∧
    minimum M + π * M ^ 3 / 100000000 ≤ radialMinimum M ∧
    radialMinimum M ≤ π * (1 - M + M ^ 2 / 2) := by
  obtain ⟨L, hL, hl, hu, he⟩ := width hM (by linarith)
  have hsmall : L ≤ 1 / 2 := by linarith
  have h0 := trial_admissible hL.le hsmall
    (show (0 : ℕ) * L ≤ 6 by simp) (show ‖(0 : ℂ)‖ ≤ 1 / 1000 by norm_num)
  have hr := h0.lower_radial (trial_radial L 0) hL.le (by linarith)
  obtain ⟨ha, hb⟩ := trial_upper_bounds hL hsmall
  rw [← he] at h0 hr ha hb
  refine ⟨h0.lower_minimum (by linarith), ?_, hb.trans ?_⟩
  · exact (add_le_add_left ha _).trans ((cubic_comparison hL hl hu hM').trans hr)
  · apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
    rw [he, height]
    linarith [mul_le_mul_of_nonneg_right (hl.trans hM') (show 0 ≤ L ^ 3 by positivity),
      show 0 ≤ L ^ 3 by positivity]

/-- The order of the resistance gap as M tends to zero is exactly cubic. -/
theorem cubic_symmetry_gap {M : ℝ} (hM : 0 < M) (hM' : M ≤ 1 / 1000000000) :
    π * M ^ 3 / 100000000 ≤ radialMinimum M - minimum M ∧
    radialMinimum M - minimum M ≤ 10 * π * M ^ 3 := by
  obtain ⟨ha, hb, hc⟩ := short_body_bounds hM hM'
  constructor <;> linarith

end TruthMines.NewtonResistance
