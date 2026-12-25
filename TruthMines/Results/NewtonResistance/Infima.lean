module

public import TruthMines.Results.NewtonResistance.LowerBound
public import TruthMines.Results.NewtonResistance.RadialBound
public import TruthMines.Results.NewtonResistance.TrialSaving
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pass from arbitrary profiles and trial shapes to the two infima.
Neither infimum needs to be attained for this argument. -/

@[expose] public noncomputable section

open scoped Classical
open scoped Real
open MeasureTheory Set Metric Filter Topology
namespace TruthMines.Results.NewtonResistance

private theorem nonnegative (u : ℂ → ℝ) : 0 ≤ resistance u := by
  apply integral_nonneg
  intro x
  positivity

variable {M L : ℝ} {u : ℂ → ℝ}

theorem Admissible.upper_minimum (hu : Admissible M u) : minimum M ≤ resistance u := by
  refine csInf_le ⟨0, ?_⟩ ⟨u, hu, rfl⟩
  rintro _ ⟨v, _, rfl⟩
  exact nonnegative v

theorem Admissible.upper_radial (hu : Admissible M u) (hr : Radial u) :
    radialMinimum M ≤ resistance u := by
  refine csInf_le ⟨0, ?_⟩ ⟨u, ⟨hu, hr⟩, rfl⟩
  rintro _ ⟨v, _, rfl⟩
  exact nonnegative v

theorem Admissible.lower_minimum (hu : Admissible M u) (hM : M ≤ 1 / 10000) :
    π * (1 - M + M ^ 2 / 2 - 10 * M ^ 3) ≤ minimum M := by
  refine le_csInf (image_nonempty.mpr ⟨u, hu⟩) ?_
  rintro _ ⟨v, hv, rfl⟩
  exact Admissible.lower_bound hv hM

theorem Admissible.lower_radial (hu : Admissible (height L) u) (hr : Radial u)
    (hL : 0 ≤ L) (hL' : L ≤ 1 / 100) :
    π * (1 - L + L ^ 3 / 3 - 4 * L ^ 4) ≤ radialMinimum (height L) := by
  refine le_csInf (image_nonempty.mpr ⟨u, hu, hr⟩) ?_
  rintro _ ⟨v, ⟨hv, hv'⟩, rfl⟩
  rw [resistance_eq]
  linarith [Admissible.radial_saving hv hv' hL hL']

theorem trial_upper_bounds (hL : 0 < L) (hL' : L ≤ 1 / 2) :
    minimum (height L) ≤ π * (1 - L + L ^ 3 / 3 - L ^ 3 / 8000000 + 24 * L ^ 4) ∧
    radialMinimum (height L) ≤ π * (1 - L + L ^ 3 / 3 + 24 * L ^ 4) := by
  obtain ⟨n, hn', hn⟩ := frequency hL (by linarith)
  have hc : ‖(1 / 1000 : ℂ)‖ = 1 / 1000 := by norm_num
  have hz : ‖(0 : ℂ)‖ ≤ 1 / 1000 := by norm_num
  constructor
  · obtain ⟨z, he, hh⟩ := trial_saving hL.le hL' hn hn' hc.le
    have hu := trial_admissible hL.le hL' hn (he.trans_le hc.le)
    apply hu.upper_minimum.trans
    rw [resistance_eq]
    rw [hc] at hh
    linarith
  · obtain ⟨z, he, hh⟩ := trial_saving hL.le hL' hn hn' hz
    rw [norm_zero] at he hh
    rw [norm_eq_zero] at he
    subst z
    have hu := trial_admissible hL.le hL' hn hz
    apply (hu.upper_radial (trial_radial L n)).trans
    rw [resistance_eq]
    linarith

end TruthMines.Results.NewtonResistance
