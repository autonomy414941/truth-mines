module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-! # Exact comparisons for the terminal angular argument

The central runs are controlled by weak and local-local updates. The proof
propagates a credit threshold through any order of those updates.
-/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

/-- A local-local gap receives two credits; a weak gap receives one. -/
def centralCost (strong : Bool) : ℕ := if strong then 2 else 1

/-- Monotone lower comparison maps for the shifted central coordinate. -/
noncomputable def centralUpdate (strong : Bool) (u : ℝ) : ℝ :=
  if strong then min (1 + (107 / 59) * (u - 1)) (u + 972 / 649)
  else (71 / 59) * u

/-- The integer numerators of the central credit thresholds. -/
def centralNumerator : ℕ → ℕ
  | 0 => 16076
  | 1 => 19345
  | 2 => 21019
  | 3 => 25294
  | 4 => 29983
  | 5 => 36081
  | 6 => 43419
  | 7 => 51057
  | _ => 58395

/-- Exact rational credit thresholds, saturated at credit eight. -/
noncomputable def centralThreshold (k : ℕ) : ℝ :=
  (centralNumerator (min k 8) : ℝ) / 10000

theorem centralUpdate_mono (strong : Bool) : Monotone (centralUpdate strong) := by
  intro u v huv
  cases strong with
  | false =>
    change (71 / 59 : ℝ) * u ≤ (71 / 59 : ℝ) * v
    exact mul_le_mul_of_nonneg_left huv (by norm_num)
  | true =>
    change min (1 + (107 / 59 : ℝ) * (u - 1)) (u + 972 / 649) ≤
      min (1 + (107 / 59 : ℝ) * (v - 1)) (v + 972 / 649)
    exact min_le_min (by linarith) (by linarith)

theorem central_threshold_step (strong : Bool) (k : ℕ) :
    centralThreshold (k + centralCost strong) ≤
      centralUpdate strong (centralThreshold k) := by
  by_cases hk : k < 8
  · interval_cases k <;> cases strong <;>
      norm_num [centralThreshold, centralNumerator, centralCost, centralUpdate, le_min_iff]
  · have hk' : 8 ≤ k := Nat.le_of_not_gt hk
    have ht : 8 ≤ k + centralCost strong := hk'.trans (Nat.le_add_right _ _)
    simp only [centralThreshold, min_eq_right ht, min_eq_right hk']
    cases strong <;> norm_num [centralNumerator, centralUpdate, le_min_iff]

theorem centralStep_preserves_credit {strong : Bool} {k : ℕ} {u v : ℝ}
    (hu : centralThreshold k ≤ u) (hv : centralUpdate strong u ≤ v) :
    centralThreshold (k + centralCost strong) ≤ v :=
  (central_threshold_step strong k).trans ((centralUpdate_mono strong hu).trans hv)

theorem central_foldl_credit (tags : List Bool) (k : ℕ) (u : ℝ)
    (hu : centralThreshold k ≤ u) :
    centralThreshold (tags.foldl (fun r strong => r + centralCost strong) k) ≤
      tags.foldl (fun v strong => centralUpdate strong v) u := by
  induction tags generalizing k u with
  | nil => exact hu
  | cons strong tags ih =>
    simpa only [List.foldl_cons] using
      ih (k + centralCost strong) (centralUpdate strong u)
        (centralStep_preserves_credit hu le_rfl)

theorem central_foldl_credit_lt_eight (tags : List Bool) (u : ℝ)
    (hu : (16076 : ℝ) / 10000 ≤ u)
    (hend : tags.foldl (fun v strong => centralUpdate strong v) u ≤ 35 / 6) :
    tags.foldl (fun k strong => k + centralCost strong) 0 < 8 := by
  let k := tags.foldl (fun k strong => k + centralCost strong) 0
  change k < 8
  have h0 : centralThreshold 0 ≤ u := by simpa [centralThreshold, centralNumerator] using hu
  have hk : centralThreshold k ≤ (35 : ℝ) / 6 := (central_foldl_credit tags 0 u h0).trans hend
  by_contra! hh
  rw [centralThreshold, min_eq_right hh] at hk
  norm_num [centralNumerator] at hk

end TruthMines.FewDistances.ThreeDistance64
