module

public import TruthMines.Results.VacuumPastContinuation.EdgeChart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform bounds for the new spatial block -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumPastContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCurvatureContinuation
open TruthMines.Results.VacuumCurvatureContinuation.Fermi
open TruthMines.Results.VacuumCurvatureContinuation.Frame
open Travel
namespace Geometry

open TruthMines.Results.VacuumCurvatureContinuation.Radial

namespace Edge

variable {X : Type*} [TopologicalSpace X] {P : Presentation X} {S₀ : Set X} {c : Chart X}
  (E : Edge P S₀ c) {q : V}

def limit := max (max 2 E.K) (max E.M (E.M^2 * E.K))

theorem large_limit : 2 ≤ E.limit := le_max_of_le_left (le_max_left _ _)

theorem limit_pos : 0 < E.limit := (by norm_num : (0:ℝ) < 2).trans_le E.large_limit

theorem metric_le : E.K ≤ E.limit := le_max_of_le_left (le_max_right _ _)

theorem speed_le : E.M ≤ E.limit := le_max_of_le_right (le_max_left _ _)

theorem quadratic_le : E.M^2 * E.K ≤ E.limit := le_max_of_le_right (le_max_right _ _)

theorem squares (hq : q ∈ E.U) (v : V) :
    quad (E.metric q) v = quad (form P c.symm (E.F q)) (fderiv ℝ E.F q v) :=
  E.pair hq v v

theorem length_identity (hq : q ∈ E.U) (x : Space) :
    lengthSq (E.metric q) x =
      lengthSq (form P c.symm (E.F q)) (space (fderiv ℝ E.F q (event 0 x))) := by
  rw [← planar,E.squares hq,(E.block hq).split,E.dt q hq]
  simp

theorem lengths (hq : q ∈ cone E.R) (x : Space) :
    E.limit⁻¹ * ‖x‖^2 ≤ lengthSq (E.metric q) x ∧
      lengthSq (E.metric q) x ≤ E.limit * ‖x‖^2 := by
  let y := space (fderiv ℝ E.F q (event 0 x))
  have h := E.length q hq (event 0 x) rfl
  rw [space_event] at h
  have hs := (E.pinch q hq).spatial y
  have hk := zero_lt_one.trans_le E.one
  rw [E.length_identity (E.domain hq),inv_mul_le_iff₀ E.limit_pos]
  constructor
  · refine (pow_le_pow_left₀ (norm_nonneg _) h.1 2).trans ?_
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left hs.1 (sq_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right E.quadratic_le ((E.block (E.domain hq)).nonneg y)
  refine hs.2.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg y) h.2 2) hk.le).trans ?_)
  rw [mul_pow,← mul_assoc,mul_comm E.K]
  exact mul_le_mul_of_nonneg_right E.quadratic_le (sq_nonneg _)

theorem positive (hq : q ∈ cone E.R) : (spatial (E.metric q)).PosDef := by
  apply posDef_of_lower_bound3 _ (inv_pos.mpr E.limit_pos) (fun x => (E.lengths hq x).1)
  ext i j
  exact (E.symm (E.domain hq)).apply i.succ j.succ

end Edge

end Geometry

end TruthMines.Results.VacuumPastContinuation
