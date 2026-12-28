module

public import TruthMines.Results.VacuumPastContinuation.EdgeChart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform bounds on the full inverse differential from its spatial part and drift -/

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

def jacCap := 1 + E.M * (1 + E.M)

theorem jac_pos : 0 < E.jacCap := by
  have hm := zero_lt_one.trans_le E.large
  unfold jacCap
  positivity

theorem spatial_unit (hq : q ∈ cone E.R) {v : V} (hv : ‖v‖ ≤ 1) :
    ‖space (fderiv ℝ E.F q v)‖ ≤ E.M * (1 + E.M) := by
  obtain ⟨u,hu,hm⟩ := E.axial q hq
  have hc : u 0 = 1 := by rw [← E.dt q (E.domain hq),hu,event_time]
  let w := v - (v 0) • u
  have hw : w 0 = 0 := by simp [w,hc]
  have he : space (fderiv ℝ E.F q w) = space (fderiv ℝ E.F q v) := by
    rw [← spatialMap_apply]
    simp only [w,map_sub,map_smul,hu,spatialMap_apply,space_event,smul_zero,sub_zero]
  rw [← he]
  refine (E.length q hq w hw).2.trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans E.large))
  change ‖spatialMap w‖ ≤ 1 + E.M
  unfold w
  rw [map_sub,map_smul]
  refine (norm_sub_le _ _).trans (add_le_add ((space_le v).trans hv) ?_)
  rw [norm_smul,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) ((time_le v).trans hv)).trans hm

theorem jac (hq : q ∈ cone E.R) (i j : Idx) : |jacMatrix4 E.F q i j| ≤ E.jacCap := by
  rw [derivative_entry (E.smooth (E.domain hq))]
  have ht := (time_le (Frame.d j)).trans_eq (d_len _)
  have hs := E.spatial_unit hq (d_len j).le
  have hm := zero_lt_one.trans_le E.large
  unfold jacCap
  cases i using Fin.cases with
  | zero =>
    rw [E.dt q (E.domain hq)]
    exact ht.trans (le_add_of_nonneg_right (by positivity))
  | succ i =>
    change |space (fderiv ℝ E.F q (Frame.d j)) i| ≤ _
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ _).trans (hs.trans (le_add_of_nonneg_left zero_le_one))

end Edge

end Geometry

end TruthMines.Results.VacuumPastContinuation
