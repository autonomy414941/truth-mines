module

public import TruthMines.Results.VacuumCurvatureContinuation.SeedRate
import Mathlib.Tactic.Module

/-! # The linear part after recentering is diagonal -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open Average
open TruthMines.Results.VacuumCurvatureContinuation.Frame
open TruthMines.Results.VacuumCurvatureContinuation.Radial
namespace Fermi

def linearPart (g : Tensor) (E : Tetrad) (p : V) := (co g E p).comp orig + shot

theorem linear_apply (g : Tensor) (E : Tetrad) (p v : V) :
    linearPart g E p v = co g E p (orig v) + shot v := rfl

theorem unchanged (g : Tensor) (E : Tetrad) (p : V) (x : Space) :
    linearPart g E p (includeSpace x) = flat (includeSpace x) := by
  change linearPart g E p (event 0 x) = _
  rw [linear_apply,orig_eq,event_time,zero_smul,map_zero,zero_add,shot_eq,space_event]

theorem vertical_part (g : Tensor) (E : Tetrad) (p : V) {z : V}
    (he : z = localize g E p timeUnit) (hz : 0 < z 0) :
    linearPart g E p (Setup.driftVector z) = flat timeUnit := by
  have hv : co g E p timeUnit = flat z := by rw [he]; rfl
  rw [Setup.driftVector,map_smul,linear_apply,dir_origin,dir_shot,hv,track_eq,smul_zero,
    add_zero,← map_neg,← map_add,← map_smul]
  have hh := reassemble z
  rw [event_sum] at hh
  rw [show z + -includeSpace (space z) = z 0 • timeUnit by
    rw [← sub_eq_add_neg]; exact sub_eq_of_eq_add hh.symm,inv_smul_smul₀ hz.ne']

namespace Setup

variable {g : Tensor} {E : Tetrad} {R Λ M r : ℝ} {q : V} (c : Setup g E R Λ M r)

theorem diagonal (d : ℝ) (hq : q ∈ wedge (extent g E r) r) (i : V) :
    linearPart g E (orig (c.seed d q)) (fderiv ℝ (c.seed d) q i) = flat (diag d i) := by
  have ht := c.back_mem (stamp hq)
  have he : c.speedAxis q = localize g E (center (c.grounds q)) timeUnit :=
    ite_eq_left ht.2
  have hz : 0 < c.speedAxis q 0 := clock_deriv_pos c.ctrl c.facing ht
  rw [seed_origin,seed_rate c d hq,map_add,map_smul,map_smul,vertical_part g E _ he hz,
    unchanged,diag_eq,event_sum,map_add,map_smul,map_smul,map_smul]

end Setup

end Fermi

end TruthMines.Results.VacuumCurvatureContinuation
