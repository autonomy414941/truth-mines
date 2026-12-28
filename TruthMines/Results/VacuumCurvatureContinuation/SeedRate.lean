module

public import TruthMines.Results.VacuumCurvatureContinuation.Patch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The shift of the radial center cancels the shift of the clock -/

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

namespace Setup

variable {g : Tensor} {E : Tetrad} {R Λ M r d T : ℝ} {q : V} (c : Setup g E R Λ M r)

def guide (t : ℝ) := launch g E 0 0 (c.back t)
def driftVector (z : V) := (z 0)⁻¹ • direction z 0
def speedAxis (q : V) := tangent g E (c.grounds q)

theorem seed_split (d : ℝ) :
    c.seed d = fun v => c.guide (timeProj v) + (d • includeSpace.comp spatialMap) v := by
  funext v
  rw [seed,event_sum,map_add,map_smul,guide,launch_eq,track_eq,smul_zero,add_zero,
    event_sum,timeProj_apply,add_assoc]
  rfl

theorem guide_smooth {s : ℝ} (hs : s ∈ Ioo (clock g E (-r)) 0) :
    ContDiffAt ℝ ∞ c.guide s := by
  have ht := c.back_smooth hs
  have hx := (remaining_smooth c.ctrl).contDiffAt (isOpen_Ioo.mem_nhds (c.back_mem hs))
  exact (center.contDiff.contDiffAt.comp s ht).add
    ((includeSpace.comp (track 0)).contDiff.contDiffAt.comp _
      (hx.comp s ht))

theorem guide_rate {s : ℝ} (hs : s ∈ Ioo (clock g E (-r)) 0) :
    HasDerivAt c.guide (driftVector (tangent g E (c.back s))) s := by
  have ht := c.back_mem hs
  exact (launch_rate c.ctrl ht ht.2.le le_rfl 0).scomp s (c.back_rate hs)

theorem seed_smooth (d : ℝ) (hq : q ∈ wedge (extent g E r) r) :
    ContDiffAt ℝ ∞ (c.seed d) q := by
  rw [seed_split]
  exact ((c.guide_smooth (stamp hq)).comp (f := timeProj) q timeProj.contDiff.contDiffAt).add
    (d • includeSpace.comp spatialMap).contDiff.contDiffAt

theorem seed_rate (d : ℝ) (hq : q ∈ wedge (extent g E r) r) (i : V) :
    fderiv ℝ (c.seed d) q i = i 0 • driftVector (c.speedAxis q) + d • includeSpace (space i) := by
  rw [seed_split]
  have hh := (c.guide_rate (stamp hq)).hasFDerivAt
  have he := (hh.comp (f := timeProj) q timeProj.hasFDerivAt).add
    (d • includeSpace.comp spatialMap).hasFDerivAt
  exact DFunLike.congr_fun he.fderiv i

theorem seed_spatial (d : ℝ) (hq : q ∈ wedge (extent g E r) r)
    {i : V} (hi : i 0 = 0) : fderiv ℝ (c.seed d) q i = d • i := by
  have hh := Radial.split i
  rw [orig_eq,hi,zero_smul,zero_add,shot_eq,vec_flat] at hh
  rw [seed_rate c d hq,hi,zero_smul,zero_add,hh]

theorem seed_norm (hd : dilation r d) (hq : q ∈ wedge (extent g E r) r) :
    ‖fderiv ℝ (c.seed d) q‖ ≤ (2*Λ^2)*(1+6*M)+2 := by
  have ht := c.back_mem (stamp hq)
  have hv := dir_le c.ctrl ⟨ht.1.le,ht.2⟩ (v := 0) (by simp)
  have hl := c.ctrl.data.positive
  have hm := c.ctrl.positive
  have he := c.factor (stamp hq)
  have hh : ‖driftVector (c.speedAxis q)‖ ≤ (2*Λ^2)*(1+6*M) := by
    rw [driftVector,speedAxis,grounds,norm_smul,Real.norm_eq_abs,abs_of_pos he.1]
    exact mul_le_mul he.2 hv (norm_nonneg _) (clock_positive hl).le
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro i hi
  rw [seed_rate c d hq]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((time_le i).trans_eq hi)).trans hh
  rw [norm_smul,Real.norm_eq_abs,norm_includeSpace]
  exact (mul_le_of_le_one_right (abs_nonneg _) ((space_le _).trans_eq hi)).trans
    ((show |d| = 1+r/4 from hd).trans_le (by linarith [c.size.one]))

end Setup

end Fermi

end TruthMines.Results.VacuumCurvatureContinuation
