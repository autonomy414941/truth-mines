module

public import TruthMines.Results.VacuumPastContinuation.Indicator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A controlled optical path as a future directed coordinate track -/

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

def track (z : Space) (a : ℝ) (v : ℝ → Space) (r : ℝ) :=
  atLabel z (-r) (walk a v (-r))

variable {a b : ℝ} {v : ℝ → Space} (z : Space)

theorem track_lipschitz (h : Control a b v) :
    ∃ K : ℝ≥0, LipschitzOnWith K (track z a v) (Icc (-b) (-a)) := by
  obtain ⟨M,hM⟩ := h.bound
  have hn : 0 ≤ M := (norm_nonneg _).trans (hM _ (left_mem_Icc.mpr h.le))
  have aux (r s : ℝ) (hr : r ∈ Icc (-b) (-a)) (hs : s ∈ Icc (-b) (-a)) (hle : r ≤ s) :
      dist (track z a v r) (track z a v s) ≤ (1+M) * dist r s := by
    have h₁ : -s ∈ Icc a b := ⟨by linarith [hs.2],by linarith [hs.1]⟩
    have h₂ : -r ∈ Icc (-s) b := ⟨neg_le_neg hle,by linarith [hr.1]⟩
    have hd := h.distance hM h₁ h₂
    rw [dist_eq_norm,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hle)]
    simp only [track,atLabel,neg_neg,event_sum,add_sub_add_comm,← sub_smul,← map_sub,
      sub_self,add_zero]
    apply (norm_add_le _ _).trans
    have ht : ‖timeUnit‖ = 1 := by simp [timeUnit]
    rw [norm_smul,ht,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hle),norm_includeSpace]
    linarith
  refine ⟨⟨1+M,by positivity⟩,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro r hr s hs
  rcases le_total r s with h'|h'
  · exact aux r s hr hs h'
  rw [dist_comm,dist_comm r]
  exact aux s r hs hr h'

theorem track_slope (h : Control a b v) :
    ∀ᵐ r : ℝ, r ∈ Ioo (-b) (-a) → HasDerivAt (track z a v) (event 1 (-v (-r))) r := by
  filter_upwards [h.reg] with r hr hm
  have hi : -r ∈ Ioo a b := ⟨by linarith [hm.2],by linarith [hm.1]⟩
  have hd : HasDerivAt (fun t => walk a v (-t)) (-v (-r)) r := by
    simpa only [Function.comp_def,id,neg_one_smul] using (h.slope hi (hr hi)).scomp r
      (hasDerivAt_id' r).neg
  unfold track
  simp only [atLabel,neg_neg,event_sum]
  exact ((hasDerivAt_id' r).smul_const timeUnit).add
    (includeSpace.hasFDerivAt.comp_hasDerivAt r (hd.add_const z))

end Geometry

end TruthMines.Results.VacuumPastContinuation
