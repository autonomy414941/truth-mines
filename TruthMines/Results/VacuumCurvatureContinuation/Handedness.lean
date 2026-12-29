module

public import TruthMines.Results.VacuumCurvatureContinuation.NearIsometry
import Mathlib.Tactic.Linarith

/-! # Choosing the handedness of the Fermi coordinates -/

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

def direct (S : Set V) (f : V → V) : Prop :=
  ∀ x ∈ S, 0 < LinearMap.det (fderiv ℝ f x).toLinearMap

theorem Change.sign {S : Set V} {f : V → V} (h : Change S f) (hs : IsPreconnected S) :
    direct S f ∨ ∀ x ∈ S, LinearMap.det (fderiv ℝ f x).toLinearMap < 0 := by
  have hc : ContinuousOn (fun x => LinearMap.det (fderiv ℝ f x).toLinearMap) S := by
    intro x hx
    exact ((ContinuousLinearMap.continuous_det (E := V) (𝕜 := ℝ)).continuousAt.comp
      ((h.smooth x hx).continuousAt_fderiv (by simp))).continuousWithinAt
  by_cases hd : direct S f
  · exact .inl hd
  unfold direct at hd
  push Not at hd
  obtain ⟨p,hp,hv⟩ := hd
  right
  intro q hq
  by_contra! he
  obtain ⟨x,hx,hz⟩ := hs.intermediate_value hp hq hc (show (0:ℝ) ∈ _ from ⟨hv,he⟩)
  exact (h.linear hx).toLinearEquiv.isUnit_det'.ne_zero hz

theorem reflection (q : V) : LinearMap.det (fderiv ℝ (diag (-1)) q).toLinearMap = -1 := by
  rw [← jacMatrix4_det_eq_linearMap_det (diag (-1)).differentiableAt]
  have he : (diag (-1) : V → V) = spatialRescale4 (fun _ => -1) :=
    funext (diag_eq (-1))
  rw [he,jacMatrix4_spatialRescale4_det (by fun_prop)]
  norm_num

theorem reflect_mem {T r : ℝ} {q : V} (hq : q ∈ wedge T r) :
    diag (-1) q ∈ wedge T r := by
  rw [diag_eq]
  exact ⟨hq.1,hq.2.1,by simpa using hq.2.2⟩

namespace Setup
variable {g : Tensor} {E : Tetrad} {R Λ M r d T A : ℝ} (c : Setup g E R Λ M r)

theorem reflect_patch (d : ℝ) : c.patch (-d) = c.patch d ∘ diag (-1) := by
  funext q
  simp [patch,seed,diag_eq]

theorem choose_sign (w : c.Width A T) :
    ∃ d, dilation r d ∧ direct (wedge T r) (c.patch d) := by
  let d := 1+r/4
  have hd : dilation r d := abs_of_pos (by unfold d; linarith [c.size.pos])
  rcases (w.change hd).sign (wedge_convex T r).isPreconnected with h|h
  · exact ⟨d,hd,h⟩
  refine ⟨-d,by unfold dilation; rw [abs_neg]; exact hd,?_⟩
  intro q hq
  have hp := reflect_mem hq
  rw [c.reflect_patch d,fderiv_comp q
    ((c.patch_smooth hd (w.full hp)).differentiableAt (by simp)) (diag (-1)).differentiableAt]
  change 0 < LinearMap.det ((fderiv ℝ (c.patch d) (diag (-1) q)).toLinearMap.comp
    (fderiv ℝ (diag (-1)) q).toLinearMap)
  rw [LinearMap.det_comp,reflection,mul_neg_one]
  exact neg_pos.mpr (h _ hp)

end Setup

end Fermi

end TruthMines.Results.VacuumCurvatureContinuation
