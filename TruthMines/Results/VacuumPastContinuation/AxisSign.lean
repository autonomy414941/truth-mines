module

public import TruthMines.Results.VacuumPastContinuation.SpatialChange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Orientation at the central line and inverse regularity -/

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
open Travel
namespace Tube

variable {O : Optics} {S : Stage O} {G : Guard S} (W : Margin G) {z : Space} {q y : V}

theorem axis_d (z : Space) :
    fderiv ℝ (turn W z) (event (-1) z) = diag S.base := by
  have h : label z (event (-1) z) = (1,0) := by simp [label]
  have hs : W.scale (1,0) = S.base :=
    (W.linear (p := (1,0)) zero_lt_one rfl).eq_of_nhds
  ext v : 1
  rw [turn_d W (axis S z),diag_eq,h,localMap_apply,Margin.diff,hs]
  simp only [smul_zero,add_zero]

theorem direct_turn (z : Space) : direct (tube S z) (turn W z) := by
  rcases (change W z).sign (segment S z).isPreconnected with h|h
  · exact h
  exfalso
  have hh := h _ (axis S z)
  rw [axis_d W z,← (diag S.base).hasFDerivAt.fderiv (x := (0:V)),
    ← jacMatrix4_det_eq_linearMap_det (diag S.base).differentiableAt] at hh
  have he : (diag S.base : V → V) = spatialRescale4 (fun _ => S.base) := funext (diag_eq _)
  rw [he,jacMatrix4_spatialRescale4_det (by fun_prop)] at hh
  exact (pow_pos S.base_pos 3).not_gt hh

def image (z : Space) := (change W z).homeo.target

def back (z : Space) : V → V := (change W z).homeo.symm

theorem back_mem (hy : y ∈ image W z) : back W z y ∈ tube S z :=
  (change W z).homeo.map_target hy

theorem cancel (hy : y ∈ image W z) : turn W z (back W z y) = y :=
  (change W z).homeo.right_inv hy

theorem back_time (hy : y ∈ image W z) : back W z y 0 = y 0 :=
  by simpa only [turn_time] using congrArg (fun q : V => q 0) (cancel W hy)

theorem back_smooth (hy : y ∈ image W z) : ContDiffAt ℝ ∞ (back W z) y :=
  (change W z).inv_smooth hy

theorem cancel_d (hy : y ∈ image W z) (v : V) :
    fderiv ℝ (turn W z) (back W z y) (fderiv ℝ (back W z) y v) = v := by
  have he : turn W z ∘ back W z =ᶠ[𝓝 y] id :=
    ((change W z).homeo.open_target.eventually_mem hy).mono (fun _ h => cancel W h)
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ ((turn_smooth W (back_mem W hy)).differentiableAt (by simp))
    ((back_smooth W hy).differentiableAt (by simp)),fderiv_id] at hd
  exact congrArg (fun L : V →L[ℝ] V => L v) hd

theorem change_back (z : Space) : Change (image W z) (back W z) := by
  refine ⟨(change W z).homeo.open_target,(change W z).homeo.symm.injOn,
    fun _ h => back_smooth W h,fun y hy => ?_⟩
  exact Function.LeftInverse.injective (g := fderiv ℝ (turn W z) (back W z y))
    (cancel_d W hy)

theorem direct_back (z : Space) : direct (image W z) (back W z) :=
  (change W z).inv_direct (direct_turn W z)

end Tube

end TruthMines.Results.VacuumPastContinuation
