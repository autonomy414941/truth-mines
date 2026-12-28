module

public import TruthMines.Results.VacuumPastContinuation.ConeCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bounds in the new chart and the outflow inequality -/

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

theorem turn_back (hy : y ∈ image W z) (v : V) :
    fderiv ℝ (back W z) y (fderiv ℝ (turn W z) (back W z y) v) = v :=
  regular W (back_mem W hy) (cancel_d W hy _)

theorem time_d (hy : y ∈ image W z) (v : V) :
    fderiv ℝ (back W z) y v 0 = v 0 := by
  have h := cancel_d W hy v
  rw [turn_d W (back_mem W hy)] at h
  simpa only [event_time] using congrArg (fun p : V => p 0) h

theorem space_d (hy : y ∈ image W z) (v : V) :
    W.diff (label z (back W z y)) (localMap (fderiv ℝ (back W z) y v)) = space v := by
  have h := cancel_d W hy v
  rw [turn_d W (back_mem W hy)] at h
  exact (space_event _ _).symm.trans (congrArg space h)

theorem spatial_rate (C : SwitchCost) (hy : y ∈ image W z) (v : V) (hv : v 0 = 0) :
    ‖space v‖ ≤ Margin.upper C S * ‖space (fderiv ℝ (back W z) y v)‖ ∧
    ‖space (fderiv ℝ (back W z) y v)‖ ≤ Margin.inverse C S * ‖space v‖ := by
  let p := label z (back W z y)
  have hq := back_mem W hy
  have hs : 0 < p.1 := neg_pos.mpr hq.1
  have hx : ‖p.2‖ < S.span := hq.2
  have h := space_d W hy v
  rw [localMap_apply,time_d W hy,hv,neg_zero] at h
  have h₁ := W.diff_bound C hs hx (0,space (fderiv ℝ (back W z) y v))
  have h₂ := W.inverse_bound C hs hx (space (fderiv ℝ (back W z) y v))
  rw [h] at h₁ h₂
  simp only [abs_zero,add_zero] at h₁
  exact ⟨h₁,h₂⟩

theorem drift_rate (C : SwitchCost) (hy : y ∈ image W z) :
    ‖space (fderiv ℝ (turn W z) (back W z y) (event 1 0))‖ ≤ Margin.upper C S := by
  have hq := back_mem W hy
  rw [turn_d W hq,space_event]
  refine (W.diff_bound C (p := label z (back W z y)) (neg_pos.mpr hq.1) hq.2 _).trans ?_
  simp [localMap_apply]

theorem side (hy : y ∈ image W z) (he : ‖space y‖ = -y 0)
    (v : V) (hv : 0 < v 0)
    (hf : O.F (-y 0) (space (back W z y)-z)
      ((-v 0)⁻¹ • space (fderiv ℝ (back W z) y v)) ≤ 1) :
    0 < v 0 + ∑ i : Fin 3, (space y i / ‖space y‖) * v i.succ := by
  let p := label z (back W z y)
  have hq := back_mem W hy
  have hs : 0 < p.1 := neg_pos.mpr hq.1
  have hx : ‖p.2‖ < S.span := hq.2
  have hh : W.project p = space y :=
    (turn_space W z (back W z y)).symm.trans (congrArg space (cancel W hy))
  have ht : p.1 = -y 0 := by simp only [p,label,back_time W hy]
  let u := localMap (fderiv ℝ (back W z) y v)
  have hu : u.1 = -v 0 := by simp only [u,localMap_apply,time_d W hy]
  have hf' : O.F p.1 p.2 (u.1⁻¹ • u.2) ≤ 1 := by rw [ht,hu]; exact hf
  have h := W.past_speed hs hx (by rw [hh,he,ht]) u (by rw [hu]; linarith) hf'
  have hz : W.diff p u = space v := space_d W hy v
  rw [hh,hz,hu,neg_neg] at h
  exact h

end Tube

end TruthMines.Results.VacuumPastContinuation
