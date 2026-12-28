module

public import TruthMines.Results.VacuumPastContinuation.Edge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Noncompact future closure yields a controlled chart on a closed cone -/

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

variable {X : Type*} [TopologicalSpace X] {P : Presentation X} {S₀ : Set X} {c : Chart X}
  {D : Set X} {A : ℝ → ℝ} {K : ℝ} (B : Buffer P S₀ c D A K)

include B

theorem Buffer.enclosure {z : Space} (hz : anchored c D z) : Nonempty (Edge P S₀ c) := by
  obtain ⟨T,ht⟩ := B.short
  let S := B.stage hz ht
  obtain ⟨W⟩ := exists_margin (B.guard hz ht)
  obtain ⟨C⟩ := exists_switchCost
  let M := max 1 (max (Margin.upper C S) (Margin.inverse C S))
  have hM : Margin.upper C S ≤ M := le_max_of_le_right (le_max_left _ _)
  have hi : Margin.inverse C S ≤ M := le_max_of_le_right (le_max_right _ _)
  refine ⟨{
    slice := B.toSlice
    R := Tube.reach S
    pos := Tube.reach_pos S
    short := Tube.reach_short S
    U := Tube.image W z
    F := Tube.back W z
    change := Tube.change_back W z
    oriented := Tube.direct_back W z
    domain := Tube.cover W z
    margin := Tube.margin W z
    maps := fun _ h => B.target.mpr (Tube.back_mem W h).1
    preserve := fun _ h => Tube.back_time W h
    dt := fun _ h => Tube.time_d W h
    M := M
    large := le_max_left _ _
    length := ?_
    axial := ?_
    wall := ?_
    K := K
    one := B.large
    A := A
    cont := B.cont
    int := B.int01
    nn := B.nn
    pinch := fun _ h => (B.safe_at W h).1
    control := fun _ h => (B.safe_at W h).2 }⟩
  · intro q hq v hv
    have h := Tube.spatial_rate W C (Tube.cover W z hq) v hv
    exact ⟨h.1.trans (mul_le_mul_of_nonneg_right hM (norm_nonneg _)),
      h.2.trans (mul_le_mul_of_nonneg_right hi (norm_nonneg _))⟩
  · intro q hq
    have h := Tube.cover W z hq
    exact ⟨_,Tube.turn_back W h _,(Tube.drift_rate W C h).trans hM⟩
  intro q hq he v hv h
  have hu := Tube.cover W z hq
  apply Tube.side W hu he v hv
  rw [← center_at W z hu] at h
  exact h

omit B in
theorem Bounds.edge [T2Space X] (b : Bounds P S₀ c D A)
    (h : ¬ IsCompact (closure {p ∈ D | -1 ≤ c p 0})) : Nonempty (Edge P S₀ c) := by
  obtain ⟨z,hz⟩ := b.center h
  obtain ⟨_,hc⟩ := b.buffer
  exact hc.enclosure hz

end Geometry

end TruthMines.Results.VacuumPastContinuation
