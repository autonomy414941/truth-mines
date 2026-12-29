module

public import TruthMines.Results.VacuumPastContinuation.Orthogonal
public import TruthMines.Results.VacuumCumulativeContinuation.Bridge
public import TruthMines.Results.VacuumShrinkingEndContinuation.GlobalCausality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Vacuum equations, normal time and time orientation in the splitting -/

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

structure Slice {X : Type*} [TopologicalSpace X] (P : Presentation X) (S₀ : Set X)
    (c : Chart X) : Prop extends Splitting P S₀ c where
  marked : cauchy P S₀

variable {X : Type*} [TopologicalSpace X] {P : Presentation X} {S₀ : Set X} {c : Chart X}
  (H : Slice P S₀ c)

include H

theorem Slice.source (p : X) : p ∈ c.source := by rw [H.whole]; trivial

theorem Slice.target {q : V} : q ∈ c.target ↔ q 0 < 0 := by rw [H.range]; rfl

theorem Slice.point {s : ℝ} (hs : 0 < s) (x : Space) : event (-s) x ∈ c.target :=
  H.target.mpr (neg_lt_zero.mpr hs)

theorem Slice.negative (p : X) : c p 0 < 0 := H.target.mp (c.map_source (H.source p))

theorem Slice.continuous : Continuous c :=
  continuousOn_univ.mp (by rw [← H.whole]; exact c.continuousOn)

theorem Slice.smooth (i j : Idx) :
    ContDiffOn ℝ ∞ (fun q => form P c.symm q i j) c.target :=
  contDiffOn_pullbackMetric_of_compatible (asDevelopment P H.marked)
    ((compatible_iff P).mp H.ok) c.open_target Subset.rfl (fun _ _ => rfl) i j

theorem Slice.regular {q : V} (hq : q 0 < 0) (i j : Idx) :
    ContDiffAt ℝ ∞ (fun p => form P c.symm p i j) q :=
  (H.smooth i j).contDiffAt (c.open_target.mem_nhds (H.target.mpr hq))

theorem Slice.einstein : SatisfiesEinsteinVacuum4 (form P c.symm) c.target :=
  satisfiesEinsteinVacuum4_pullbackMetric_of_compatible (asDevelopment P H.marked)
    ((compatible_iff P).mp H.ok) c.open_target Subset.rfl (fun _ _ => rfl)

theorem Slice.block {q : V} (hq : q 0 < 0) : Block (form P c.symm q) := by
  have ht := H.target.mpr hq
  have hp := H.spatial_pos q ht
  refine ⟨H.einstein.lorentzian.symm q ht, H.zero q ht, hp, ?_⟩
  rw [← clockSq (H.zero q ht)]
  exact (admLapse_pos_and_differentiableAt_admObserverVec4 c.open_target
    (fun i j => (H.smooth i j).of_le (by simp)) H.einstein.lorentzian ht hp.det_pos).1

theorem Slice.oriented {q : V} (hq : q ∈ c.target) {v : Col}
    (hv : dotProduct v ((form P c.symm q).mulVec v) ≤ 0) :
    pairing P c.symm q v < 0 ↔ 0 < v 0 :=
  futureCausal_pullbackTimePairing_neg_iff_zero_pos (asDevelopment P H.marked)
    ((compatible_iff P).mp H.ok) c.open_target Subset.rfl
    (Φ := c.symm) (fun _ _ => rfl) hq (H.spatial_pos q hq) (H.future q hq) hv

end Geometry

end TruthMines.Results.VacuumPastContinuation
