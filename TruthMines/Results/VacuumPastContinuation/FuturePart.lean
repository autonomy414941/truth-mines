module

public import TruthMines.Results.VacuumPastContinuation.GlobalTime
public import TruthMines.Results.VacuumPastContinuation.Center
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The causal future of the marked slice is independent of the splitting -/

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

variable {X : Type*} [TopologicalSpace X] {P : Presentation X} {S₀ : Set X} {c : Chart X}
  (H : Slice P S₀ c)

include H

theorem Slice.vertical_path (z : Space) {s t : ℝ} (hs : 0 < s) (ht : s < t) :
    reaches P (c.symm (event (-t) z)) (c.symm (event (-s) z)) := by
  simpa only [atLabel,zero_add] using H.path (z := z) hs ht (idle hs ht.le)

theorem Slice.above {p : X} :
    -1 ≤ c p 0 ↔ p ∈ S₀ ∨ ∃ q ∈ S₀, reaches P q p := by
  constructor
  · intro hp
    rcases hp.eq_or_lt with h|h
    · exact Or.inl ((H.initial _).mpr h.symm)
    let z := space (c p)
    have h₀ : c.symm (event (-1) z) ∈ S₀ := by
      rw [H.initial,c.right_inv (H.point zero_lt_one z),event_time]
    refine Or.inr ⟨_,h₀,?_⟩
    have he := H.vertical_path z (neg_pos.mpr (H.negative p)) (neg_lt.mp h)
    rwa [neg_neg,show event (c p 0) z = c p from reassemble _,c.left_inv (H.source _)] at he
  rintro (h|⟨q,hq,he⟩)
  · exact ((H.initial _).mp h).symm.le
  exact (((H.initial _).mp hq).symm.trans_lt (H.increasing he)).le

theorem Slice.part (D : Set X) : futurePart P S₀ D = {p ∈ D | -1 ≤ c p 0} := by
  ext p
  exact and_congr_right fun _ => H.above.symm

theorem Slice.coordinates {D : Set X} {p : X} (hp : p ∈ futurePart P S₀ D) :
    -c p 0 ∈ Ioc (0 : ℝ) 1 ∧ space (c p) ∈ Geometry.labels c D (-c p 0) := by
  rw [H.part] at hp
  refine ⟨⟨neg_pos.mpr (H.negative p),neg_le.mp hp.2⟩,?_⟩
  change c.symm (event _ _) ∈ D
  rw [neg_neg,reassemble,c.left_inv (H.source p)]
  exact hp.1

end Geometry

end TruthMines.Results.VacuumPastContinuation
