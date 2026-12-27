module

public import TruthMines.Results.VacuumPastContinuation.Supremum
public import TruthMines.Results.VacuumPastContinuation.CompactVariation
public import TruthMines.Results.VacuumPastContinuation.FuturePart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A past reaching strictly beyond the initial slice with compact future closure -/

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

theorem Slice.point_past [T2Space X] [SecondCountableTopology X] (z : X) :
    let D := {p | reaches P p z}
    past P D ∧ IsCompact (closure (D ∩ S₀)) ∧ integrated P c D < ⊤ := by
  intro D
  have hp : past P D := by
    intro p q hr hq
    exact (reaches_iff P H.marked).mpr (((reaches_iff P H.marked).mp hr).trans
      ((reaches_iff P H.marked).mp hq))
  let dev := asDevelopment P H.marked
  obtain ⟨aux⟩ := exists_auxExhaustionData4 dev
  obtain ⟨_,K,_,hk,_,hu⟩ := aux.exists_uniform_auxLength_and_compact_hull_from_slice z
  have he : futurePart P S₀ D ⊆ K := by
    rintro x ⟨hx,ht⟩
    have ha : inCausalFutureOfSet4 dev dev.cauchySlice x := by
      rcases ht with h|⟨q,hq,hr⟩
      · exact Or.inl h
      exact Or.inr ⟨q,hq,(reaches_iff P H.marked).mp hr⟩
    obtain ⟨a,b,γ,hab,hγ,hx',hz⟩ := (reaches_iff P H.marked).mp hx
    rw [← hx'] at ha ⊢
    exact (hu hγ ha hz).2 _ (left_mem_Icc.mpr hab.le)
  have hc := hk.of_isClosed_subset isClosed_closure (closure_minimal he hk.isClosed)
  refine ⟨hp,hc.of_isClosed_subset isClosed_closure
    (closure_mono (fun _ h => ⟨h.1,Or.inl h.2⟩)),H.finite_cost (H.compact_finite ?_)⟩
  rwa [← H.part]

theorem Slice.realization [T2Space X] [SecondCountableTopology X] :
    ∃ D, past P D ∧ IsCompact (closure (D ∩ S₀)) ∧ integrated P c D < ⊤ ∧
      ∃ p ∈ S₀, p ∈ D ∧ ∃ q ∈ D, reaches P p q := by
  let z := (0 : Space)
  obtain ⟨hp,ht,hi⟩ := H.point_past (c.symm (event (-(1/4)) z))
  have hh := H.vertical_path z (by norm_num : (0:ℝ) < 1/4) (by norm_num : (1:ℝ)/4 < 1/2)
  have hv := H.vertical_path z (by norm_num : (0:ℝ) < 1/2) (by norm_num : (1:ℝ)/2 < 1)
  refine ⟨_,hp,ht,hi,_,?_,hp _ _ hv hh,_,hh,hv⟩
  rw [H.initial,c.right_inv (H.point zero_lt_one z),event_time]

end Geometry

end TruthMines.Results.VacuumPastContinuation
