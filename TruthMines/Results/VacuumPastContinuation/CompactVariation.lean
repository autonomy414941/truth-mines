module

public import TruthMines.Results.VacuumPastContinuation.TestContinuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Compactness gives a constant variation majorant in every splitting -/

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

theorem Slice.compact_bound {K : Set V} (hk : IsCompact K) (ht : K ⊆ c.target) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ q ∈ K, variationLe (form P c.symm) q L := by
  let f (p : V × V × V) := test (form P c.symm) p.1 p.2.1 p.2.2
  have hc : ContinuousOn f (K ×ˢ unit ×ˢ unit) := by
    intro p hp
    exact (H.test_cont (H.target.mp (ht hp.1)) hp.2.1 hp.2.2).continuousWithinAt
  obtain ⟨L,hL⟩ := (hk.prod (unit_compact.prod unit_compact)).exists_bound_of_continuousOn hc
  refine ⟨max L 0,le_max_right _ _,fun q hq => H.test_all (H.target.mp (ht hq)) ?_⟩
  intro w hw v hv
  exact (le_abs_self _).trans ((hL (q,w,v) ⟨hq,hw,hv⟩).trans (le_max_left _ _))

theorem Slice.compact_finite {D : Set X} (h : IsCompact (closure {p ∈ D | -1 ≤ c p 0})) :
    finiteVariation P c D := by
  obtain ⟨L,hn,hL⟩ := H.compact_bound (h.image H.continuous)
    (image_subset_iff.mpr (fun x _ => c.map_source (H.source x)))
  refine ⟨fun _ => L,continuousOn_const,integrableOn_const (by simp),fun s hs =>
    ⟨hn,fun x hx => hL _ ?_⟩⟩
  have he := c.right_inv (H.point hs.1 x)
  refine ⟨_,subset_closure ⟨hx,?_⟩,he⟩
  rw [he,event_time]
  exact neg_le_neg hs.2

end Geometry

end TruthMines.Results.VacuumPastContinuation
