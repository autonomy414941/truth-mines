module

public import TruthMines.Results.VacuumPastContinuation.ConstructEdge
public import TruthMines.Results.VacuumPastContinuation.PastBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TruthMines.Results.VacuumCumulativeContinuation.Solution

/-! # An endpoint at the excluded time contradicts the global chart -/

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

universe u

variable {X : Type u} [TopologicalSpace X] {P : Presentation X} {S₀ : Set X} {c : Chart X}
  (E : Edge P S₀ c)

include E

theorem Edge.unattainable (x : X) :
    ¬ ∀ O ∈ 𝓝 x, ∃ a : ℝ, 0 < a ∧ ∀ q ∈ cone E.R, -a < q 0 → E.lift q ∈ O := by
  intro h
  have hn := E.slice.negative x
  have hc : Continuous (fun p : X => c p 0) :=
    (EuclideanSpace.proj 0 : V →L[ℝ] ℝ).continuous.comp E.slice.continuous
  have ho : {p : X | c p 0 < c x 0 / 2} ∈ 𝓝 x :=
    hc.continuousAt.preimage_mem_nhds (gt_mem_nhds (by linarith : c x 0 < c x 0 / 2))
  obtain ⟨a,ha,hu⟩ := h _ ho
  let s := min E.R (min (a/2) (-c x 0 / 2))
  have hs : 0 < s := lt_min E.pos (lt_min (half_pos ha) (half_pos (neg_pos.mpr hn)))
  have hr : s ≤ E.R := min_le_left _ _
  have hab : s < a := (min_le_of_right_le (min_le_left _ _)).trans_lt (half_lt_self ha)
  have hb : s ≤ -c x 0 / 2 := min_le_of_right_le (min_le_right _ _)
  have hq : event (-s) 0 ∈ cone E.R :=
    ⟨neg_le_neg hr,neg_lt_zero.mpr hs,by simpa using hs.le⟩
  have he : c (E.lift (event (-s) 0)) 0 < c x 0 / 2 := hu _ hq (neg_lt_neg hab)
  rw [E.temporal (E.domain hq),event_time] at he
  linarith

variable [T2Space X] [SecondCountableTopology X] [ConnectedSpace X]

theorem Edge.exclude (hm : maximal P S₀) : False := by
  obtain ⟨ε,hε,h⟩ := VacuumCumulativeContinuation.cumulativeContinuation.{u}
    E.limit E.large_limit
  obtain ⟨x,hx⟩ := h X P S₀ hm E.R E.pos E.lift E.window (E.growth hε)
  exact E.unattainable x hx

omit E in
theorem Slice.precompact (hm : maximal P S₀) (H : Slice P S₀ c)
    {D : Set X} (hp : past P D) (ht : IsCompact (closure (D ∩ S₀)))
    (h : finiteVariation P c D) : IsCompact (closure {p ∈ D | -1 ≤ c p 0}) := by
  obtain ⟨A,hc,hi,ha⟩ := h
  have hb : Bounds P S₀ c D A := ⟨⟨H,hp,ht⟩,hc,hi,fun _ hs => (ha _ hs).1,fun _ hs => (ha _ hs).2⟩
  by_contra he
  obtain ⟨E'⟩ := hb.edge he
  exact E'.exclude hm

end Geometry

end TruthMines.Results.VacuumPastContinuation
