module

public import TruthMines.Results.VacuumPastContinuation.EdgeNormal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # All marked window conditions for cumulative continuation -/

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

namespace Edge

variable {X : Type*} [TopologicalSpace X] {P : Presentation X} {S₀ : Set X} {c : Chart X}
  (E : Edge P S₀ c) {q : V}

theorem acausal : ∀ p ∈ E.lift '' foot E.R E.R,
    ∀ p' ∈ E.lift '' foot E.R E.R, ¬reaches P p p' := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ h
  have hh := E.slice.increasing h
  rw [E.temporal (E.margin hx),E.temporal (E.margin hy),hx.1,hy.1] at hh
  exact (lt_irrefl _) hh

theorem after_initial (hq : q ∈ foot E.R E.R) :
    ∃ p ∈ S₀, reaches P p (E.lift q) := by
  let z := space (E.F q)
  have hi : c.symm (event (-1) z) ∈ S₀ := by
    rw [E.slice.initial, c.right_inv (E.slice.point zero_lt_one z),event_time]
  have he : E.F q = event (-E.R) z := by
    have ht := (E.preserve q (E.margin hq)).trans hq.1
    rw [← ht]
    exact (reassemble _).symm
  refine ⟨_,hi,?_⟩
  have hh := E.slice.path (z := z) E.pos E.short (idle E.pos E.short.le)
  simp only [atLabel,zero_add] at hh
  rw [lift,Function.comp_apply,he]
  exact hh

def window : Window P S₀ E.R E.limit E.lift where
  chart := E.chart
  ok := E.ok
  domain := by rw [E.target]; exact E.domain
  agreement := E.agreement
  δ := E.R
  pos := E.pos
  margin := by rw [E.target]; exact E.margin
  acausal := E.acausal
  future _ hq := Or.inr (E.after_initial hq)
  temporal _ hq := E.normal_future hq
  positive _ hq := E.positive hq
  clock _ hq := E.clock hq
  lengths _ hq := E.lengths hq
  drift _ hq := (E.adm hq).1
  side _ hq := E.exit hq

end Edge

end Geometry

end TruthMines.Results.VacuumPastContinuation
