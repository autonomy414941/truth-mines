module

public import TruthMines.Results.VacuumCurvatureContinuation.TimeTest
import Mathlib.Tactic.Linarith

/-! # Global acausality of entire constant-time sections of the new chart -/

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

namespace Setup

variable {X : Type*} [TopologicalSpace X] {dev : VacuumDevelopment4 X}
  {Φ : V → X} {E : Tetrad} {R Λ M r A T d : ℝ}
  {c : Setup (dev.pullbackMetric Φ) E R Λ M r} (w : c.Width A T)
  (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)

include w W

theorem Width.no_path [T2Space X] (hd : dilation r d) {p q : V} (hp : p ∈ wedge T r)
    (hq : q ∈ wedge T r) (he : q 0 = p 0) :
    ¬ HasFutureCausalCurve4 dev (Φ (c.patch d p)) (Φ (c.patch d q)) := by
  intro h
  obtain ⟨a,b,z,hab,hz,hp',hq',hs⟩ := old_motion W c.ctrl.data.pos
    c.ctrl.data.positive c.facing.clear w.cut (w.inner hd hp) (w.inner hd hq) h
  have hm := w.propagate hab hz hs
  rw [hp',hq'] at hm
  dsimp only at hm
  linarith [(abs_le.mp (w.apart_time hd hp hq he)).2,w.apart hd hp hq,norm_nonneg (q-p)]

theorem Width.base [T2Space X] (hd : dilation r d) {S : ℝ} (hs : 0 < S) (ht : S < T) :
    IsAcausalSet4 dev ((Φ ∘ c.patch d) '' foot S (r*S/16)) := by
  rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
  have hh := base_wedge hs ht c.size.pos
  exact w.no_path W hd (hh hp) (hh hq) (hq.1.trans hp.1.symm)

theorem Width.future (hd : dilation r d) {q : V} (hq : q ∈ wedge T r) :
    inCausalFutureOfSet4 dev dev.cauchySlice (Φ (c.patch d q)) :=
  (forall_shrinkingCone_inCausalFuture_and_reaches_from_base dev c.ctrl.data.pos
    (outflow W c.ctrl.data.positive c.facing.clear)).2 _ (interior_subset (c.patch_at hd (w.full hq)))

end Setup

end Fermi

end TruthMines.Results.VacuumCurvatureContinuation
