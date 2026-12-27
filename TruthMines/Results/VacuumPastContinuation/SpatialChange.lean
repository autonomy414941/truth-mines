module

public import TruthMines.Results.VacuumPastContinuation.CenterLabels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The time preserving coordinate change and its differential -/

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

def turn (z : Space) (q : V) := event (q 0) (W.project (label z q))

@[simp] theorem turn_time (z : Space) (q : V) : turn W z q 0 = q 0 := rfl

@[simp] theorem turn_space (z : Space) (q : V) :
    space (turn W z q) = W.project (label z q) := space_event _ _

theorem turn_inj (z : Space) : InjOn (turn W z) (tube S z) := by
  intro p hp q hq he
  have h0 := congrArg (fun x : V => x 0) he
  change p 0 = q 0 at h0
  have hx := congrArg space he
  rw [turn_space,turn_space,label,label,h0] at hx
  have h1 : space p = space q := by
    simpa using W.project_inj (neg_pos.mpr hq.1) hp.2 hq.2 hx
  exact vec_ext h0 (fun i => congrArg (fun x : Space => x i) h1)

theorem turn_smooth (hq : q ∈ tube S z) : ContDiffAt ℝ ∞ (turn W z) q := by
  have h := (W.scale_smooth (p := label z q) (neg_pos.mpr hq.1) hq.2).smul
    (contDiffAt_snd (p := label z q))
  have hh : ContDiffAt ℝ ∞ (W.project ∘ label z) q :=
    ContDiffAt.comp q (g := W.project) h (label_smooth z).contDiffAt
  exact join.contDiff.contDiffAt.comp (f := fun p => (timeProj p,(W.project ∘ label z) p))
    q (timeProj.contDiff.contDiffAt.prodMk hh)

theorem turn_d (hq : q ∈ tube S z) (v : V) :
    fderiv ℝ (turn W z) q v = event (v 0) (W.diff (label z q) (localMap v)) := by
  have h : ContDiffAt ℝ ∞ W.project (label z q) :=
    (W.scale_smooth (p := label z q) (neg_pos.mpr hq.1) hq.2).smul contDiffAt_snd
  have hh := ((h.differentiableAt (by simp)).hasFDerivAt.comp q (label_d z q))
  have hd := join.hasFDerivAt.comp (f := fun p => (timeProj p,(W.project ∘ label z) p))
    q (timeProj.hasFDerivAt.prodMk hh)
  have he : fderiv ℝ (turn W z) q v =
      event (v 0) (fderiv ℝ W.project (label z q) (localMap v)) :=
    congrArg (fun L : V →L[ℝ] V => L v) hd.fderiv
  rw [he,W.project_diff (p := label z q) (neg_pos.mpr hq.1) hq.2]

theorem regular (hq : q ∈ tube S z) : Function.Injective (fderiv ℝ (turn W z) q) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro v hv
  have hv0 := congrArg (fun w : V => w 0) hv
  rw [turn_d W hq] at hv0
  change v 0 = 0 at hv0
  have hvs := congrArg space hv
  rw [turn_d W hq,space_event,localMap_apply,hv0,neg_zero] at hvs
  obtain ⟨C⟩ := exists_switchCost
  have he := W.inverse_bound C (p := label z q) (neg_pos.mpr hq.1) hq.2 (space v)
  rw [hvs,show space 0 = 0 from rfl,norm_zero,mul_zero] at he
  have hd := norm_le_zero_iff.mp he
  exact vec_ext hv0 fun i => congrArg (fun w : Space => w i) hd

theorem change (z : Space) : Change (tube S z) (turn W z) :=
  ⟨opens S z,turn_inj W z,fun _ h => turn_smooth W h,fun _ h => regular W h⟩

end Tube

end TruthMines.Results.VacuumPastContinuation
