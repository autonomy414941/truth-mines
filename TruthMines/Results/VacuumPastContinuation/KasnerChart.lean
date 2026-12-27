module

public import TruthMines.Results.VacuumPastContinuation.FuturePart
public import TruthMines.Results.VacuumCurvatureContinuation.KasnerMetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A global splitting of the nonflat maximal Kasner development -/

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
open Geometry
namespace Example

def mark (f : ℝ → ℝ) (p : V) := event (f (p 0)) (space p)

theorem smooth {f : ℝ → ℝ} {p : V} (h : ContDiffAt ℝ ∞ f (p 0)) :
    ContDiffAt ℝ ∞ (mark f) p := by
  have ht : ContDiffAt ℝ ∞ (fun q : V => f (q 0)) p :=
    h.comp p (coordCLM4 0).contDiff.contDiffAt
  have hs : ContDiffAt ℝ ∞ space p := spatialMap.contDiff.contDiffAt
  unfold mark
  simp only [event_sum]
  exact (ht.smul contDiffAt_const).add (includeSpace.contDiff.contDiffAt.comp p hs)

theorem jac {f : ℝ → ℝ} {p : V} {r : ℝ} (h : HasDerivAt f r (p 0)) (j i : Idx) :
    pderivE4 j (fun q => mark f q i) p =
      if i = j then (if i = 0 then r else 1) else 0 := by
  cases i using Fin.cases with
  | zero =>
    simpa only [mark,event_time,ite_true,eq_comm] using! Kasner.time_deriv p h j
  | succ i =>
    simp only [mark,event_space,space_apply',pderivE4_coord_self,Fin.succ_ne_zero,
      ite_false,eq_comm]

theorem sign {f : ℝ → ℝ} {p : V} {r : ℝ}
    (hf : ContDiffAt ℝ ∞ f (p 0)) (h : HasDerivAt f r (p 0)) (hr : 0 < r) :
    0 < LinearMap.det (fderiv ℝ (mark f) p).toLinearMap := by
  have he : jacMatrix4 (mark f) p = Matrix.diagonal (fun i => if i = 0 then r else 1) := by
    ext i j
    simp [jacMatrix4,jac h,Matrix.diagonal_apply]
  rw [← jacMatrix4_det_eq_linearMap_det ((smooth hf).differentiableAt (by simp)),he,
    Matrix.det_diagonal,Fin.prod_univ_four]
  simpa

def compress (s : ℝ) := -Real.exp (-s)
def expand (s : ℝ) := -Real.log (-s)

theorem csm (p : V) : ContDiffAt ℝ ∞ compress (p 0) := by unfold compress; fun_prop

theorem esm {p : V} (h : p 0 < 0) : ContDiffAt ℝ ∞ expand (p 0) := by
  unfold expand
  exact (contDiffAt_id.neg.log (neg_pos.mpr h).ne').neg

theorem cd (p : V) : HasDerivAt compress (Real.exp (-p 0)) (p 0) := by
  simpa only [mul_neg,mul_one,neg_neg] using! (((hasDerivAt_id' (p 0)).neg.exp).neg)

theorem ed {p : V} (h : p 0 < 0) : HasDerivAt expand (-p 0)⁻¹ (p 0) := by
  simpa only [neg_div,one_div,neg_neg] using! (((hasDerivAt_id' (p 0)).neg.log (neg_pos.mpr h).ne').neg)

def chart : Chart V where
  toFun := mark compress
  invFun := mark expand
  source := univ
  target := {q | q 0 < 0}
  map_source' := fun p _ => neg_lt_zero.mpr (Real.exp_pos _)
  map_target' := fun _ _ => trivial
  left_inv' := by
    intro x _
    simp [mark,expand,compress]
  right_inv' := by
    intro q hq
    simp only [mark,compress,expand,event_time,space_event,neg_neg,Real.exp_log (neg_pos.mpr hq),
      reassemble]
  open_source := isOpen_univ
  open_target := isOpen_lt (coordCLM4 0).continuous continuous_const
  continuousOn_toFun := fun p _ => (smooth (csm p)).continuousAt.continuousWithinAt
  continuousOn_invFun := fun _ hp => (smooth (esm hp)).continuousAt.continuousWithinAt

end Example

end TruthMines.Results.VacuumPastContinuation
