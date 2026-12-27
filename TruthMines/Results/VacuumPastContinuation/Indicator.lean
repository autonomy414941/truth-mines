module

public import TruthMines.Results.VacuumPastContinuation.Quadratic
public import TruthMines.Results.VacuumPastContinuation.Slice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The optical metric and its causal speed test -/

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

def atLabel (z : Space) (s : ℝ) (x : Space) : V := event (-s) (x+z)

@[simp] theorem atLabel_time (z x : Space) (s : ℝ) : atLabel z s x 0 = -s := rfl

@[simp] theorem atLabel_space (z x : Space) (s : ℝ) : space (atLabel z s x) = x+z :=
  space_event _ _

variable {X : Type*} [TopologicalSpace X] {P : Presentation X} {S₀ : Set X} {c : Chart X}
  (H : Slice P S₀ c)

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → V} {v : E → V} {p : E}

include H

theorem Slice.quad_smooth (hf : ContDiffAt ℝ ∞ f p) (hp : f p 0 < 0)
    (hv : ContDiffAt ℝ ∞ v p) :
    ContDiffAt ℝ ∞ (fun y => quad (form P c.symm (f y)) (v y)) p := by
  have h (i j : Idx) : ContDiffAt ℝ ∞ (fun y => form P c.symm (f y) i j) p :=
    (H.regular hp i j).comp p hf
  have h' (i : Idx) : ContDiffAt ℝ ∞ (fun y => v y i) p :=
    (EuclideanSpace.proj i : V →L[ℝ] ℝ).contDiff.contDiffAt.comp p hv
  simp only [quad, dotProduct, Matrix.mulVec]
  fun_prop

theorem Slice.size_smooth (hf : ContDiffAt ℝ ∞ f p) (hp : f p 0 < 0)
    (hv : ContDiffAt ℝ ∞ v p) :
    ContDiffAt ℝ ∞ (fun y => sizeSq (form P c.symm (f y)) (v y)) p := by
  apply (H.quad_smooth hf hp hv).sub
  have h : ContDiffAt ℝ ∞ (fun y => form P c.symm (f y) 0 0) p := (H.regular hp 0 0).comp p hf
  have h' : ContDiffAt ℝ ∞ (fun y => v y 0) p :=
    (EuclideanSpace.proj 0 : V →L[ℝ] ℝ).contDiff.contDiffAt.comp p hv
  fun_prop

end

def Slice.sound (H : Slice P S₀ c) (z : Space) : Optics where
  F s x v := optical (form P c.symm (atLabel z s x)) v
  scale := by
    intro s _ x v r
    rw [optical,optical,length_scale,mul_div_assoc]
  combine := fun t hs x => (H.block (neg_lt_zero.mpr hs : atLabel z t x 0 < 0)).convex
  smooth := by
    intro t ht x v
    let f (p : ℝ × Space × Space) := atLabel z p.1 p.2.1
    have hf : ContDiffAt ℝ ∞ f (t,x,v) := by
      simp only [f,atLabel,event_sum]
      fun_prop
    have hp : f (t,x,v) 0 < 0 := neg_lt_zero.mpr ht
    have hv : ContDiffAt ℝ ∞ (fun p : ℝ × Space × Space => event 0 p.2.2) (t,x,v) := by
      simp only [event_sum]
      fun_prop
    simp only [optical,← spatial_size]
    exact (H.size_smooth hf hp hv).div ((H.regular hp 0 0).neg.comp _ hf)
      (H.block hp).time.ne'

theorem Block.test {m : Mat} (h : Block m) (v : V) (hv : 0 < v 0) :
    quad m v ≤ 0 ↔ optical m ((-v 0)⁻¹ • space v) ≤ 1 := by
  rw [h.split,h.light,length_scale,inv_pow,neg_sq,inv_mul_le_iff₀ (sq_pos_of_pos hv)]
  constructor <;> intro he <;> linarith

end Geometry

end TruthMines.Results.VacuumPastContinuation
