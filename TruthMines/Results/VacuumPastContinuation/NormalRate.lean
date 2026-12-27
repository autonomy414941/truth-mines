module

public import TruthMines.Results.VacuumPastContinuation.TestContinuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The lapse cancels in the variation estimate along a normal line -/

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

def rate (g : Tensor) (q u v : V) := fderiv ℝ (fun y => quad (g y) v) q u

theorem vertical_rate {g : Tensor} {q : V} {A : ℝ} (h : Block (g q))
    (ha : variationLe g q A) (v : V) :
    |rate g q (event 1 0) v| ≤ A * sizeSq (g q) v := by
  have hp := ha (event 1 0) v
  rw [h.clock,mul_comm A,mul_assoc] at hp
  exact le_of_mul_le_mul_left hp (Real.sqrt_pos.mpr h.time)

theorem size_parts {m : Mat} (h : Block m) (v : V) :
    sizeSq m v = sizeSq m (event 0 (space v)) + v 0^2 * sizeSq m (event 1 0) := by
  rw [h.size,spatial_size,h.clock]
  ring

theorem size_signed {m : Mat} (h : Block m) (v : V) :
    sizeSq m v = quad m (event 0 (space v)) - v 0^2 * quad m (event 1 0) := by
  rw [h.size,h.split,h.split]
  simp only [space_event,event_time,length_zero]
  ring

def changeRate (g : Tensor) (q v : V) :=
  -rate g q (event 1 0) (event 0 (space v)) + v 0^2 * rate g q (event 1 0) (event 1 0)

theorem changeRate_le {g : Tensor} {q : V} {A : ℝ} (h : Block (g q))
    (ha : variationLe g q A) (v : V) :
    |changeRate g q v| ≤ A * sizeSq (g q) v := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg,abs_mul,abs_of_nonneg (sq_nonneg (v 0)),size_parts h v]
  refine (add_le_add (vertical_rate h ha _) (mul_le_mul_of_nonneg_left
    (vertical_rate h ha _) (sq_nonneg _))).trans ?_
  exact le_of_eq (by ring)

variable {X : Type*} [TopologicalSpace X] {P : Presentation X} {S₀ : Set X} {c : Chart X}
  (H : Slice P S₀ c)

include H

theorem Slice.rate_deriv {t : ℝ} (ht : 0 < t) (x : Space) (v : V) :
    HasDerivAt (fun s => quad (form P c.symm (event (-s) x)) v)
      (-rate (form P c.symm) (event (-t) x) (event 1 0) v) t := by
  have hf : HasDerivAt (fun s => event (-s) x) (-(event 1 0)) t := by
    simp only [event_sum,one_smul,neg_smul,map_zero,add_zero]
    simpa using (((hasDerivAt_id' t).neg.smul_const timeUnit).add_const (includeSpace x))
  have hd : DifferentiableAt ℝ (fun q => quad (form P c.symm q) v) (event (-t) x) :=
    (H.quad_smooth (p := event (-t) x) contDiffAt_id (neg_lt_zero.mpr ht) contDiffAt_const).differentiableAt
      (by simp)
  simpa only [Function.comp_def,rate,map_neg] using! hd.hasFDerivAt.comp_hasDerivAt t hf

theorem Slice.positive_deriv {t : ℝ} (ht : 0 < t) (x : Space) (v : V) :
    HasDerivAt (fun s => sizeSq (form P c.symm (event (-s) x)) v)
      (changeRate (form P c.symm) (event (-t) x) v) t := by
  have hd := (H.rate_deriv ht x (event 0 (space v))).sub
    ((H.rate_deriv ht x (event 1 0)).const_mul (v 0^2))
  rw [mul_neg,sub_neg_eq_add] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with s hs
  exact size_signed (H.block (neg_lt_zero.mpr hs : event (-s) x 0 < 0)) v

end Geometry

end TruthMines.Results.VacuumPastContinuation
