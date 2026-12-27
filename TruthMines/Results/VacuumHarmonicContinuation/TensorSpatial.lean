module

public import TruthMines.Results.VacuumHarmonicContinuation.ScalarSpatial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The weighted spatial estimate of the full third jet -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumHarmonicContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open TruthMines.Results.VacuumCumulativeContinuation.Polar
namespace Clock

variable {g : Sym2Field4} {U : Set V} {p : V} {r : ℕ} {d : Idx}

variable {w u : V → ℝ} {z R Λ : ℝ}
theorem tensor_term {a u w z q k e d v f t y x : ℝ}
    (hu : 0 ≤ u) (hw : 0 ≤ w) (he : |e| ≤ z*w) (hd : |d| ≤ z*u + u^2*a)
    (hv : |v| ≤ k*x*q) (hf : |f| ≤ y*x)
    (ht : t = e * ratioSq x u^2 * u + 3*w*ratioSq x u^2*d + 2*w*ratioSq x u*u^2*v) :
    |t*f| ≤ w * ratioSq x u^2 * (u*y) * (4*z*x + 3*u*a*x + 2*k*q) := by
  have h1 : 0 ≤ 3*w*ratioSq x u^2 := by positivity
  have h2 : 0 ≤ 2*w*ratioSq x u*u^2 := by unfold ratioSq; positivity
  rw [ht]
  refine (bound_mul (bound_add (bound_add (bound_mul (bound_mul he (held (sq_nonneg _)))
    (held hu)) (bound_mul (held h1) hd)) (bound_mul (held h2) hv)) hf).trans_eq ?_
  unfold ratioSq
  ring

namespace Patch

variable (b : Patch g U R Λ) (hp : p ∈ outer R) (hw : Weights g p w u z)
include b hp hw

theorem tensor_remainder (i : J) :
    let x := side (T g 3 p)
    let a := traceLen g p
    |derivAlong g p i.succ (tensorW g w u) * spatialFlow g 2 p i.succ| ≤
      w p * ratioSq x (u p)^2 * (u p*mag g 2 p) *
      (4*z*x + 3*u p*a*x + 2*trackK Λ*sourceJ g p) :=
  tensor_term hw.inv_nn hw.nn (hw.grad i) (hw.du_bound i)
    (b.F2_bound hp i.succ) (spatial_bound g p 2 i.succ)
    (tensor_rate b.geo (b.mem hp) hw.reg hw.inv_reg i.succ).rate

theorem tensor_balance :
    let x := side (T g 3 p)
    let a := traceLen g p
    let s := ratioSq x (u p)
    |tensorDiv g w u p - w p*s^3| ≤
      w p*s^2*(96*z*x + 72*u p*a*x + 56*trackK Λ*sourceJ g p) := by
  let x := side (T g 3 p)
  let a := traceLen g p
  let s := ratioSq x (u p)
  have hf := sum_abs3 fun i => b.tensor_remainder hp hw i
  have hd := spatial_product b.geo (b.mem hp) (spatial_step b.geo (b.mem hp) 2)
    (spatial_zero g p 2) (tensor_rate b.geo (b.mem hp) hw.reg hw.inv_reg 0).regular
  have he : w p*s^3 = tensorW g w u p * x^2 := by
    unfold tensorW s x ratioSq
    ring
  have ht : 0 ≤ tensorW g w u p := mul_nonneg (mul_nonneg hw.nn (sq_nonneg _)) hw.inv_nn
  have hk : 0 ≤ trackK Λ := le_trans zero_le_one (track_big b.pos).1
  have hx : 0 ≤ x := side_nn _
  have ha : 0 ≤ a := trace_len_nn _ _
  have hz := hw.pos
  have hu := hw.inv_nn
  have hn := hw.nn
  have hq := sourceJ_nn g p
  have hm := mul_le_mul_of_nonneg_left hw.small
    (show 0 ≤ w p*s^2*(12*z*x+9*u p*a*x+7*trackK Λ*sourceJ g p) by positivity)
  dsimp only [tensorDiv]
  rw [hd,he,add_sub_right_comm,← mul_sub]
  refine (bound_add (bound_mul (held ht) (b.low_spatial hp)) hf).trans ?_
  unfold tensorW
  unfold s x a at hm
  linarith only [hm]

end Patch

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
