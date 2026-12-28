module

public import TruthMines.Results.VacuumPastContinuation.RadialSlope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Strict exterior outflow across the regularized arrival graph -/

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
namespace Travel

variable {O : Optics} {S : Stage O} {G : Guard S} {x y v : Space} {s t r u : ℝ}

namespace Margin

variable (W : Margin G)

theorem good (h : Near S x) : G.good (W.graph x) x := by
  apply W.enclosed h
  have hm := W.range h
  exact left_mem_Icc.mpr (by unfold graph; linarith [W.pos _ hm.1,hm.2,S.pos])

theorem slow_optical (h : Near S x) (hv : O.F (W.graph x) x v ≤ 1)
    (hs : |s - W.center x| ≤ W.w (W.center x))
    (hy : ‖y-x‖ ≤ W.w (W.center x)) :
    O.F s y ((1-deriv W.w (W.center x)/2) • v) ≤ 1 := by
  have hu := W.range h
  have hv' := G.fast _ _ (W.good h) v hv
  have h0 := (W.room _ hu).optical x h.2.1 _ hv' hv s hs y hy
  have p := W.inc _ hu.1
  have q := W.speed _ hu.1
  have hs' : 0 < s := by linarith [(abs_le.mp hs).1,W.reduced hu,hu.1]
  rw [O.scale s hs']
  refine (mul_le_mul_of_nonneg_left h0 (sq_nonneg _)).trans ?_
  have hh : 0 ≤ 1-deriv W.w (W.center x)/2 := by linarith
  have hh' : (1-deriv W.w (W.center x)/2)^2 ≤ 1-deriv W.w (W.center x)/2 :=
    by rw [sq]; exact mul_le_of_le_one_left hh (by linarith)
  refine (mul_le_mul_of_nonneg_right hh' (by positivity)).trans ?_
  nlinarith [sq_nonneg (deriv W.w (W.center x))]

theorem derivative_reserve (h : Near S x) (hv : O.F (W.graph x) x v ≤ 1) :
    (1-deriv W.w (W.center x)/2)*fderiv ℝ W.center x v ≤ 1 + deriv W.w (W.center x)/4 := by
  let d := deriv W.w (W.center x)
  let z := (1-d/2) • v
  have hu := W.range h
  have hp : 0 < d := W.inc _ hu.1
  have hq : d ≤ 1/4 := W.speed _ hu.1
  have hw := W.pos _ hu.1
  have hk := S.kpos
  have hz : ‖z‖ ≤ S.K := by
    unfold z
    rw [norm_smul,Real.norm_of_nonneg (by linarith : 0 ≤ 1-d/2)]
    exact (mul_le_of_le_one_left (norm_nonneg v) (by linarith)).trans
      (G.fast _ _ (W.good h) v hv)
  have hr : 8*S.K*W.radius x ≤ W.w (W.center x) := by
    linarith [W.radius_margin h,hw]
  have ht : W.center x + W.w (W.center x) ≤ S.T := by linarith [W.reduced hu,hu.2]
  have hd := S.m_flight (v := z) hw ht (W.approx h) (W.radius_pos h) hr
    (fun _ hs _ hy => W.slow_optical h hv hs hy) (fderiv ℝ W.radius x z)
  have he : fderiv ℝ W.center x z ≤ 1+d/4 := by
    rw [W.center_d h]
    refine hd.trans (add_le_add le_rfl ?_)
    have h1 := (W.radius_d h z).trans (mul_le_mul_of_nonneg_left hz hw.le)
    have h2 : 8*S.K^2*W.w (W.center x) ≤ d := (W.room _ hu).slope
    linarith [mul_le_mul_of_nonneg_left h1 hk.le]
  unfold z d at he
  rwa [map_smul,smul_eq_mul] at he

theorem outflow (h : Near S x) (hv : O.F (W.graph x) x v ≤ 1) :
    fderiv ℝ W.graph x v < 1 := by
  rw [W.graph_d h]
  have hp := W.inc _ (W.range h).1
  have hq := W.speed _ (W.range h).1
  have H := mul_le_mul_of_nonneg_left (W.derivative_reserve h hv)
    (show 0 ≤ 1-deriv W.w (W.center x) by linarith)
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 1-deriv W.w (W.center x)/2 by linarith)
  linarith [sq_nonneg (deriv W.w (W.center x))]

end Margin

end Travel

end TruthMines.Results.VacuumPastContinuation
