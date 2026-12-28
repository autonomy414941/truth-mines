module

public import TruthMines.Results.VacuumPastContinuation.MarginSlope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Transversality of the smoothed optical graph -/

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

theorem cost_le (h : Near S x) : W.w (W.center x) ≤ 1 := by
  have hs := W.tiny (W.range h)
  exact (le_mul_of_one_le_left (W.pos _ (W.range h).1).le
    (by linarith [S.large] : 1 ≤ 16*S.K)).trans hs

theorem gradient (h : Near S x) (v : Space) :
    |fderiv ℝ W.graph x v| ≤ 4*S.K*‖v‖ := by
  have hk := S.kpos
  have hc := W.inc _ (W.range h).1
  have hd := W.speed _ (W.range h).1
  rw [W.graph_d h,W.center_d h,abs_mul,abs_of_nonneg (by linarith :
    0 ≤ 1-deriv W.w (W.center x))]
  have hr := (W.radius_d h v).trans
    (mul_le_of_le_one_left (norm_nonneg _) (W.cost_le h))
  refine (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans
    ((S.m_rate (W.radius_pos h) _ _).trans ?_)
  linarith [mul_le_mul_of_nonneg_left hr hk.le]

theorem radial_cost (h : Near S x) :
    4*S.K*W.radius x + 2*S.K*|fderiv ℝ W.radius x x| ≤ S.gain*S.f x/2 := by
  have hk := S.kpos
  have hw := W.pos _ (W.range h).1
  have hr := W.radius_pos h
  have hg := S.gain_pos
  have hf := S.f_lower h.time
  have hrm := W.radius_margin h
  have hs := W.room _ (W.range h)
  have hK := S.large
  have h₁ : 64*S.K^2*W.w (W.center x) ≤ S.gain*S.f x := by
    have h2 : W.center x ≤ 2*S.f x := by
      have hh := (abs_le.mp (W.approx h)).1
      linarith [W.reduced (W.range h)]
    linarith [hs.height, mul_le_mul_of_nonneg_left h2 hg.le]
  have h₂ : 128*S.K^2*W.w (W.center x)*‖x‖ ≤ S.K*S.gain*S.f x := by
    linarith [mul_le_mul_of_nonneg_right hs.size (norm_nonneg x),
      mul_le_mul_of_nonneg_left hf hg.le]
  have he : 4*S.K*W.radius x ≤ S.gain*S.f x/4 := by
    have he' := mul_le_mul_of_nonneg_right (show 1 ≤ 64*S.K^2 by nlinarith) hw.le
    linarith
  have he' : 2*S.K*|fderiv ℝ W.radius x x| ≤ S.gain*S.f x/4 := by
    apply le_of_mul_le_mul_left _ hk
    linarith [mul_le_mul_of_nonneg_left (W.radius_d h x) (sq_nonneg S.K),
      mul_nonneg (sq_nonneg S.K) (abs_nonneg (fderiv ℝ W.radius x x))]
  linarith

theorem outward (h : Near S x) :
    S.gain/(4*S.K)*‖x‖ ≤ fderiv ℝ W.graph x x := by
  have hk := S.kpos
  have hp := W.radius_pos h
  have hg := S.gain_pos
  have ht : S.f x + 2*S.K*W.radius x < S.T := by
    have h₁ := W.radius_le h
    have h₂ := W.reduced h.low
    linarith [h.double,S.f_norm x,h.2.2,S.pos]
  have hh : S.gain*S.f x/2 ≤ fderiv ℝ W.center x x := by
    rw [W.center_d h]
    refine le_trans ?_ (S.m_gain hp _ ht)
    linarith [W.radial_cost h]
  rw [W.graph_d h]
  have hs := W.speed _ (W.range h).1
  have hf := S.f_nonneg x
  refine le_trans (b := (1/2)*(S.gain*S.f x/2)) ?_
    (mul_le_mul (by linarith) hh (by positivity) (by linarith))
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : 0 < 4*S.K)).mpr
  linarith [mul_le_mul_of_nonneg_left (S.f_lower h.time) hg.le]

end Margin

end Travel

end TruthMines.Results.VacuumPastContinuation
