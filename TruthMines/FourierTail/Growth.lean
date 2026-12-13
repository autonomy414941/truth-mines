module

public import TruthMines.FourierTail.Profile

/-!
# Rescaling a frequency budget
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.FourierTail

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open Finset


namespace Budget

variable {a b x y r : ℝ} {M : Budget a b}

lemma grow (M : Budget a b) (hx : 0 < x) (hy : 1 ≤ y) :
    M.value (x*y) ≤ M.value x * y^b := by
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hx b)
  refine (M.upper hx (le_mul_of_one_le_right hx.le hy)).trans_eq ?_
  rw [Real.mul_rpow hx.le (zero_le_one.trans hy)]
  ring

lemma gain (M : Budget a b) (hx : 0 < x) (hy : 1 ≤ y) :
    M.value x * y^a ≤ M.value (x*y) := by
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hx a)
  refine le_trans (le_of_eq ?_) (M.lower hx (le_mul_of_one_le_right hx.le hy))
  rw [Real.mul_rpow hx.le (zero_le_one.trans hy)]
  ring

lemma scaled (M : Budget a b) (ha : 0 < a) (hr : 0 < r) (hy : 0 ≤ y) :
    M.value (2/r * (2*π*y)) ≤
      M.value r⁻¹ * (2:ℝ)^b * ((2*π)^b * (1+y)^b) := by
  have he : 1 ≤ 2*(2*π*(1+y)) := by nlinarith [Real.two_le_pi,Real.pi_pos]
  have hm := M.pos (inv_pos.mpr hr)
  rcases hy.eq_or_lt with rfl|hy
  · rw [mul_zero,mul_zero,M.zero]
    positivity
  have hc : 2/r * (2*π*y) ≤ r⁻¹ * (2*(2*π*(1+y))) := by
    rw [div_eq_mul_inv,mul_comm 2 r⁻¹,mul_assoc]
    gcongr
    linarith
  refine ((M.mono ha (by positivity) hc).trans (M.grow (inv_pos.mpr hr) he)).trans_eq ?_
  rw [Real.mul_rpow (by norm_num) (by positivity),Real.mul_rpow (by positivity) (by positivity),
    mul_assoc]

end Budget

end TruthMines.FourierTail
