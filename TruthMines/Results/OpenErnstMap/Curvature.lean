module

public import TruthMines.Results.OpenErnstMap.Late
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open Filter Set Real
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness
open TruthMines.Results.StationaryPrehorizonClosure
open TruthMines.Results.ErnstFiberRigidity

open TruthMines.Core.Analysis.VanishingOrder

namespace TruthMines.Results.OpenErnstMap

/-! # The first curvature coefficient of the horizontal plane field -/

def factor (g : Sym2Field4) (q : Vec4) :=
  (c g q * (c g q ^ 2 - X g q * g q 3 3))⁻¹

def weight (g : Sym2Field4) (q : Vec4) := density g q * factor g q

variable {g : Sym2Field4} {U : Set Vec4} {ψ : Scalar} {p : Vec4} {Z : Height}
  {k n : ℕ} {b : ℂ}

lemma factor_smooth (h : Stationary g U) (hr : Regular g U p) :
    ContDiffAt ℝ ∞ (factor g) p :=
  ((h.smoothα hr.mem 3).mul (((h.smoothα hr.mem 3).pow 2).sub
    ((h.smoothα hr.mem 0).mul (h.metric hr.mem 3 3)))).inv
    (mul_pos hr.trans hr.coeff).ne'

lemma weight_smooth (h : Stationary g U) (hr : Regular g U p) :
    ContDiffAt ℝ ∞ (weight g) p :=
  (h.smoothDensity hr.mem).mul (factor_smooth h hr)

lemma weight_pos (h : Stationary g U) (hr : Regular g U p) :
    0 < weight g p :=
  mul_pos (h.density_pos hr.mem) (inv_pos.mpr (mul_pos hr.trans hr.coeff))

lemma curvature_expansion (h : Stationary g U) (hr : Regular g U p) :
    curvature g p - W g 2 p * weight g p =
      (X g p * (mixed g 2 p * Q g 1 p - mixed g 1 p * Q g 2 p) +
       u g 2 p * (mixed g 1 p * c g p) - u g 1 p * (mixed g 2 p * c g p)) * factor g p := by
  rw [h.curvature_eq hr, h.twistScreen_eq hr,weight,factor]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

namespace Late
variable (h : Late g U ψ p Z k)
include h

lemma along_cont {f : Scalar} (hf : ContDiffAt ℝ ∞ f p) :
    ContinuousAt (f ∘ diskMap Z p) 0 := by
  rw [ContinuousAt,Function.comp_apply,disk_zero h.lift]
  exact hf.continuousAt.tendsto.comp (disk_limit h.lift)

lemma weighted_error {f v : Scalar} (hf : Order (k+1) (f ∘ diskMap Z p))
    (hv : ContDiffAt ℝ ∞ v p) :
    Order (k+1) (fun w => f (diskMap Z p w) * v (diskMap Z p w)) :=
  order_mul_continuous_right hf (h.along_cont hv)

lemma raw_curl :
    Order (k+1) (fun w => curvature g (diskMap Z p w) -
      W g 2 (diskMap Z p w) * weight g (diskMap Z p w)) := by
  have hc := h.smoothα h.base.mem 3
  have hm := h.smoothMixed h.base
  have hq (i : Ix) : ContDiffAt ℝ ∞ (Q g i) p := h.smoothCurl h.base.mem i 3
  have he := h.weighted_error h.norm_high (((hm 2).mul (hq 1)).sub ((hm 1).mul (hq 2)))
  have hx := h.weighted_error h.first_two.2 ((hm 1).mul hc)
  have hy := h.weighted_error h.first_two.1 ((hm 2).mul hc)
  refine (order_mul_continuous_right ((he.add hx).sub hy)
    (h.along_cont (factor_smooth h.toStationary h.base))).congr' ?_ Filter.EventuallyEq.rfl
  exact h.near_reg.mono fun _ hw => (curvature_expansion h.toStationary hw).symm

lemma fixed_curl :
    Order (k+1) (fun w => curvature g (diskMap Z p w) -
      W g 2 (diskMap Z p w) * weight g p) := by
  have hs : DiscSmooth (weight g ∘ diskMap Z p) := by
    filter_upwards [h.near_reg,disk_smooth h.lift] with w hw hd
    exact (weight_smooth h.toStationary hw).comp w hd
  have hi : Order 1 (fun w => weight g (diskMap Z p w) - weight g p) :=
    one_of_zero (hs.mono fun _ hw => hw.sub contDiffAt_const) (by rw [disk_zero h.lift,sub_self])
  have hj : Order k (W g 2 ∘ diskMap Z p) := mapped h.low (imagAt 3)
  refine (h.raw_curl.add (order_mul hj hi)).congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards with w
  simp only [Function.comp_apply]
  ring

lemma disk_curl (hb : Order (k+1) (fun w =>
    frozenComponent g p Z 2 w - b * lin (symb g p) w ^ k)) :
    Order (k+1) (fun w => diskCurl g p (heightAt Z p) w -
      (b * lin (symb g p) w ^ k).im * weight g p) := by
  have hv : Order (k+1) (fun w => W g 2 (diskMap Z p w) -
      (b * lin (symb g p) w ^ k).im) := by
    refine (mapped hb Complex.imCLM).congr' ?_ Filter.EventuallyEq.rfl
    exact Eventually.of_forall fun _ => Complex.sub_im _ _
  have hx := order_mul_continuous_right (mapped h.gap Complex.reCLM)
    (h.along_cont (part_smoothAt (h.smoothA h.base 2) 2))
  have hy := order_mul_continuous_right (mapped h.gap Complex.imCLM)
    (h.along_cont (part_smoothAt (h.smoothA h.base 1) 2))
  refine (((h.fixed_curl.add (order_mul_continuous_right hv
    (continuousAt_const (y := weight g p)))).add hx).add
    (order_mul_continuous_right hy (continuousAt_const (y := -1)))).congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards with w
  change _ + (defectY g p (heightAt Z p) w * _) * (-1) = _
  simp only [diskCurl,diskMap,Function.comp_apply,error,slice,onDisk,complexify,
    Complex.reCLM_apply]
  ring

end Late

end TruthMines.Results.OpenErnstMap
end
