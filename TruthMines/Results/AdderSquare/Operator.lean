module

public import TruthMines.Results.AdderSquare.ThreePoint
public import TruthMines.Core.Analysis.ReverseMinkowski

/-!
# Passing from the three-point inequality to a real operator bound
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.AdderSquare

open Finset Function Real
open scoped Classical

open TruthMines.Core.Analysis.ReverseMinkowski

namespace Param

variable (v : Param)

def C := (1+v.c)^v.q⁻¹
def d := (1+v.c)/2

theorem C_pos : 0 < v.C := rpow_pos_of_pos (add_pos zero_lt_one v.c_pos) _
theorem d_pos : 0 < v.d := half_pos (add_pos zero_lt_one v.c_pos)

def realPart (f : Fin 3 → ℝ) := v.c * f 0 + f 1 + v.c * f 2
def imagPart (f : Fin 3 → ℝ) := v.s * f 0 - v.s * f 2

private theorem dual_norm (x y : ℝ) :
    (|v.c*x+v.s*y|^v.q + |x|^v.q + |v.c*x-v.s*y|^v.q)^v.q⁻¹ ≤
      v.C * √(x^2+y^2) := by
  have hc := v.c_pos
  have hq := v.q_pos
  have h := rpow_le_rpow (by positivity) (v.dual x y) (inv_nonneg.mpr hq.le)
  rw [mul_rpow (by positivity) (by positivity), ← rpow_mul (by positivity),
    show v.q/2 * v.q⁻¹ = 1/2 by field_simp, ← sqrt_eq_rpow] at h
  exact h

theorem operator (f : Fin 3 → ℝ) :
    v.realPart f ^ 2 + v.imagPart f ^ 2 ≤
      v.C^2 * lp v.a (fun i ↦ |f i|)^2 := by
  let x := v.realPart f
  let y := v.imagPart f
  let g : Fin 3 → ℝ := ![v.c*x+v.s*y, x, v.c*x-v.s*y]
  have hid : x^2+y^2 = ∑ i, f i * g i := by
    norm_num [Fin.sum_univ_succ, g, x, y, realPart, imagPart]
    ring
  have hg : (∑ i, |g i| ^ v.q) ^ (1 / v.q) ≤ v.C * √(x^2+y^2) := by
    norm_num [Fin.sum_univ_succ, g, one_div, ← add_assoc]
    exact v.dual_norm x y
  let L := lp v.a (fun i ↦ |f i|)
  have hp : 0 ≤ L := lp_nonneg _ (fun _ ↦ abs_nonneg _)
  have he : x^2+y^2 ≤ L * (v.C * √(x^2+y^2)) := by
    refine hid.trans_le ((Real.inner_le_Lp_mul_Lq univ f g v.holder).trans ?_)
    rw [one_div v.a]
    exact mul_le_mul_of_nonneg_left hg hp
  change x^2+y^2 ≤ v.C^2 * L^2
  rcases (show 0 ≤ x^2+y^2 by positivity).eq_or_lt with hz|hz
  · rw [← hz]; positivity
  have hh : √(x^2+y^2) ≤ v.C * L := by
    apply le_of_mul_le_mul_right _ (sqrt_pos.mpr hz)
    rw [← sq, sq_sqrt hz.le]
    exact he.trans_eq (by ring)
  simpa only [sq_sqrt hz.le, mul_pow] using pow_le_pow_left₀ (sqrt_nonneg _) hh 2

end Param

end TruthMines.Results.AdderSquare
