module

public import TruthMines.Results.AdderRate.Cosh

/-!
# A finite polynomial minorant of the binary entropy deficit
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.AdderRate

open Finset Function Real
open scoped Classical

def angle (y : ℝ) := y+y^3/3+y^5/5+y^7/7+y^9/9+y^11/11
private def speed (y : ℝ) := 1+y^2+y^4+y^6+y^8+y^10
private def series (z : ℝ) := z+z^2/6+z^3/15+z^4/28+z^5/45+z^6/66

private theorem diff_angle (y : ℝ) : HasDerivAt angle (speed y) y := by
  have d := hasDerivAt_id' y
  convert ((((d.add ((d.pow 3).div_const 3)).add ((d.pow 5).div_const 5)).add
    ((d.pow 7).div_const 7)).add ((d.pow 9).div_const 9)).add
      ((d.pow 11).div_const 11) using 1
  · rfl
  unfold speed
  norm_num

private theorem diff_series (y : ℝ) :
    HasDerivAt (fun x ↦ series (x^2)) (2*angle y) y := by
  have d := (hasDerivAt_id' y).pow 2
  convert ((((d.add ((d.pow 2).div_const 6)).add ((d.pow 3).div_const 15)).add
    ((d.pow 4).div_const 28)).add ((d.pow 5).div_const 45)).add
      ((d.pow 6).div_const 66) using 1
  · rfl
  unfold angle
  norm_num only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub]
  ring

private def ratio (y : ℝ) := (1-y)*exp (2*angle y)/(1+y)

private theorem diff_ratio (y : ℝ) (hy : 0 ≤ y) :
    HasDerivAt ratio (-2*y^12*exp (2*angle y)/(1+y)^2) y := by
  have d := hasDerivAt_id' y
  convert (((d.const_sub 1).mul ((diff_angle y).const_mul 2).exp).div (d.const_add 1)
    (show 1+y ≠ 0 by positivity)) using 1
  · rfl
  unfold speed
  simp only [Pi.mul_apply]
  ring

private theorem sinh_le {y : ℝ} (hy : 0 ≤ y) :
    sinh (angle y) ≤ y*cosh (angle y) := by
  have ha : AntitoneOn ratio (Set.Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
      (fun z hz ↦ (diff_ratio z hz).continuousAt.continuousWithinAt)
      (fun z hz ↦ (diff_ratio z (interior_subset hz)).hasDerivWithinAt) ?_
    intro z _
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)) (by positivity))
      (sq_nonneg _)
  have he := ha (Set.mem_Ici.mpr le_rfl) hy hy
  rw [show ratio 0 = 1 by norm_num [ratio, angle], ratio, div_le_iff₀ (by positivity),
    two_mul, exp_add] at he
  rw [sinh_eq, cosh_eq, exp_neg]
  field_simp
  linarith

private def gap (y : ℝ) := 2*angle y*y - 2*log (cosh (angle y)) - series (y^2)

private theorem diff_gap (y : ℝ) :
    HasDerivAt gap (2*speed y*(y-sinh (angle y)/cosh (angle y))) y := by
  have h := diff_angle y
  convert ((((h.const_mul 2).mul (hasDerivAt_id' y)).sub
    ((h.cosh.log (cosh_pos _).ne').const_mul 2))).sub (diff_series y) using 1
  · rfl
  ring

private theorem series_le (y : ℝ) : series (y^2) ≤ 2*angle y*y-2*log (cosh (angle y)) := by
  have h : MonotoneOn gap (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun z _ ↦ (diff_gap z).continuousAt.continuousWithinAt)
      (fun z _ ↦ (diff_gap z).hasDerivWithinAt) ?_
    intro z hz
    exact mul_nonneg (by unfold speed; positivity)
      (sub_nonneg.mpr ((div_le_iff₀ (cosh_pos _)).mpr (sinh_le (interior_subset hz))))
  have he := h (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (abs_nonneg y)) (abs_nonneg y)
  rw [show gap 0 = 0 by norm_num [gap, angle, series]] at he
  rw [← sub_nonneg]
  change 0 ≤ gap y
  rcases le_total 0 y with h'|h'
  · rwa [abs_of_nonneg h'] at he
  have hs : angle (-y) = -angle y := by unfold angle; ring
  simpa only [abs_of_nonpos h', gap, hs, cosh_neg, mul_neg, neg_mul, neg_neg, neg_sq] using he

def tangent (r : ℝ) := 1+r/3+r^2/5+r^3/7+r^4/9+r^5/11
def intercept (r : ℝ) := r^2/6+2*r^3/15+3*r^4/28+4*r^5/45+5*r^6/66

theorem tangent_bound (r : ℝ) (hr : 0 ≤ r) (y : ℝ) :
    tangent r*y^2-intercept r ≤ 2*angle y*y-2*log (cosh (angle y)) := by
  refine le_trans ?_ (series_le y)
  let z := y^2
  have hz : 0 ≤ z := sq_nonneg _
  have he : series z - (tangent r*z-intercept r) =
      (z-r)^2*(1/6+(z+2*r)/15+(z^2+2*z*r+3*r^2)/28+
        (z^3+2*z^2*r+3*z*r^2+4*r^3)/45+
        (z^4+2*z^3*r+3*z^2*r^2+4*z*r^3+5*r^4)/66) := by
    unfold series tangent intercept
    ring
  exact sub_nonneg.mp (he.symm ▸ (by positivity))

end TruthMines.Results.AdderRate
