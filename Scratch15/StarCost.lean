module

public import Scratch15.PrefixChoice

public section
noncomputable section
set_option autoImplicit false

/-!
The joint correction from two independent slope laws. This file checks
the pointwise overlap estimate and the discrete mixed step. X, Y and W
denote two single-edge volumes and the independent two-arm volume.
-/

namespace Projection.StarCost

def overlap (u v y : ℝ) := min u y + min v y - min (u+v) y

theorem overlap_payoff {u v y : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hy : 0 < y) :
    0 ≤ overlap u v y ∧
    y * overlap u v y ≤
      4 * (min u y - min u (y/4)) * min v y +
      4 * (min v y - min v (y/4)) * min u y := by
  have hm : min u y ≤ min (u+v) y := min_le_min_right _ (le_add_of_nonneg_right hv)
  have hn : min v y ≤ min (u+v) y := min_le_min_right _ (le_add_of_nonneg_left hu)
  have du : 0 ≤ min u y - min u (y/4) := sub_nonneg.mpr (min_le_min_left _ (by linarith))
  have dv : 0 ≤ min v y - min v (y/4) := sub_nonneg.mpr (min_le_min_left _ (by linarith))
  have mu := le_min hu hy.le
  have mv := le_min hv hy.le
  constructor
  · unfold overlap
    rcases le_total y u with h|h
    · rw [min_eq_right h]
      linarith [min_le_right (u+v) y]
    rw [min_eq_left h]
    rcases le_total y v with h'|h'
    · rw [min_eq_right h']
      linarith [min_le_right (u+v) y]
    rw [min_eq_left h']
    linarith [min_le_left (u+v) y]
  have wu := mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 4 by norm_num) du) mv
  have wv := mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 4 by norm_num) dv) mu
  by_cases hu' : y/2 ≤ u
  · have hdu : y ≤ 4 * (min u y - min u (y/4)) := by
      linarith [le_min hu' (show y/2 ≤ y by linarith), min_le_right u (y/4)]
    exact le_trans (mul_le_mul_of_nonneg_left (show overlap u v y ≤ min v y by
      unfold overlap; linarith only [hm]) hy.le)
        ((mul_le_mul_of_nonneg_right hdu mv).trans (le_add_of_nonneg_right wv))
  by_cases hv' : y/2 ≤ v
  · have hdv : y ≤ 4 * (min v y - min v (y/4)) := by
      linarith [le_min hv' (show y/2 ≤ y by linarith), min_le_right v (y/4)]
    exact le_trans (mul_le_mul_of_nonneg_left (show overlap u v y ≤ min u y by
      unfold overlap; linarith only [hn]) hy.le)
        ((mul_le_mul_of_nonneg_right hdv mu).trans (le_add_of_nonneg_left wu))
  have hzero : overlap u v y = 0 := by
    unfold overlap
    rw [min_eq_left (show u ≤ y by linarith), min_eq_left (show v ≤ y by linarith),
      min_eq_left (show u+v ≤ y by linarith)]
    ring
  rw [hzero, mul_zero]
  exact add_nonneg wu wv

theorem star_atom {u v y : ℝ} :
    max (y-u-v) 0 = y - min u y - min v y + overlap u v y := by
  unfold overlap
  rw [show y-u-v = y-(u+v) by ring]
  rcases le_total (u+v) y with h|h
  · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h)]
    ring
  · rw [min_eq_right h, max_eq_right (sub_nonpos.mpr h)]
    ring

/-- The corrected derivative in (1). D takes the full, untruncated
change in the loss on the variable arm. R is the marginal difference
on changing the width at the common vertex. -/
theorem step {r t y f A B W R D e dV dU s : ℝ}
    (hr : 0 < r) (hW : W = r*t*y - t*A - r*B + e)
    (hd : s = t*dV - dU)
    (h : dU ≤ t*(dV+f-D) - (t*(r*(y+f)-A-R)-W)/r) :
    t*D+B-(t*R+e)/r ≤ s := by
  rw [hd]
  have hid : t*dV - (t*(dV+f-D) - (t*(r*(y+f)-A-R)-W)/r)
      = t*D+B-(t*R+e)/r := by
    rw [hW]
    field_simp
    ring
  rw [← hid]
  exact sub_le_sub_left h _

end Projection.StarCost
