/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
## Smoothing the equator and capping the poles

Use y = 1 + √(x²+ε²). The speed v = dy/dx · B is interpolated from
dy/dx to the speed giving unit radial slope at the poles. Monotonicity
of v, rather than a bound on the second derivatives of a cutoff, is
what preserves the stability inequality.
-/
open Filter Topology Set
open scoped ContDiff

@[expose] public section
noncomputable section
namespace TruthMines.Results.SharpHorizonFlattening

structure Parameters where
  e : ℝ
  A : ℝ
  he : 0 < e
  hA : 0 < A
  small : 3 * (1 + e) ^ 4 < A * (4 + 2 * (1 + e) ^ 3)

namespace Parameters
variable (p : Parameters)

def y (x : ℝ) := 1 + Real.sqrt (x ^ 2 + p.e ^ 2)
def d (x : ℝ) := x / Real.sqrt (x ^ 2 + p.e ^ 2)
def target (x : ℝ) := 3 * p.y x ^ 4 / (p.A * (4 + 2 * p.y x ^ 3))
def cut (x : ℝ) := Real.smoothTransition ((p.target x - 1) / p.e)
def B (x : ℝ) := 1 + p.cut x * (p.target x / |p.d x| - 1)
def v (x : ℝ) := p.d x * p.B x

theorem rad (x : ℝ) : 0 < x ^ 2 + p.e ^ 2 := by
  have := p.he
  positivity

theorem y_gt (x : ℝ) : 1 < p.y x := by
  exact lt_add_of_pos_right _ (Real.sqrt_pos.2 (p.rad x))

theorem y_pos (x : ℝ) : 0 < p.y x := lt_trans zero_lt_one (p.y_gt x)

theorem y_zero : p.y 0 = 1 + p.e := by simp [y, Real.sqrt_sq p.he.le]

theorem sy : ContDiff ℝ ∞ p.y :=
  contDiff_const.add (((contDiff_id.pow 2).add contDiff_const).sqrt fun x => (p.rad x).ne')

theorem sd : ContDiff ℝ ∞ p.d :=
  contDiff_id.div (((contDiff_id.pow 2).add contDiff_const).sqrt fun x => (p.rad x).ne')
    (fun x => (Real.sqrt_pos.2 (p.rad x)).ne')

theorem dy (x : ℝ) : HasDerivAt p.y (p.d x) x := by
  have h := (((hasDerivAt_id' x).pow 2).add_const (p.e ^ 2)).sqrt (p.rad x).ne'
  convert h.const_add 1 using 1
  · rfl
  norm_num [d]
  ring

theorem st : ContDiff ℝ ∞ p.target := by
  apply (contDiff_const.mul (p.sy.pow 4)).div
    (contDiff_const.mul (contDiff_const.add (contDiff_const.mul (p.sy.pow 3))))
  intro x
  have := p.hA
  have := p.y_pos x
  positivity

theorem sc : ContDiff ℝ ∞ p.cut :=
  Real.smoothTransition.contDiff.comp ((p.st.sub contDiff_const).div_const p.e)

theorem target_zero : p.target 0 < 1 := by
  unfold target
  rw [p.y_zero, div_lt_one (by have := p.hA; have := p.he; positivity)]
  exact p.small

theorem cut_off {x : ℝ} (hx : p.target x ≤ 1) : p.cut x = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) p.he.le)

theorem cut_on {x : ℝ} (hx : 1 + p.e ≤ p.target x) : p.cut x = 1 :=
  Real.smoothTransition.one_of_one_le ((le_div_iff₀ p.he).mpr (by linarith))

theorem d_ne {x : ℝ} (hx : x ≠ 0) : p.d x ≠ 0 :=
  div_ne_zero hx (Real.sqrt_pos.2 (p.rad x)).ne'

theorem sB : ContDiff ℝ ∞ p.B := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    apply (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
    filter_upwards [p.st.continuous.continuousAt.eventually
      (gt_mem_nhds p.target_zero)] with x h
    simp [B, p.cut_off (le_of_lt h)]
  exact contDiffAt_const.add (p.sc.contDiffAt.mul
    ((p.st.contDiffAt.div (p.sd.contDiffAt.abs (p.d_ne hx))
      (abs_ne_zero.mpr (p.d_ne hx))).sub contDiffAt_const))

theorem d_lt (x : ℝ) : |p.d x| < 1 := by
  have h := Real.sqrt_pos.2 (p.rad x)
  rw [d, abs_div, abs_of_pos h, div_lt_one h]
  nlinarith [Real.sq_sqrt (p.rad x).le, sq_abs x, abs_nonneg x, sq_pos_of_pos p.he]

theorem B_ge (x : ℝ) : 1 ≤ p.B x := by
  by_cases ht : p.target x ≤ 1
  · simp [B, p.cut_off ht]
  have hx : x ≠ 0 := by rintro rfl; exact ht p.target_zero.le
  have hratio : 1 ≤ p.target x / |p.d x| :=
    (one_le_div (abs_pos.mpr (p.d_ne hx))).mpr ((p.d_lt x).le.trans (le_of_not_ge ht))
  exact le_add_of_nonneg_right (mul_nonneg (Real.smoothTransition.nonneg _)
    (sub_nonneg.mpr hratio))

theorem B_pos (x : ℝ) : 0 < p.B x := lt_of_lt_of_le zero_lt_one (p.B_ge x)

theorem sv : ContDiff ℝ ∞ p.v := p.sd.mul p.sB

theorem v_neg (x : ℝ) : p.v (-x) = -p.v x := by
  simp [v, B, cut, target, d, y, neg_div]

theorem d_mono {x z : ℝ} (hx : 0 ≤ x) (hxz : x ≤ z) : p.d x ≤ p.d z := by
  have hz := hx.trans hxz
  have h1 := Real.sqrt_pos.2 (p.rad x)
  have h2 := Real.sqrt_pos.2 (p.rad z)
  rw [d, d, div_le_div_iff₀ h1 h2]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt (p.rad z).le, Real.sq_sqrt (p.rad x).le]
  nlinarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hxz 2) (sq_nonneg p.e)]

theorem target_mono {x z : ℝ} (hx : 0 ≤ x) (hxz : x ≤ z) :
    p.target x ≤ p.target z := by
  have h : p.y x ≤ p.y z :=
    add_le_add_right (Real.sqrt_le_sqrt (add_le_add_left (pow_le_pow_left₀ hx hxz 2) _)) _
  have a := p.y_pos x
  have b := p.y_pos z
  have A := p.hA
  rw [target, target, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a.le h 4) A.le
  have h2 := mul_le_mul_of_nonneg_left h
    (by positivity : 0 ≤ p.A * p.y x ^ 3 * p.y z ^ 3)
  linarith only [h1, h2]

theorem mix {x : ℝ} (hx : 0 ≤ x) :
    p.v x = p.d x + p.cut x * (p.target x - p.d x) := by
  by_cases h : x = 0
  · subst x
    simp [v, B, p.cut_off p.target_zero.le]
  have hp : 0 < p.d x := div_pos (lt_of_le_of_ne hx (Ne.symm h)) (Real.sqrt_pos.2 (p.rad x))
  rw [v, B, abs_of_pos hp]
  field_simp

theorem mono_right {x z : ℝ} (hx : 0 ≤ x) (hxz : x ≤ z) : p.v x ≤ p.v z := by
  have hz := hx.trans hxz
  have hd := p.d_mono hx hxz
  by_cases ht : p.target z ≤ 1
  · simp [v, B, p.cut_off ht, p.cut_off ((p.target_mono hx hxz).trans ht), hd]
  have dt := (p.d_lt z).trans (lt_of_not_ge ht)
  have dz : p.d z ≤ p.target z := (le_abs_self _).trans dt.le
  have hc : p.cut x ≤ p.cut z := Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub_right (p.target_mono hx hxz) _) p.he.le)
  rw [p.mix hx, p.mix hz]
  have c0 : 0 ≤ p.cut x := Real.smoothTransition.nonneg _
  have c1 : p.cut x ≤ 1 := Real.smoothTransition.le_one _
  linarith only [mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr c1),
    mul_le_mul_of_nonneg_left (p.target_mono hx hxz) c0,
    mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr dz)]

theorem mono : Monotone p.v := by
  intro x z hxz
  rcases le_total 0 x with hx | hx
  · exact p.mono_right hx hxz
  rcases le_total z 0 with hz | hz
  · have h := p.mono_right (neg_nonneg.mpr hz) (neg_le_neg hxz)
    simpa only [p.v_neg, neg_le_neg_iff] using h
  have h1 := p.mono_right le_rfl (neg_nonneg.mpr hx)
  have h2 := p.mono_right le_rfl hz
  rw [p.v_neg] at h1
  have h0 : p.v 0 = 0 := by simp [v,d]
  linarith

end Parameters
end TruthMines.Results.SharpHorizonFlattening
end
