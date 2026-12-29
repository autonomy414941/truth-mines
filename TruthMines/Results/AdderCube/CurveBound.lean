module

public import TruthMines.Results.AdderCube.Curvature
public import TruthMines.Results.AdderCube.Coefficients

/-!
# Comparison of second derivatives on the unit circle
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.AdderCube

open Finset Function Real
open scoped Classical

namespace Index

variable (v : Index) {x y : ℝ}

private theorem first_range (hq : 3 ≤ v.q) (hu : v.q ≤ 4) (hxy : x^2+y^2 = 1) :
    v.curve (v.q-2) x y ≤ v.b*x^2+y^2 := by
  let s := (v.q-2)/2
  have hs : 0 ≤ s := by unfold s; linarith
  have ht : s ≤ 1 := by unfold s; linarith
  have hh := v.interpolate (p := 0) le_rfl hs ht x y
  rw [zero_add, zero_add, show 2*s = v.q-2 by unfold s; ring, curve_zero, curve_two] at hh
  have a : v.moment 1 ≤ v.b*x^2+y^2 := by
    linarith only [v.second hq, congrArg (fun z ↦ v.b*z) hxy,
      mul_le_mul_of_nonneg_right v.le (sq_nonneg y)]
  have b : v.moment 1*x^2+v.moment 2*y^2 ≤ v.b*x^2+y^2 := by
    linarith only [mul_le_mul_of_nonneg_right (v.second hq) (sq_nonneg x),
      mul_le_mul_of_nonneg_right (v.fourth hq) (sq_nonneg y)]
  linarith only [hh, mul_le_mul_of_nonneg_left a (sub_nonneg.mpr ht),
    mul_le_mul_of_nonneg_left b hs]

private theorem second_range (hq : 4 ≤ v.q) (hu : v.q ≤ 6) (hxy : x^2+y^2 = 1) :
    v.curve (v.q-2) x y ≤ v.b*x^2+y^2 := by
  let s := (v.q-4)/2
  have hs : 0 ≤ s := by unfold s; linarith
  have ht : s ≤ 1 := by unfold s; linarith
  have he : 2*s = v.q-4 := by unfold s; ring
  have hh := v.interpolate (p := 2) (by norm_num) hs ht x y
  rw [show 2+2*s = v.q-2 by linarith, show (2:ℝ)+2 = 4 by norm_num,
    curve_two, curve_four] at hh
  obtain ⟨ha,hb⟩ := v.quartic hq hs ht he
  refine hh.trans ?_
  have hor := congrArg (fun z ↦ (1-s)*(v.moment 1*x^2+v.moment 2*y^2)*z) hxy
  have hr := congrArg (fun z ↦ (v.b*x^2+y^2)*z) hxy
  linarith only [hor, hr, mul_le_mul_of_nonneg_right (v.second (by linarith))
    (by positivity : 0 ≤ x^4), mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ x^2*y^2),
    mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ y^4)]

private theorem third_range (hq : 6 ≤ v.q) (hu : v.q ≤ 8) (hxy : x^2+y^2 = 1) :
    v.curve (v.q-2) x y ≤ v.b*x^2+y^2 := by
  let s := (v.q-6)/2
  have hs : 0 ≤ s := by unfold s; linarith
  have ht : s ≤ 1 := by unfold s; linarith
  have he : 2*s = v.q-6 := by unfold s; ring
  have hh := v.interpolate (p := 4) (by norm_num) hs ht x y
  rw [show 4+2*s = v.q-2 by linarith, show (4:ℝ)+2 = 6 by norm_num,
    curve_four, curve_six] at hh
  obtain ⟨ha,hb,hc⟩ := v.sextic hq hs ht he
  refine hh.trans ?_
  have hor := congrArg (fun z ↦
    (1-s)*(v.moment 1*x^4+6*v.moment 2*x^2*y^2+v.moment 3*y^4)*z) hxy
  have hr := congrArg (fun z ↦ (v.b*x^2+y^2)*z^2) hxy
  linarith only [hor, hr, mul_le_mul_of_nonneg_right (v.second (by linarith))
    (by positivity : 0 ≤ x^6), mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ x^4*y^2),
    mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ x^2*y^4),
    mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ y^6)]

private theorem on_circle (hq : 3 ≤ v.q) (hu : v.q ≤ 8) (hxy : x^2+y^2 = 1) :
    v.curve (v.q-2) x y ≤ v.b*x^2+y^2 := by
  rcases le_total v.q 4 with h|h
  · exact v.first_range hq h hxy
  rcases le_total v.q 6 with h'|h'
  · exact v.second_range h h' hxy
  exact v.third_range h' hu hxy

theorem curve_bound (hq : 3 ≤ v.q) (hu : v.q ≤ 8) (hxy : 0 < x^2+y^2) :
    v.curve (v.q-2) x y ≤ (x^2+y^2)^((v.q-4)/2) * (v.b*x^2+y^2) := by
  let c := √(x^2+y^2)
  have hc : 0 < c := sqrt_pos.mpr hxy
  have he : c^2 = x^2+y^2 := sq_sqrt hxy.le
  have hh : (x/c)^2 + (y/c)^2 = 1 := by
    rw [div_pow, div_pow, ← add_div, he, div_self hxy.ne']
  have hb := mul_le_mul_of_nonneg_left (v.on_circle hq hu hh) (rpow_nonneg hc.le (v.q-2))
  rw [← curve_mul v hc.le, mul_div_cancel₀ _ hc.ne', mul_div_cancel₀ _ hc.ne'] at hb
  refine hb.trans_eq ?_
  rw [show v.q-2 = (v.q-4)+2 by ring, rpow_add hc, rpow_two, ← he, ← rpow_two c,
    ← rpow_mul hc.le, show 2*((v.q-4)/2) = v.q-4 by ring, rpow_two]
  field_simp

end Index

end TruthMines.Results.AdderCube
