module

public import TruthMines.Results.AdderCube.FourPoint

/-!
# Comparison with three independent fair signs at large conjugate exponent
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.AdderCube

open Finset Function Real
open scoped Classical

open AdderSquare (sym sym_nonneg bonami two_signs shift_mean sq_power)

private theorem sym_mono {q r s : ℝ} (hq : 3 ≤ q) (x : ℝ) (hr : 0 ≤ r) (hs : r ≤ s) :
    sym q x r ≤ sym q x s := by
  have h : MonotoneOn (symGrad q x 1) (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun z _ ↦ (diff_symGrad hq x 1 z).continuousAt.continuousWithinAt)
      (fun z _ ↦ (diff_symGrad hq x 1 z).hasDerivWithinAt) ?_
    intro z _
    exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _))
      (sym_nonneg ..)
  have hh : MonotoneOn (fun z ↦ sym q x (1*z)) (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun z _ ↦ (diff_sym hq x 1 z).continuousAt.continuousWithinAt)
      (fun z _ ↦ (diff_sym hq x 1 z).hasDerivWithinAt) ?_
    intro z hz
    rw [← symGrad_zero q x 1]
    exact h (Set.mem_Ici.mpr le_rfl) (interior_subset hz) (interior_subset hz)
  simpa only [one_mul] using hh hr (hr.trans hs) hs

private theorem three_signs {q : ℝ} (hq : 2 ≤ q) (x y : ℝ) :
    (sym q x (3*y) + 3*sym q x y)/4 ≤ (x^2 + 3*(q-1)*y^2)^(q/2) := by
  let d := 2*(q-1)*y^2
  have hp : 0 < q := by linarith
  have hn : 0 ≤ q-1 := by linarith
  have hd : 0 ≤ d := by unfold d; positivity
  have h := shift_mean (show 1 ≤ q/2 by linarith) (sq_nonneg (x+y)) (sq_nonneg (x-y)) hd
  rw [sq_power q (x+y), sq_power q (x-y), inv_div] at h
  have hh : (sym q x (3*y) + 3*sym q x y)/4 ≤
      (((x+y)^2+d)^(q/2) + ((x-y)^2+d)^(q/2))/2 := by
    have ha := two_signs hq (x+y) y
    have hb := two_signs hq (x-y) y
    simp only [sym, show x+y+2*y = x+3*y by ring, show x+y-2*y = x-y by ring,
      show x-y+2*y = x+y by ring, show x-y-2*y = x-3*y by ring] at ha hb
    unfold sym d
    linarith only [ha,hb]
  refine hh.trans ?_
  rw [← rpow_inv_le_iff_of_pos (by positivity) (by positivity) (by positivity), inv_div]
  refine h.trans ((add_le_add_left (bonami hq x y) d).trans_eq ?_)
  unfold d
  ring

namespace Index

variable (v : Index)

theorem large (hq : 8 ≤ v.q) (x y : ℝ) :
    v.weighted x y ≤ (x^2+y^2)^(v.q/2) := by
  let c := √(v.b/3)
  have hp := v.pos
  have hc : 0 ≤ c := sqrt_nonneg _
  have he : c^2 = v.b/3 := sq_sqrt (by positivity)
  have ha : v.extreme ≤ 3*c := by nlinarith [(v.sign_bounds hq).1]
  have hb : v.radius ≤ c := by nlinarith [(v.sign_bounds hq).2]
  have he' := v.radius_pos.trans_le v.radius_le
  have h3 : 3 ≤ v.q := by linarith
  rw [← abs_y]
  have ht := three_signs v.q_ge x (c*|y|)
  rw [mul_pow, he, sq_abs, show 3*(v.q-1)*(v.b/3*y^2) = y^2 by
    linear_combination y^2*v.q_sub, ← mul_assoc] at ht
  have h1 := sym_mono h3 x (show 0 ≤ v.extreme*|y| by positivity)
    (mul_le_mul_of_nonneg_right ha (abs_nonneg y))
  have h2 := sym_mono h3 x (mul_nonneg v.radius_pos.le (abs_nonneg y))
    (mul_le_mul_of_nonneg_right hb (abs_nonneg y))
  have h4 := sym_mono h3 x (show 0 ≤ c*|y| by positivity)
    (mul_le_mul_of_nonneg_right (by linarith : c ≤ 3*c) (abs_nonneg y))
  unfold weighted
  linarith only [ht, mul_le_mul_of_nonneg_left h1 v.outer_pos.le,
    mul_le_mul_of_nonneg_left h2 (by linarith [v.outer_le] : 0 ≤ 1-v.outer),
    mul_le_mul_of_nonneg_left h4 (sub_nonneg.mpr v.outer_le)]

theorem four_point (hq : 3 ≤ v.q) (x y : ℝ) :
    v.weighted x y ≤ (x^2+y^2)^(v.q/2) := by
  rcases le_total v.q 8 with h|h
  · exact v.middle hq h x y
  exact v.large h x y

end Index

end TruthMines.Results.AdderCube
