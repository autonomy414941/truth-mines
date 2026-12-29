module

public import TruthMines.Results.AdderCube.Center

/-!
# Matching the quadratic majorant to the fair binomial law
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.AdderCube

open Finset Function Real
open scoped Classical

open AdderSquare (avg grad sym)
namespace Index

variable (v : Index)

def bend := avg v.q (v.delta/2)/(1+v.delta/4)^(v.q/2)

def quad (x y z : ℝ) := x^2+(y^2+z^2)/(2*v.delta)

theorem quad_nonneg (x y z : ℝ) : 0 ≤ v.quad x y z := by
  have := v.delta_pos
  unfold quad
  positivity

theorem quad_pos (y z : ℝ) : 0 < v.quad 1 y z := by
  have := v.delta_pos
  unfold quad
  positivity

private theorem contact :
    grad v.q (v.delta/2) * (1+v.delta/4) = v.q/2 * avg v.q (v.delta/2) := by
  have hp := v.delta_pos
  have hm : 0 < 1-v.delta/2 := by linarith [v.delta_le]
  have he : (1+v.delta/2)^(v.q-1) = 3*(1-v.delta/2)^(v.q-1) := by
    rw [v.ratio, mul_rpow v.tau_pos.le hm.le, v.tau_prev]
  have h (u : ℝ) (hu : 0 < u) : u^v.q = u^(v.q-1)*u := by
    rw [← rpow_add_one hu.ne', sub_add_cancel]
  rw [avg, grad, h _ (by positivity : 0 < 1+v.delta/2), h _ hm, he]
  ring

theorem center_bound (hq : v.q ≤ 3) {y z : ℝ}
    (hy : 0 ≤ y) (hu : y ≤ 1) (hz : 0 ≤ z) (hw : z ≤ 1) :
    (sym v.q 1 y + sym v.q 1 z)/2 ≤ v.bend*(v.quad 1 y z)^(v.q/2) := by
  let a := 1+v.delta/4
  let A := avg v.q (v.delta/2)
  have ht := half_pos v.delta_pos
  have hl : v.delta/2 < 1 := by linarith [v.delta_le]
  have hp := v.delta_pos
  have ha : 0 < a := by unfold a; positivity
  have hA : 0 < A := AdderSquare.avg_pos _ ht.le hl
  have hb : 0 < v.bend := div_pos hA (rpow_pos_of_pos ha _)
  have h1 := center_tangent v.q_ge hq ht hl hy hu
  have h2 := center_tangent v.q_ge hq ht hl hz hw
  have h3 := mul_le_mul_of_nonneg_left (AdderSquare.Param.tangent_power ha
    (v.quad_nonneg 1 y z) (show 1 ≤ v.q/2 by linarith [v.q_ge])) hb.le
  have he : grad v.q (v.delta/2) = (v.q/2*A)/a := (eq_div_iff ha.ne').mpr v.contact
  have e : v.bend*(a^(v.q/2)+v.q/2*a^(v.q/2-1)*(v.quad 1 y z-a)) =
      A + grad v.q (v.delta/2)/(2*(v.delta/2))*((y^2+z^2)/2-(v.delta/2)^2) := by
    rw [he, rpow_sub_one ha.ne']
    change A/a^(v.q/2) * _ = _
    have hd := rpow_pos_of_pos ha (v.q/2)
    rw [show v.quad 1 y z - a = (y^2+z^2)/(2*v.delta)-v.delta/4 by unfold quad a; ring]
    field_simp
    ring
  rw [e] at h3
  unfold A at h3
  linarith only [h1,h2,h3]

theorem bend_ge (hq : v.q ≤ 3) : 1 ≤ v.bend := by
  have h := v.center_bound hq le_rfl zero_le_one le_rfl zero_le_one
  norm_num [sym, quad] at h
  exact h

theorem bend_factor : 4*v.bend*v.alpha^(v.q/2) = v.m^v.q*v.Z := by
  have hd := v.delta_pos
  have hn : 0 < 1-v.delta/2 := by linarith [v.delta_le]
  have ht := v.alpha_pos
  have he : 4*avg v.q (v.delta/2) = (1-v.delta/2)^v.q*v.Z := by
    rw [avg, v.ratio, mul_rpow v.tau_pos.le hn.le, v.tau_power, Z]
    ring
  have hr : (1+v.delta/4)^(v.q/2) * v.alpha^(v.q/2) = 1 := by
    rw [← mul_rpow (by positivity) ht.le, mul_comm, v.center, one_rpow]
  have hm := v.left
  rw [bend, ← mul_div_assoc, he, ← hm, mul_rpow ht.le hn.le,
    show v.alpha^v.q = v.alpha^(v.q/2)*v.alpha^(v.q/2) by
      rw [← rpow_add ht, add_halves]]
  rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]
  linear_combination -(1-v.delta/2)^v.q*v.Z*v.alpha^(v.q/2)*hr

end Index

end TruthMines.Results.AdderCube
