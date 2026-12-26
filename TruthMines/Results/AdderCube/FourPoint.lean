module

public import TruthMines.Results.AdderCube.CurveBound
public import TruthMines.Results.AdderCube.Derivatives

/-!
# The four-point estimate by comparison of second derivatives
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.AdderCube

open Finset Function Real
open scoped Classical

open AdderSquare (sym sq_power)

namespace Index

variable (v : Index)

def weighted (x y : ℝ) :=
  v.outer*sym v.q x (v.extreme*y) + (1-v.outer)*sym v.q x (v.radius*y)

private def gap (x y : ℝ) := (x^2+y^2)^(v.q/2) - v.weighted x y

private def slopeGap (x y : ℝ) := v.q*y*(x^2+y^2)^(v.q/2-1) -
  (v.outer*symGrad v.q x v.extreme y + (1-v.outer)*symGrad v.q x v.radius y)

private theorem diff_gap (hq : 3 ≤ v.q) (x y : ℝ) :
    HasDerivAt (v.gap x) (v.slopeGap x y) y := by
  convert ((((hasDerivAt_id' y).pow 2).const_add (x^2)).rpow_const
    (p := v.q/2) (.inr (by linarith))).sub
    (((diff_sym hq x v.extreme y).const_mul v.outer).add
      ((diff_sym hq x v.radius y).const_mul (1-v.outer))) using 1
  · rfl
  unfold slopeGap
  norm_num only [Nat.cast_ofNat, Nat.reduceSub, Pi.pow_apply, pow_one, mul_one]
  ring

private def curvGap (x y : ℝ) := v.q*(v.q-1)*
  ((x^2+y^2)^((v.q-4)/2)*(v.b*x^2+y^2)-v.curve (v.q-2) x y)

private theorem diff_slope (hq : 3 ≤ v.q) (x y : ℝ) (hy : 0 < y) :
    HasDerivAt (v.slopeGap x) (v.curvGap x y) y := by
  have hp : 0 < x^2+y^2 := by positivity
  convert (((hasDerivAt_id' y).const_mul v.q).mul
    ((((hasDerivAt_id' y).pow 2).const_add (x^2)).rpow_const
      (p := v.q/2-1) (.inl hp.ne'))).sub
    (((diff_symGrad hq x v.extreme y).const_mul v.outer).add
      ((diff_symGrad hq x v.radius y).const_mul (1-v.outer))) using 1
  · rfl
  unfold curvGap curve
  norm_num
  rw [show v.q/2-1-1 = (v.q-4)/2 by ring,
    show v.q/2-1 = (v.q-4)/2+1 by ring, rpow_add_one hp.ne']
  linear_combination v.q*x^2*(x^2+y^2)^((v.q-4)/2)*v.q_sub

theorem abs_y (x y : ℝ) : v.weighted x |y| = v.weighted x y := by
  simp only [weighted, sym]
  rcases le_total 0 y with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h, mul_neg, mul_neg, sub_neg_eq_add, sub_neg_eq_add,
    ← sub_eq_add_neg, ← sub_eq_add_neg]
  ring

theorem middle (hq : 3 ≤ v.q) (hu : v.q ≤ 8) (x y : ℝ) :
    v.weighted x y ≤ (x^2+y^2)^(v.q/2) := by
  have hc : ConvexOn ℝ (Set.Ici (0:ℝ)) (v.gap x) := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici _)
      (f' := v.slopeGap x) (f'' := v.curvGap x)
      (fun z _ ↦ (v.diff_gap hq x z).continuousAt.continuousWithinAt)
      (fun z _ ↦ (v.diff_gap hq x z).hasDerivWithinAt)
    · intro z hz
      rw [interior_Ici] at hz
      exact (v.diff_slope hq x z hz).hasDerivWithinAt
    intro z hz
    rw [interior_Ici, Set.mem_Ioi] at hz
    have := v.q_pos
    exact mul_nonneg (mul_nonneg v.q_pos.le (by linarith))
      (sub_nonneg.mpr (v.curve_bound hq hu (by positivity)))
  have he : v.slopeGap x 0 = 0 := by simp [slopeGap, symGrad_zero]
  have h0 : v.gap x 0 = 0 := by
    simp [gap, weighted, sym, sq_power]
    ring
  rw [← abs_y, ← sq_abs y, ← sub_nonneg]
  change 0 ≤ v.gap x |y|
  rcases (abs_nonneg y).eq_or_lt with hh|hy
  · rw [← hh, h0]
  have h := hc.le_slope_of_hasDerivAt (Set.mem_Ici.mpr le_rfl) hy.le hy (v.diff_gap hq x 0)
  rw [slope_def_field, he, h0, le_div_iff₀ (sub_pos.mpr hy)] at h
  linarith

end Index

end TruthMines.Results.AdderCube
