module

public import TruthMines.Results.AdderCube.Contact
public import TruthMines.Results.AdderCube.Derivatives
public import TruthMines.Results.AdderCube.Chords

/-!
# Extending the tangent argument beyond a change of sign
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.AdderCube

open Finset Function Real
open scoped Classical

open AdderSquare (sym)

namespace Index

variable (v : Index)

private def slack (w z : ℝ) :=
  v.bend*(v.quad 1 z w)^(v.q/2) - (sym v.q 1 z + sym v.q 1 w)/2

private def slopeSlack (w z : ℝ) :=
  v.bend*(v.quad 1 z w)^((v.q-2)/2) * (v.q*z/(2*v.delta)) -
    (v.q/4)*((1+z)*|1+z|^(v.q-2) - (1-z)*|1-z|^(v.q-2))

private theorem diff_slack (w z : ℝ) : HasDerivAt (v.slack w) (v.slopeSlack w z) z := by
  have hh : HasDerivAt (fun x ↦ v.quad 1 x w) (z/v.delta) z := by
    convert (((((hasDerivAt_id' z).pow 2).add_const (w^2)).div_const (2*v.delta)).const_add
      ((1:ℝ)^2)) using 1
    · rfl
    norm_num
    ring
  have hl : HasDerivAt (fun x ↦ sym v.q 1 x)
      ((v.q/2)*((1+z)*|1+z|^(v.q-2) - (1-z)*|1-z|^(v.q-2))) z := by
    convert (((diff_abs v.q_ge (1+z)).comp z ((hasDerivAt_id' z).const_add 1)).add
      ((diff_abs v.q_ge (1-z)).comp z ((hasDerivAt_id' z).const_sub 1))).div_const 2 using 1
    · rfl
    ring
  convert ((hh.rpow_const (p := v.q/2) (.inl (v.quad_pos z w).ne')).const_mul v.bend).sub
    ((hl.add_const (sym v.q 1 w)).div_const 2) using 1
  · rfl
  unfold slopeSlack
  rw [show v.q/2-1 = (v.q-2)/2 by ring]
  ring

private theorem scale_tail (hq : v.q ≤ 3) (z w : ℝ) :
    |1+z|^(v.q-2)*v.delta ≤ v.bend*(v.quad 1 z w)^((v.q-2)/2) := by
  have hd := v.delta_pos
  have hs : (1+z)^2 ≤ 3*v.quad 1 z w := by
    have hh : z^2/2 ≤ (z^2+w^2)/(2*v.delta) := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left v.delta_le (sq_nonneg z), sq_nonneg w]
    unfold quad
    linarith only [hh, sq_nonneg (z-2)]
  have he := rpow_le_rpow (sq_nonneg _) hs (show 0 ≤ (v.q-2)/2 by linarith [v.q_ge])
  rw [AdderSquare.sq_power, mul_rpow (by norm_num) (v.quad_nonneg _ _ _)] at he
  refine (mul_le_mul_of_nonneg_right he hd.le).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right ((v.high_scale hq).trans (v.bend_ge hq))
    (rpow_nonneg (v.quad_nonneg _ _ _) _)

private theorem slope_nonneg (hq : v.q ≤ 3) (w : ℝ) {z : ℝ} (hz : 1 ≤ z) :
    0 ≤ v.slopeSlack w z := by
  have hp := v.q_pos
  have hd := v.delta_pos
  have hz' : 0 < z := by linarith
  have hab : |1-z|^(v.q-2) ≤ |1+z|^(v.q-2) := by
    apply rpow_le_rpow (abs_nonneg _) _ (by linarith [v.q_ge])
    rw [abs_of_nonpos (by linarith : 1-z ≤ 0), abs_of_nonneg (by linarith : 0 ≤ 1+z)]
    linarith
  rw [slopeSlack, sub_nonneg]
  refine le_trans (b := v.q/4*(2*z*|1+z|^(v.q-2))) ?_ ?_
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [mul_le_mul_of_nonneg_left hab (sub_nonneg.mpr hz)]
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (v.scale_tail hq z w) (by positivity : 0 ≤ v.q*z)]

private theorem clip (hq : v.q ≤ 3) (w z : ℝ) :
    v.slack w (min z 1) ≤ v.slack w z := by
  rcases le_total z 1 with h|h
  · rw [min_eq_left h]
  rw [min_eq_right h]
  have hm : MonotoneOn (v.slack w) (Set.Ici 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun x _ ↦ (v.diff_slack w x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (v.diff_slack w x).hasDerivWithinAt)
    exact fun _ hx ↦ v.slope_nonneg hq w (interior_subset hx)
  exact hm (Set.mem_Ici.mpr le_rfl) h h

private theorem swap (y z : ℝ) : v.slack y z = v.slack z y := by
  unfold slack quad
  rw [add_comm (z^2), add_comm (sym v.q 1 z)]

theorem full_range (hq : v.q ≤ 3) (y z : ℝ) :
    (sym v.q 1 y + sym v.q 1 z)/2 ≤ v.bend*(v.quad 1 y z)^(v.q/2) := by
  have hh := v.center_bound hq (le_min (abs_nonneg y) zero_le_one) (min_le_right _ _)
    (le_min (abs_nonneg z) zero_le_one) (min_le_right _ _)
  have he : 0 ≤ v.slack |z| |y| := by
    refine le_trans ?_ (v.clip hq |z| |y|)
    rw [swap]
    refine le_trans ?_ (v.clip hq (min |y| 1) |z|)
    rw [swap]
    exact sub_nonneg.mpr hh
  unfold slack quad at he
  rw [sq_abs, sq_abs, show sym v.q 1 |y| = sym v.q 1 y by
    simpa using AdderSquare.sym_abs v.q 1 y, show sym v.q 1 |z| = sym v.q 1 z by
    simpa using AdderSquare.sym_abs v.q 1 z] at he
  exact sub_nonneg.mp he

end Index

end TruthMines.Results.AdderCube
