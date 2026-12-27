module

public import TruthMines.Core.MeasureTheory.GaugeTheory.ThermalExcitation
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Sharp evolution of the two-mode envelope

For a relative excitation list of mass at most x, raising each entry to
power 1+e gives a particular comparison of the *denominators* of the
inverse purities. This permits repeated changes of the transfer axis.
All Hilbert spaces and index sets may be infinite.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.ThermalTransfer

section Scalar

variable {x e u a : ℝ}

private theorem slope_le (hx : 0 < x) (hx' : x ≤ 1/4) (he : 0 ≤ e) :
    (x^e)^2 * (1 + 2*e*(1+x^2)) ≤ 1 := by
  have hlog : Real.log x ≤ -(1+x^2) := by
    have h := Real.log_le_log hx hx'
    rw [show (1:ℝ)/4 = (2^2)⁻¹ by norm_num, Real.log_inv, Real.log_pow] at h
    norm_num at h
    nlinarith only [h, Real.log_two_gt_d9, pow_le_pow_left₀ hx.le hx' 2]
  have hv : 1 + 2*e*(1+x^2) ≤ ((x^e)^2)⁻¹ := by
    rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_neg hx.le, Real.rpow_def_of_pos hx]
    apply le_trans _ (Real.add_one_le_exp _)
    norm_num
    nlinarith only [mul_le_mul_of_nonneg_right hlog he]
  exact (mul_le_mul_of_nonneg_left hv (sq_nonneg _)).trans_eq
    (mul_inv_cancel₀ (by positivity))

private theorem relative_square (ha : 0 ≤ a) (he : 0 ≤ e) :
    a^2 + 2*e*(a^2-a) ≤ (a^(1+e))^2 := by
  have hb := one_add_mul_self_le_rpow_one_add
    (show -1 ≤ a-1 by linarith only [ha]) (show 1 ≤ 1+2*e by linarith only [he])
  rw [add_sub_cancel] at hb
  have hid : (a^(1+e))^2 = a * a^(1+2*e) := by
    rw [← Real.rpow_mul_natCast ha,
      show (1+e)*(↑(2:ℕ) : ℝ) = 1+(1+2*e) by push_cast; ring,
      Real.rpow_add_of_nonneg ha (by norm_num) (by positivity), Real.rpow_one]
  rw [hid]
  linarith only [mul_le_mul_of_nonneg_left hb ha]

private theorem tangent_square (hx : 0 < x) (hu : 0 ≤ u) (he : 0 ≤ e) :
    (x^e)^2 * (u^2 + 2*e*(u^2-x*u)) ≤ (u^(1+e))^2 := by
  have h := relative_square (div_nonneg hu hx.le) he
  rw [Real.div_rpow hu hx.le, div_pow, Real.rpow_add hx, Real.rpow_one, div_pow, mul_pow] at h
  have hc := Real.rpow_pos_of_pos hx e
  field_simp at h
  linarith only [h]

private theorem mode_compare (hx : 0 < x) (hx' : x ≤ 1/4) (he : 0 ≤ e)
    (hu : 0 ≤ u) (hu' : u ≤ x) :
    (1+(x*x^e)^2)*u^2 - (1+x^2)*(u^(1+e))^2 ≤ x*(1-(x^e)^2)*u := by
  have h := mul_le_mul_of_nonneg_left (tangent_square hx hu he) (show 0 ≤ 1+x^2 by positivity)
  have h' := mul_le_mul_of_nonneg_right (slope_le hx hx' he)
    (show 0 ≤ x*u-u^2 by nlinarith only [mul_le_mul_of_nonneg_right hu' hu])
  linarith only [h, h']

end Scalar

variable {ι : Type*} {u v : ι → ℝ} {U V Y W x e c : ℝ}

/-- Sharp comparison of the two quadratic normalizations. -/
theorem denominatorComparison
    (hu : HasSum u U) (hy : HasSum (fun i => u i ^ 2) Y)
    (hw : HasSum (fun i => v i ^ 2) W) (hn : ∀ i, 0 ≤ u i)
    (he : 0 ≤ e) (hv : ∀ i, v i = u i ^ (1+e))
    (hx : 0 < x) (hx' : x ≤ 1/4) (ht : U ≤ x) :
    (1+Y) * (1+(x*x^e)^2) ≤ (1+x^2) * (1+W) := by
  have h : (1+(x*x^e)^2)*Y - (1+x^2)*W ≤ x*(1-(x^e)^2)*U := by
    apply hasSum_le _ ((hy.mul_left _).sub (hw.mul_left _)) (hu.mul_left _)
    intro i
    simp only [hv]
    exact mode_compare hx hx' he (hn _) ((le_hasSum hu i fun j _ => hn j).trans ht)
  have hc := Real.rpow_le_one hx.le (hx'.trans (by norm_num)) he
  have h' : 0 ≤ 1 - (x^e)^2 := sub_nonneg.mpr
    (pow_le_one₀ (Real.rpow_nonneg hx.le _) hc)
  linarith only [h, mul_le_mul_of_nonneg_left ht (mul_nonneg hx.le h')]

/-- The off-diagonal mass includes the two copies of the cross term
with the distinguished mode. -/
theorem crossComparison (hu : HasSum u U) (hv : HasSum v V)
    (hy : HasSum (fun i => u i ^ 2) Y) (hw : HasSum (fun i => v i ^ 2) W)
    (hn : ∀ i, 0 ≤ u i) (hp : ∀ i, 0 ≤ v i) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (h : ∀ i, v i ≤ c * u i) :
    (1+V)^2 - (1+W) ≤ c * ((1+U)^2 - (1+Y)) := by
  classical
  have hl (j) : v j ≤ u j := (h j).trans (mul_le_of_le_one_left (hn _) hc')
  have ht : V*V - W ≤ c * (U*U - Y) := by
    apply hasSum_le _ ((hv.mul_right V).sub hw) (((hu.mul_right U).sub hy).mul_left c)
    intro i
    have hi : V - v i ≤ U - u i := by
      apply hasSum_le _ (hasSum_ite_sub_hasSum hv i) (hasSum_ite_sub_hasSum hu i)
      intro j
      split
      · exact le_rfl
      exact hl _
    have hz := sub_nonneg.mpr (le_hasSum hv i fun j _ => hp j)
    have hb := mul_le_mul (h i) hi hz (mul_nonneg hc (hn _))
    linarith only [hb]
  linarith only [ht, hasSum_le h hv (hu.mul_left c)]

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.ThermalTransfer
