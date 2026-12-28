module

public import TruthMines.Results.WilsonSlabOverlap.Band

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonSlabOverlap

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory

open scoped Quaternion RealInnerProductSpace

def bracket (w x : ℍ) := w * x - x * w

theorem bracket_lagrange {w x : ℍ} (hw : w.re = 0) (hx : x.re = 0) :
    ‖bracket w x‖ ^ 2 = 4 * (‖w‖ ^ 2 * ‖x‖ ^ 2 - ⟪w,x⟫ ^ 2) := by
  simp [norm2,bracket,Quaternion.inner_def,hw,hx]
  ring

theorem perpendicular (y : ℍ) : ∃ d : ℍ, d.re = 0 ∧ ‖d‖ = 1 ∧ ⟪d,y⟫ = 0 := by
  by_cases h : y.imI = 0
  · exact ⟨axis 0,axis_re _,axis_norm _,by simp [axis, Quaternion.inner_def,h]⟩
  let v : ℍ := ⟨0,-y.imJ,y.imI,0⟩
  have hv : v ≠ 0 := fun he => h (congrArg (fun q : ℍ => q.imJ) he)
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hz : ⟪v,y⟫ = 0 := by simp [Quaternion.inner_def,v]; ring
  refine ⟨‖v‖⁻¹ • v,by simp [v],?_,by rw [real_inner_smul_left,hz,mul_zero]⟩
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hn).le,inv_mul_cancel₀ hn.ne']

theorem orthogonal_sq (w x : ℍ) (h : ‖w‖ = 1) :
    ‖x - ⟪w,x⟫ • w‖ ^ 2 = ‖x‖ ^ 2 - ⟪w,x⟫ ^ 2 := by
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,h,mul_one,sq_abs,
    real_inner_comm w x]
  ring

theorem projection_le {w x d : ℍ} (hw : w.re = 0) (hx : x.re = 0)
    (h : ‖w‖ = 1) (hd : ‖d‖ = 1) :
    |⟪d,x⟫| ≤ ‖bracket w x‖/2 + ‖x‖ * |⟪d,w⟫| := by
  have he : ‖x - ⟪w,x⟫ • w‖ ≤ ‖bracket w x‖/2 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [orthogonal_sq _ _ h,div_pow,bracket_lagrange hw hx,h]
    exact le_of_eq (by ring)
  have ht := abs_real_inner_le_norm d (x - ⟪w,x⟫ • w)
  rw [hd,one_mul,inner_sub_right, real_inner_smul_right] at ht
  have hu := abs_real_inner_le_norm w x
  rw [h,one_mul] at hu
  calc
    _ ≤ |⟪d,x⟫ - ⟪w,x⟫ * ⟪d,w⟫| + |⟪w,x⟫ * ⟪d,w⟫| := by
      simpa using abs_sub_le ⟪d,x⟫ (⟪w,x⟫ * ⟪d,w⟫) 0
    _ ≤ _ := by
      rw [abs_mul]
      exact add_le_add (ht.trans he) (mul_le_mul_of_nonneg_right hu (abs_nonneg _))

theorem perpendicular_le {w y d : ℍ} (hw : w.re = 0) (hy : y.re = 0)
    (h : ‖w‖ = 1) (hd : ‖d‖ = 1) (ho : ⟪d,y⟫ = 0) :
    ‖y‖ * |⟪d,w⟫| ≤ ‖bracket w y‖ / 2 := by
  have he := sq_le_sq' (neg_le_of_abs_le (abs_real_inner_le_norm (w - ⟪d,w⟫ • d) y))
    (le_of_abs_le (abs_real_inner_le_norm (w - ⟪d,w⟫ • d) y))
  rw [inner_sub_left,real_inner_smul_left,ho,mul_zero,sub_zero,mul_pow,orthogonal_sq _ _ hd,h] at he
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_abs,div_pow,bracket_lagrange hw hy,h]
  linarith

end TruthMines.Results.WilsonSlabOverlap
