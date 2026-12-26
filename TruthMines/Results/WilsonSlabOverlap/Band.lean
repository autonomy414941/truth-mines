module

public import TruthMines.Results.WilsonSlabOverlap.Turn

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonSlabOverlap

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory

open scoped Quaternion RealInnerProductSpace

/-- A fixed orthonormal frame of imaginary unit quaternions. -/
def axis (i : Fin 3) : ℍ := ![⟨0,1,0,0⟩,⟨0,0,1,0⟩,⟨0,0,0,1⟩] i

@[simp] theorem axis_re (i : Fin 3) : (axis i).re = 0 := by fin_cases i <;> rfl

@[simp] theorem axis_norm (i : Fin 3) : ‖axis i‖ = 1 := by
  have h : ‖axis i‖ ^ 2 = 1 := by fin_cases i <;> simp [axis,norm2]
  nlinarith [norm_nonneg (axis i)]

theorem axis_sq (i : Fin 3) : axis i * axis i = -1 := by
  fin_cases i <;> apply Quaternion.ext <;> simp [axis]

def narrow (q : ℍ) (w : ℝ) (i : Fin 3) : Prop :=
  |q.re| ≤ w / 32 ∧ 1/2 ≤ |(axis i * q).re|

theorem band_axes {q : ℍ} (hq : ‖q‖ = 1) {w : ℝ} (hw : w ≤ 1)
    (h : |q.re| ≤ w / 32) : ∃ i, narrow q w i := by
  by_contra! hn
  have hm (i : Fin 3) : (axis i * q).re ^ 2 < 1/4 := by
    have hi : |(axis i * q).re| < 1/2 :=
      lt_of_not_ge fun hh => hn i ⟨h,hh⟩
    nlinarith [sq_abs (axis i * q).re, abs_nonneg (axis i * q).re]
  have h' : q.re ^ 2 < 1/4 := by nlinarith [sq_abs q.re,abs_nonneg q.re]
  have h0 := hm 0
  have h1 := hm 1
  have h2 := hm 2
  simp [axis] at h0 h1 h2
  nlinarith [norm2 q]

/-- A rational-slope rotation. The scalar part has only a quadratic loss. -/
theorem sloped_turn (i : Fin 3) (s : ℝ) (hs : |s| ≤ 1/8) :
    ∃ g : G, ∃ c : ℝ, 1/2 ≤ c ∧ c ≤ 1 ∧ 1-c ≤ s^2 ∧
      quat g = (c : ℍ) + (c*s) • axis i := by
  let r := Real.sqrt (1+s^2)
  have hr : r ^ 2 = 1+s^2 := Real.sq_sqrt (by positivity)
  have hr' : 0 ≤ r := Real.sqrt_nonneg _
  have h₁ : 1 ≤ r := by nlinarith [sq_nonneg s]
  have h₂ : r ≤ 2 := by nlinarith [sq_abs s, abs_nonneg s]
  have h₀ : 0 < r := by linarith
  let c := r⁻¹
  have hc : c * r = 1 := inv_mul_cancel₀ h₀.ne'
  have hc' : c ^ 2 + (c*s)^2 = 1 := by
    nlinarith [congrArg (fun x : ℝ => x ^ 2) hc, congrArg (fun x : ℝ => c ^ 2 * x) hr]
  let q := (c : ℍ) + (c*s) • axis i
  have hn : ‖q‖ = 1 := by
    have he := real_im q
    have hid : (axis i).im = axis i := by fin_cases i <;> rfl
    simp only [q,Quaternion.re_add, Quaternion.re_coe, Quaternion.re_smul, axis_re,
      smul_eq_mul, mul_zero, add_zero, Quaternion.im_add, Quaternion.im_coe,
      Quaternion.im_smul, zero_add, hid, norm_smul, axis_norm, mul_one, Real.norm_eq_abs,
      sq_abs] at he
    change c ^ 2 + (c*s)^2 = ‖q‖ ^ 2 at he
    nlinarith [norm_nonneg q]
  obtain ⟨g,hg⟩ := quat_onto q hn
  have hc0 : 0 ≤ c := (inv_pos.mpr h₀).le
  refine ⟨g,c,by nlinarith,by nlinarith,?_,hg⟩
  nlinarith [mul_nonneg (show 0 ≤ r-1 by linarith) (show 0 ≤ 1-c by nlinarith)]

end TruthMines.Results.WilsonSlabOverlap
