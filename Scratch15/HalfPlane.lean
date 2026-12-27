module

public import Scratch15.Tube
public import Mathlib.Analysis.Complex.HasPrimitives

@[expose] public section

/-! One complex primitive on the whole half-plane, obtained by pulling
back the primitive on the unit disk. -/

noncomputable section
set_option autoImplicit false
open Filter Set Topology Metric

namespace Projection.Abel

def cayley (z : ℂ) := (1-z)/(1+z)
def factor (z : ℂ) := -2/(1+z)^2

theorem cayley_deriv {z : ℂ} (hz : 1+z ≠ 0) :
    HasDerivAt cayley (factor z) z := by
  have H := ((hasDerivAt_id' z).const_sub 1).div ((hasDerivAt_id' z).const_add 1) hz
  convert H using 1
  · rfl
  · unfold factor
    ring

theorem cayley_right {z : ℂ} (hz : 0 < z.re) :
    1+z ≠ 0 ∧ cayley z ∈ ball (0:ℂ) 1 := by
  have hn : 1+z ≠ 0 := by
    intro he
    have hh := congrArg Complex.re he
    simp only [Complex.add_re,Complex.one_re,Complex.zero_re] at hh
    linarith
  refine ⟨hn,?_⟩
  rw [mem_ball, dist_zero_right, cayley, norm_div, div_lt_one (norm_pos_iff.mpr hn)]
  have h : ‖1-z‖^2 < ‖1+z‖^2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
    linarith
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h

theorem cayley_ball {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) :
    1+z ≠ 0 ∧ 0 < (cayley z).re := by
  rw [mem_ball, dist_zero_right] at hz
  have hn : 1+z ≠ 0 := by
    intro he
    have h := eq_neg_of_add_eq_zero_right he
    simp [h] at hz
  refine ⟨hn, ?_⟩
  rw [cayley, Complex.div_re, ← add_div]
  apply div_pos _ (by rw [Complex.normSq_eq_norm_sq]; exact pow_pos (norm_pos_iff.mpr hn) _)
  have h := pow_lt_pow_left₀ hz (norm_nonneg _) (by decide : 2 ≠ 0)
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im] at h ⊢
  linarith

theorem primitive_right {f : ℂ → ℂ}
    (hf : ∀ z : ℂ, 0 < z.re → AnalyticAt ℂ f z) :
    Complex.IsExactOn f {z | 0 < z.re} := by
  let h := fun z => f (cayley z)*factor z
  have hh : DifferentiableOn ℂ h (ball (0:ℂ) 1) := by
    intro z hz
    obtain ⟨hn,hz'⟩ := cayley_ball hz
    have hd := (hf _ hz').differentiableAt.comp z (cayley_deriv hn).differentiableAt
    have hd' : DifferentiableAt ℂ factor z := by unfold factor; fun_prop (disch:=positivity)
    exact (hd.mul hd').differentiableWithinAt
  obtain ⟨g,hg⟩ := hh.isExactOn_ball
  refine ⟨g ∘ cayley, fun z hz => ?_⟩
  obtain ⟨hn,hz'⟩ := cayley_right hz
  have ha : cayley (cayley z) = z := by
    have he : 1+cayley z = 2/(1+z) := by unfold cayley; field_simp; ring
    rw [cayley,he,cayley]
    field_simp
    ring
  have hw : factor (cayley z)*factor z = 1 := by
    have he : 1+cayley z = 2/(1+z) := by unfold cayley; field_simp; ring
    unfold factor
    rw [he]
    field_simp
  have hcomp := (hg _ hz').comp z (cayley_deriv hn)
  rwa [show h (cayley z)*factor z = f z by
    unfold h; rw [ha, mul_assoc, hw, mul_one]] at hcomp

end Projection.Abel
