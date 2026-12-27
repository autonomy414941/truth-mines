module

public import Scratch15.Kernel

/-! The normalized Laplace transform is holomorphic on the full open
right half-plane. Its derivative estimate at 0 is treated separately. -/
@[expose] public section

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open TruthMines.Core.Analysis.LaplaceAnalytic

namespace Projection.Abel

variable {b : ℕ → ℂ} {r : ℕ} {δ C : ℝ}

theorem HasPower.integrable (h : HasPower (polygon b) r δ C)
    {u : ℝ} (hu : 0 < u) :
    Integrable (fun t : ℝ => ‖polygon b t‖*Real.exp (-(u*t))) := by
  obtain ⟨hδ,hδ',hc,he⟩ := h
  rw [← integrableOn_iff_integrable_of_support_subset (s:=Ioi 0) (by
    intro x hx
    by_contra h
    have hz := polygon_zero b (le_of_not_gt (show ¬ 0 < x from h))
    exact hx (by simp [hz]))]
  have h1 := (exp_integrable hu (show -1 < 2-δ by linarith)).const_mul C
  have h2 := (exp_integrable hu (show (-1:ℝ)<2 by norm_num)).const_mul (r/2:ℝ)
  refine (h1.add h2).mono' ?_ ?_
  · exact (((continuous_polygon b).norm).mul (by fun_prop)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hp : 0 < t := ht
  have hd := norm_sub_le_norm_sub_add_norm_sub (polygon b t) ((r:ℂ)*t^2/2) 0
  rw [sub_zero, sub_zero, norm_div, norm_mul, Complex.norm_natCast, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp, Complex.norm_ofNat] at hd
  have hb := hd.trans (add_le_add_left (he t hp) _)
  simp only [Pi.add_apply, Real.rpow_two, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)]
  linarith only [mul_le_mul_of_nonneg_right hb (Real.exp_pos (-(u*t))).le]

def shift (t : ℝ) : ℂ →L[ℂ] ℂ := -(t:ℂ) • ContinuousLinearMap.id ℂ ℂ

theorem shift_apply (t : ℝ) (z : ℂ) : shift t z = -(t:ℂ)*z := rfl

theorem norm_shift (t : ℝ) : ‖shift t‖ = |t| := by
  simp [shift, norm_smul]

theorem HasPower.analytic (h : HasPower (polygon b) r δ C) {z : ℂ} (hz : 0 < z.re) :
    AnalyticAt ℂ (laplace (polygon b)) z := by
  let a : NNReal := ⟨z.re/2,by positivity⟩
  have hpos : (0:ℝ) < a := half_pos hz
  have hshift : Continuous shift := by unfold shift; fun_prop
  have hi : Integrable (fun t : ℝ => ‖polygon b t*Complex.exp (shift t z)‖ *
      Real.exp (a*‖shift t‖)) := by
    apply (h.integrable hpos).congr
    filter_upwards with t
    by_cases ht : t ≤ 0
    · simp [polygon_zero b ht]
    simp only [norm_mul, Complex.norm_exp, shift_apply, Complex.mul_re, Complex.neg_re,
      Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im, neg_zero, zero_mul,
      sub_zero, norm_shift, abs_of_pos (lt_of_not_ge ht)]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    rw [show (a:ℝ) = z.re/2 from rfl]
    ring
  have ha := analyticAt_laplace_of_integrable_exp_margin volume shift
    hshift.aestronglyMeasurable (polygon b) (continuous_polygon b).aestronglyMeasurable
    z hpos hi
  exact (analyticAt_id.pow 2).mul ha

theorem HasPower.euler {F : Type} [Field F] [NumberField F]
    {W : WeierstrassCurve F} (h : HasPower (polygon (Euler.jump W)) r δ C)
    {u : ℝ} (hu : 5 ≤ u) :
    logDeriv W.LSeries (1+(u:ℂ)) = laplace (polygon (Euler.jump W)) u := by
  have hh : 6 ≤ (1+(u:ℂ)).re := by simp; linarith
  have hj := h.summable hh
  rw [Euler.logDeriv_eq W (by linarith) hj, laplace_eq_lseries _ (by linarith) hj]

end Projection.Abel
