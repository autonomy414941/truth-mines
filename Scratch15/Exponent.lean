module

public import Scratch15.Native

/-! A power saving for the second primitive gives an integrable error
in the real logarithmic derivative after removal of r/u. -/
@[expose] public section

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory Topology

namespace Projection.Abel

variable {b : ℕ → ℂ} {r : ℕ} {δ C u : ℝ}

def baseKernel (r : ℕ) (u t : ℝ) : ℂ :=
  (r:ℂ)*t^2/2 * Real.exp (-(u*t))

def remainder (b : ℕ → ℂ) (r : ℕ) (u t : ℝ) :=
  (polygon b t - (r:ℂ)*t^2/2)*Real.exp (-(u*t))

theorem baseKernel_integrable (hu : 0 < u) (r : ℕ) :
    IntegrableOn (baseKernel r u) (Ioi 0) := by
  have hi := exp_integrable hu (by norm_num : (-1:ℝ)<2)
  rw [show baseKernel r u = fun t : ℝ =>
    (r/2:ℂ)*↑(t^(2:ℝ)*Real.exp (-(u*t))) by
    ext t
    unfold baseKernel
    rw [Real.rpow_two]
    push_cast
    ring]
  exact hi.ofReal.const_mul _

theorem baseKernel_eval (hu : 0 < u) (r : ℕ) :
    (u:ℂ)^2 * (∫ t in Ioi 0, baseKernel r u t) = r/(u:ℂ) := by
  have hh := Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0:ℝ)<3) hu
  have hg := Real.Gamma_nat_eq_factorial 2
  norm_num [Nat.factorial] at hg
  norm_num [hg] at hh
  rw [show baseKernel r u = fun t : ℝ => (r/2:ℂ)*↑(t^2*Real.exp (-(u*t))) by
    ext t; unfold baseKernel; push_cast; ring]
  rw [integral_const_mul,integral_complex_ofReal,hh]
  push_cast
  field_simp

theorem HasPower.remainder_bound (h : HasPower (polygon b) r δ C) (hu : 0 < u) :
    IntegrableOn (remainder b r u) (Ioi 0) ∧
    ‖∫ t in Ioi 0, remainder b r u t‖ ≤ C*((1/u)^(3-δ)*Real.Gamma (3-δ)) := by
  obtain ⟨hδ,hd,hc,hh⟩ := h
  have hi := (exp_integrable hu (show -1 < 2-δ by linarith)).const_mul C
  have hb : ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0),
      ‖remainder b r u t‖ ≤ C*(t^((2:ℝ)-δ)*Real.exp (-(u*t))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    unfold remainder
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hh t ht) (Real.exp_pos _).le
  have hr : Continuous (remainder b r u) :=
    ((continuous_polygon b).sub (by fun_prop)).mul (by fun_prop)
  refine ⟨hi.mono' hr.aestronglyMeasurable hb,?_⟩
  have hv := norm_integral_le_of_norm_le hi hb
  rw [integral_const_mul, show 2-δ = 3-δ-1 by ring,
    Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith) hu] at hv
  exact hv

theorem HasPower.real_bound (h : HasPower (polygon b) r δ C) (hu : 0 < u) :
    ‖laplace (polygon b) u - r/(u:ℂ)‖ ≤
      (C*Real.Gamma (3-δ))*u^(δ-1) := by
  obtain ⟨hi,hb⟩ := h.remainder_bound hu
  have he : (∫ t : ℝ, polygon b t * Complex.exp (-(t:ℂ)*u)) =
      (∫ t in Ioi 0, remainder b r u t) + ∫ t in Ioi 0, baseKernel r u t := by
    rw [← integral_add hi (baseKernel_integrable hu _),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Ioi 0)
        (f:=fun t : ℝ => polygon b t * Complex.exp (-(t:ℂ)*u))
        (by intro x hx; rw [polygon_zero b (le_of_not_gt hx),zero_mul])]
    apply integral_congr_ae
    filter_upwards with t
    unfold remainder baseKernel
    rw [Complex.ofReal_exp]
    push_cast
    rw [show -(t:ℂ)*u = -((u:ℂ)*t) by ring]
    ring
  rw [laplace, he, mul_add, baseKernel_eval hu, add_sub_cancel_right, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu]
  refine (mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans_eq ?_
  have hh : u^2*(1/u)^(3-δ) = u^(δ-1) := by
    rw [one_div,Real.inv_rpow hu.le,← Real.rpow_neg hu.le,← Real.rpow_two,
      ← Real.rpow_add hu]
    congr 1
    ring
  rw [← hh]
  ring

end Projection.Abel
