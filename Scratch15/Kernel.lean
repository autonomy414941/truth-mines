module

public import Scratch15.JumpBound
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TruthMines.Core.Analysis.LaplaceAnalytic

/-! A positive mass-one kernel for recovering the logarithmic
derivative from the ramp sum. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set MeasureTheory

namespace Projection.Abel

def kernel (u x : ℝ) := u^2*(max x 0*Real.exp (-(u*x)))

theorem kernel_nn (u x : ℝ) : 0 ≤ kernel u x := by
  unfold kernel
  positivity

theorem kernel_pos (u : ℝ) :
    kernel u = (Ioi (0:ℝ)).indicator (fun x => u^2*(x*Real.exp (-(u*x)))) := by
  ext x
  by_cases hx : 0 < x
  · simp [kernel, hx, max_eq_left hx.le]
  · simp [kernel, hx, max_eq_right (le_of_not_gt hx)]

theorem exp_integrable {u α : ℝ} (hu : 0 < u) (ha : -1 < α) :
    IntegrableOn (fun x : ℝ => x^α*Real.exp (-(u*x))) (Ioi 0) := by
  simpa [neg_mul] using
    (integrableOn_rpow_mul_exp_neg_mul_rpow ha (by norm_num : (0:ℝ) < 1) hu)

theorem kernel_int {u : ℝ} (hu : 0 < u) : Integrable (kernel u) := by
  rw [kernel_pos]
  have hh := exp_integrable hu (by norm_num : (-1:ℝ) < 1)
  simp only [Real.rpow_one] at hh
  exact (integrable_indicator_iff measurableSet_Ioi).mpr (hh.const_mul (u^2))

theorem kernel_mass {u : ℝ} (hu : 0 < u) :
    (∫ x : ℝ, kernel u x) = 1 := by
  rw [kernel_pos,integral_indicator measurableSet_Ioi,integral_const_mul]
  have hh := Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0:ℝ)<2) hu
  have hg := Real.Gamma_nat_eq_factorial 1
  norm_num at hg
  norm_num [hg] at hh
  rw [hh]
  field_simp

theorem shifted_mass {u : ℝ} (hu : 0 < u) (y : ℝ) :
    (∫ x : ℝ, kernel u (x-y)) = 1 := by
  simp_rw [sub_eq_add_neg]
  rw [integral_add_right_eq_self,kernel_mass hu]

def laplace (H : ℝ → ℂ) (z : ℂ) :=
  z^2 * ∫ t : ℝ, H t * Complex.exp (-(t:ℂ)*z)

def damped (b : ℕ → ℂ) (u : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  LSeries.term b (1+(u:ℂ)) n * (kernel u (t-Real.log n) : ℂ)

theorem damped_int (b : ℕ → ℂ) {u : ℝ} (hu : 0 < u) (n : ℕ) :
    Integrable (damped b u n) :=
  ((kernel_int hu).comp_sub_right _).ofReal.const_mul _

theorem integral_damped (b : ℕ → ℂ) {u : ℝ} (hu : 0 < u) (n : ℕ) :
    (∫ t : ℝ, damped b u n t) = LSeries.term b (1+(u:ℂ)) n := by
  unfold damped
  rw [integral_const_mul, integral_complex_ofReal, shifted_mass hu]
  simp

theorem integral_norm_damped (b : ℕ → ℂ) {u : ℝ} (hu : 0 < u) (n : ℕ) :
    (∫ t : ℝ, ‖damped b u n t‖) = ‖LSeries.term b (1+(u:ℂ)) n‖ := by
  simp only [damped, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (kernel_nn u _)]
  rw [integral_const_mul, shifted_mass hu, mul_one]

theorem damped_eq (b : ℕ → ℂ) (u : ℝ) (n : ℕ) (t : ℝ) :
    damped b u n t =
      (u:ℂ)^2*(layer b n t * Complex.exp (-(t:ℂ)*u)) := by
  by_cases hn : n = 0
  · simp [hn,damped,layer]
  have hpos : (0:ℝ)<n := by positivity
  have hp : (n:ℂ)^(1+(u:ℂ)) =
      n*Complex.exp (↑(Real.log n)*(u:ℂ)) := by
    rw [Complex.cpow_add _ _ (by exact_mod_cast hn), Complex.cpow_one]
    have hh := Complex.ofReal_cpow hpos.le u
    rw [Real.rpow_def_of_pos hpos,Complex.ofReal_exp,Complex.ofReal_mul,
      Complex.ofReal_natCast] at hh
    rw [hh]
  unfold damped layer kernel ramp
  rw [LSeries.term_of_ne_zero hn, hp,
    show -(u*(t-Real.log n)) = -(t*u)+Real.log n*u by ring,
    Real.exp_add]
  push_cast
  rw [neg_mul]
  field_simp

theorem laplace_eq_lseries (b : ℕ → ℂ) {u : ℝ} (hu : 0 < u)
    (hs : LSeriesSummable b (1+(u:ℂ))) :
    laplace (polygon b) u = LSeries b (1+(u:ℂ)) := by
  have hi := integral_tsum_of_summable_integral_norm (damped_int b hu)
    (by simp_rw [integral_norm_damped b hu]; exact hs.norm)
  simp_rw [integral_damped b hu] at hi
  unfold LSeries
  rw [hi]
  unfold laplace polygon
  simp_rw [damped_eq, tsum_mul_left, ← tsum_mul_right, integral_const_mul]

end Projection.Abel
