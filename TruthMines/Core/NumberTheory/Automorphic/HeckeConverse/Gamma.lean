module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import TruthMines.Core.NumberTheory.Automorphic.HeckeConverse.Basic

/-! # Absolute integrability on a right vertical line

Euler's integral and two applications of the gamma recurrence suffice.
No Stirling formula or unproved decay condition is needed.
-/

@[expose] public section
noncomputable section
open Complex Filter MeasureTheory Set
open scoped Topology Real
namespace TruthMines.Core.NumberTheory.Automorphic.HeckeConverse

open ExtendedRiemannHypothesis.Rectangle

theorem norm_Gamma_le_real {s : ℂ} (hs : 0 < s.re) : ‖Complex.Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Complex.Gamma_eq_integral hs, Complex.GammaIntegral, Real.Gamma_eq_integral hs]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp

/-- A uniform integrable majorant for gamma on any line with real part at least one. -/
theorem gamma_line_bound {σ : ℝ} (hσ : 1 ≤ σ) (t : ℝ) :
    ‖Complex.Gamma (xy σ t)‖ ≤ Real.Gamma (σ + 2) * (1 + t ^ 2)⁻¹ := by
  let s := xy σ t
  have hs : s ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    simp [s] at h'
    linarith
  have hs' : s + 1 ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    simp [s] at h'
    linarith
  have hr : 0 < (s + 1 + 1).re := by simp [s]; linarith
  have hg := norm_Gamma_le_real hr
  rw [Complex.Gamma_add_one (s + 1) hs', Complex.Gamma_add_one s hs, norm_mul, norm_mul] at hg
  have he : (s + 1 + 1).re = σ + 2 := by simp [s]; ring
  rw [he] at hg
  have le1 : ‖s‖ ≤ ‖s + 1‖ := by
    have h1 := Complex.sq_norm s
    have h2 := Complex.sq_norm (s + 1)
    simp [Complex.normSq_apply, s] at h1 h2
    nlinarith [norm_nonneg s, norm_nonneg (s + 1)]
  have hb : 1 + t ^ 2 ≤ ‖s‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [s, xy_re, xy_im]
    nlinarith [sq_nonneg (σ - 1)]
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : 0 < 1 + t ^ 2)]
  calc
    ‖Complex.Gamma s‖ * (1 + t ^ 2) ≤ ‖Complex.Gamma s‖ * (‖s‖ * ‖s‖) := by
      simpa [pow_two] using mul_le_mul_of_nonneg_left hb (norm_nonneg _)
    _ ≤ ‖s + 1‖ * (‖s‖ * ‖Complex.Gamma s‖) := by
      calc _ = ‖s‖ * (‖s‖ * ‖Complex.Gamma s‖) := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_right le1 (by positivity)
    _ ≤ Real.Gamma (σ + 2) := hg

/-- Genuine vertical integrability of the gamma factor, not a strip-decay assumption. -/
theorem gamma_vertical {σ : ℝ} (hσ : 1 ≤ σ) : VerticalIntegrable Complex.Gamma σ := by
  have hd : Continuous (fun t : ℝ => Complex.Gamma (xy σ t)) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    refine (Complex.differentiableAt_Gamma _ (fun n hn => ?_)).continuousAt.comp ?_
    · have e := congrArg Complex.re hn
      simp at e
      have := Nat.cast_nonneg (α := ℝ) n
      linarith
    · unfold xy
      fun_prop
  have hi := integrable_inv_one_add_sq.const_mul (Real.Gamma (σ + 2))
  exact hi.mono' hd.aestronglyMeasurable (Filter.Eventually.of_forall (gamma_line_bound hσ))

end TruthMines.Core.NumberTheory.Automorphic.HeckeConverse
