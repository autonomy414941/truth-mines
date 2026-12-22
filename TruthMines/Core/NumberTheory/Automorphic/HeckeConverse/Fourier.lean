module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecificLimits.Normed
public import TruthMines.Core.NumberTheory.Automorphic.HeckeConverse.Basic

/-! # Fourier series from polynomially growing Dirichlet coefficients -/

@[expose] public section
noncomputable section
open Complex MeasureTheory Filter Set UpperHalfPlane ModularGroup
open scoped MatrixGroups ModularForm Manifold Real Topology

namespace TruthMines.Core.NumberTheory.Automorphic.HeckeConverse

/-- The analytic function on the open unit disk determined by the input sequence. -/
def diskSeries (a : ℕ → ℂ) (q : ℂ) : ℂ := ∑' n : ℕ, a n * q ^ n

/-- The function to be proved modular, before imposing a transformation at S. -/
def fourier (a : ℕ → ℂ) (τ : ℍ) : ℂ := diskSeries a (Function.Periodic.qParam 1 τ)

private theorem shifted_poly_geom (d : ℕ) {r : ℝ} (hr : 0 < r) (h1 : r < 1) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ d * r ^ n) := by
  have hs := summable_pow_mul_geometric_of_norm_lt_one d (r := r)
    (by simpa [Real.norm_eq_abs, abs_of_pos hr] using h1)
  have hs' := (summable_nat_add_iff 1).mpr hs
  apply (hs'.mul_right r⁻¹).congr
  intro n
  push_cast
  rw [pow_succ, mul_assoc, mul_assoc, mul_inv_cancel₀ hr.ne', mul_one]

theorem bound_coeff_geom {a : ℕ → ℂ} (ha : PolynomialGrowth a) {r : ℝ}
    (hr : 0 < r) (h1 : r < 1) : Summable (fun n : ℕ => ‖a n‖ * r ^ n) := by
  obtain ⟨d, C, _, h⟩ := ha
  refine Summable.of_nonneg_of_le (fun n => by positivity)
    (fun n => ?_) ((shifted_poly_geom d hr h1).mul_left C)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h n) (pow_nonneg hr.le _)

theorem summable_disk {a : ℕ → ℂ} (ha : PolynomialGrowth a) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => a n * q ^ n) := by
  obtain ⟨r, hqr, hr⟩ := exists_between hq
  refine Summable.of_norm_bounded (bound_coeff_geom ha ((norm_nonneg _).trans_lt hqr) hr) ?_
  intro n
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hqr.le _) (norm_nonneg _)

theorem hasSum_fourier {a : ℕ → ℂ} (ha : PolynomialGrowth a) (τ : ℍ) :
    HasSum (fourierTerm a τ) (fourier a τ) :=
  (summable_disk ha (Function.Periodic.norm_qParam_lt_one zero_lt_one τ.im_pos)).hasSum

theorem differentiableAt_disk {a : ℕ → ℂ} (ha : PolynomialGrowth a) {q : ℂ} (hq : ‖q‖ < 1) :
    DifferentiableAt ℂ (diskSeries a) q := by
  obtain ⟨r, hqr, hr⟩ := exists_between hq
  have hd := Complex.differentiableOn_tsum_of_summable_norm
    (F := fun (n : ℕ) (w : ℂ) => a n * w ^ n)
    (U := Metric.ball 0 r) (bound_coeff_geom ha ((norm_nonneg _).trans_lt hqr) hr)
    (fun n => (by fun_prop : Differentiable ℂ (fun w : ℂ => a n * w ^ n)).differentiableOn)
    Metric.isOpen_ball (fun n w hw => by
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        (mem_ball_zero_iff.mp hw).le _) (norm_nonneg _))
  exact hd.differentiableAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hqr))

theorem mdiff_fourier {a : ℕ → ℂ} (ha : PolynomialGrowth a) : MDiff (fourier a) := by
  intro τ
  exact (differentiableAt_disk ha (Function.Periodic.norm_qParam_lt_one zero_lt_one τ.im_pos)).mdifferentiableAt.comp τ
    (Function.Periodic.differentiable_qParam.mdifferentiable.comp UpperHalfPlane.mdifferentiable_coe τ)

theorem fourier_zeroAt {a : ℕ → ℂ} (ha : PolynomialGrowth a) (ha0 : a 0 = 0) :
    UpperHalfPlane.IsZeroAtImInfty (fourier a) := by
  have hz : diskSeries a 0 = 0 := by simp [diskSeries, zero_pow_eq, ha0]
  change Tendsto (fun τ : ℍ => diskSeries a (Function.Periodic.qParam 1 τ)) atImInfty (𝓝 0)
  simpa only [Function.comp_def, hz] using
    (differentiableAt_disk ha (show ‖(0 : ℂ)‖ < 1 by simp)).continuousAt.tendsto.comp
      (UpperHalfPlane.qParam_tendsto_atImInfty zero_lt_one)

set_option backward.isDefEq.respectTransparency.types false in
theorem fourier_T (a : ℕ → ℂ) (k : ℤ) : fourier a ∣[k] ModularGroup.T = fourier a := by
  ext τ
  rw [ModularForm.SL_slash_apply, UpperHalfPlane.denom, UpperHalfPlane.modular_T_smul, ModularGroup.T]
  simp [fourier, Function.Periodic.qParam, ← Complex.exp_periodic (2 * π * Complex.I * τ)]
  ring_nf

end TruthMines.Core.NumberTheory.Automorphic.HeckeConverse
