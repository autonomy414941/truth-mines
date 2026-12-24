module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Growth
import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.LogDerivativeDisk
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Logarithmic derivative on a prescribed zero-free disc

The shared disc argument is independent of the source of nonvanishing.
The polynomial growth bound and right-line lower bound suffice to apply
the logarithmic derivative estimate on any zero-free disc centered on Re s = 2.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic

open Complex Filter Topology DirichletCharacter MeasureTheory Set Metric Asymptotics

/-- Uniform local logarithmic derivative bound when the centered disc is
zero-free. The only condition on the inner point is its distance from
the boundary, not membership in a prescribed global zero-free half-plane. -/
theorem norm_logDeriv_poleFreeLFunction_le_of_disc_nonzero {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {R δ : ℝ} {s : ℂ}
    (hR : R ≤ 3/2) (hδ : 0 < δ)
    (hfree : ∀ w ∈ ball (2+s.im*I) R, poleFreeLFunction χ w ≠ 0)
    (hdist : ‖s-(2+s.im*I)‖ ≤ R-δ) :
    ‖logDeriv (poleFreeLFunction χ) s‖ ≤
      60 * (1 + Real.log N + Real.log (|s.im| + 2)) / δ ^ 2 := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  set T : ℝ := |s.im| + 2 with hT
  have hT2 : 2 ≤ T := by linarith [abs_nonneg s.im]
  have hlN : 0 ≤ Real.log N := Real.log_nonneg hN
  have hlT : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  let c : ℂ := 2 + s.im * I
  have hcre : c.re = 2 := by simp [c]
  have hball (w : ℂ) (hw : w ∈ ball c R) : 1 / 2 < w.re ∧ ‖w‖ + 1 ≤ 3 * T := by
    rw [mem_ball_iff_norm] at hw
    have h1 := (Complex.abs_re_le_norm (w - c)).trans_lt hw
    rw [sub_re, hcre, abs_lt] at h1
    have h2 : ‖c‖ ≤ 2 + |s.im| := (norm_add_le _ _).trans (by simp)
    have h3 := norm_le_norm_add_norm_sub' w c
    exact ⟨by linarith, by linarith⟩
  have hlog : Real.exp (5 + Real.log N + 2 * Real.log T) = Real.exp 5 * N * T ^ 2 := by
    rw [Real.exp_add, Real.exp_add, Real.exp_log (by linarith), two_mul, Real.exp_add,
      Real.exp_log (by linarith), sq]
  have h5 : (108 : ℝ) ≤ Real.exp 5 := by
    have := Real.exp_one_gt_d9
    calc (108 : ℝ) ≤ 2.7 ^ 5 := by norm_num
      _ ≤ Real.exp 1 ^ 5 := by gcongr; linarith
      _ = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
  have h := norm_logDeriv_le_of_norm_le (f := poleFreeLFunction χ) (c := c) (z := s) (R := R)
    (M := 5 + Real.log N + 2 * Real.log T) (by positivity) hδ
    (differentiable_poleFreeLFunction χ).differentiableOn
    hfree (fun w hw => ?_) hdist
  · refine h.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    nlinarith [mul_nonneg (sub_nonneg.mpr hR) (show 0 ≤ 5 + Real.log N + 2*Real.log T by positivity)]
  · obtain ⟨hw1, hw2⟩ := hball w hw
    have hhalf := half_le_norm_poleFreeLFunction χ hcre
    have hwbound : ‖poleFreeLFunction χ w‖ ≤ 6 * (N : ℝ) * (‖w‖ + 1) ^ 2 := by
      refine norm_poleFreeLFunction_le_of_re χ (by linarith) (by linarith) ?_
      have hm := mul_le_mul_of_nonneg_right hw1.le (by positivity : 0 ≤ (6 : ℝ) * N)
      nlinarith only [hN, hm]
    calc ‖poleFreeLFunction χ w‖ ≤ 6 * N * (‖w‖ + 1) ^ 2 := hwbound
      _ ≤ 6 * N * (3 * T) ^ 2 := by gcongr
      _ = 108 * N * T ^ 2 * (1 / 2) := by ring
      _ ≤ Real.exp 5 * N * T ^ 2 * ‖poleFreeLFunction χ c‖ := by gcongr
      _ = _ := by rw [hlog]

end TruthMines.Core.NumberTheory.Analytic
