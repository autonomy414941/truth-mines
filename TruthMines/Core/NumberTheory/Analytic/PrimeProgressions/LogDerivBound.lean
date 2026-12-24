module

public import TruthMines.Core.NumberTheory.Analytic.PrimeProgressions.ZeroFree
import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.LogDerivativeDisk

/-!
# The logarithmic derivative of a Dirichlet `L`-function near the critical line

For `1 / 2 + δ ≤ Re s ≤ 2` the logarithmic derivative of `poleFreeLFunction χ` is at most
`60 (1 + log N + log (|Im s| + 2)) / δ²` (`norm_logDeriv_poleFreeLFunction_le`), uniformly in the
Dirichlet character `χ` modulo `N`.

The proof bounds `poleFreeLFunction χ` polynomially in `N` and `|s|` by partial summation, bounds it
from below on `Re s = 2`, and applies the Borel–Carathéodory theorem to its logarithm on a disc of
radius `3 / 2` centred on that line. The logarithm exists because there are no zeros with
`Re s > 1 / 2` (`poleFreeLFunction_ne_zero`).

## References

* H. Davenport, *Multiplicative Number Theory*, §§19, 20.
* E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*, §§3.9, 14.2.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic

open Complex Filter Topology DirichletCharacter MeasureTheory Set Metric Asymptotics

/-- **The logarithmic derivative near the critical line.** For every Dirichlet character `χ` modulo
`N` and `1 / 2 + δ ≤ Re s ≤ 2`, the logarithmic derivative of the pole-free `L`-function of `χ` is
at most `60 (1 + log N + log (|Im s| + 2)) / δ²`. The proof uses that there are no zeros with
`Re s > 1 / 2`. -/
theorem norm_logDeriv_poleFreeLFunction_le {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {δ : ℝ}
    (hδ : 0 < δ) {s : ℂ} (hs : 1 / 2 + δ ≤ s.re) (hs2 : s.re ≤ 2) :
    ‖logDeriv (poleFreeLFunction χ) s‖ ≤
      60 * (1 + Real.log N + Real.log (|s.im| + 2)) / δ ^ 2 := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  set T : ℝ := |s.im| + 2 with hT
  have hT2 : 2 ≤ T := by linarith [abs_nonneg s.im]
  have hlN : 0 ≤ Real.log N := Real.log_nonneg hN
  have hlT : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  let c : ℂ := 2 + s.im * I
  have hcre : c.re = 2 := by simp [c]
  have hball (w : ℂ) (hw : w ∈ ball c (3 / 2)) : 1 / 2 < w.re ∧ ‖w‖ + 1 ≤ 3 * T := by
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
  have h := norm_logDeriv_le_of_norm_le (f := poleFreeLFunction χ) (c := c) (z := s) (R := 3 / 2)
    (M := 5 + Real.log N + 2 * Real.log T) (by positivity) hδ
    (differentiable_poleFreeLFunction χ).differentiableOn
    (fun w hw => poleFreeLFunction_ne_zero χ (hball w hw).1) (fun w hw => ?_) ?_
  · refine h.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    linarith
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
  · have : s - c = ((s.re - 2 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [c]
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith

end TruthMines.Core.NumberTheory.Analytic
