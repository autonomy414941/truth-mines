module

public import TruthMines.Core.NumberTheory.Analytic.PrimeProgressions.ZeroFree
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Liouville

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

/-! ## Borel–Carathéodory -/

/-- If `f` has no zero in a disc and `|f| ≤ eᴹ |f(centre)|` there, then `f' / f` is `O(M R / δ²)` at
distance `δ` from the boundary. -/
private theorem norm_logDeriv_le_of_norm_le {f : ℂ → ℂ} {c z : ℂ} {R M δ : ℝ} (hM : 0 < M)
    (hδ : 0 < δ) (hf : DifferentiableOn ℂ f (ball c R)) (hne : ∀ w ∈ ball c R, f w ≠ 0)
    (hb : ∀ w ∈ ball c R, ‖f w‖ ≤ Real.exp M * ‖f c‖) (hz : ‖z - c‖ ≤ R - δ) :
    ‖logDeriv f z‖ ≤ 8 * M * R / δ ^ 2 := by
  have hR : 0 < R := by linarith [norm_nonneg (z - c)]
  have hcm : c ∈ ball c R := mem_ball_self hR
  have hld : DifferentiableOn ℂ (logDeriv f) (ball c R) :=
    (hf.deriv isOpen_ball).div hf hne
  obtain ⟨g, hg0, hg⟩ := hld.isExactOn_ball.with_val_at c 0
  have hgd : DifferentiableOn ℂ g (ball c R) := fun w hw =>
    (hg w hw).differentiableAt.differentiableWithinAt
  have hfg (w : ℂ) (hw : w ∈ ball c R) : f w = f c * exp (g w) := by
    have hd (u : ℂ) (hu : u ∈ ball c R) : HasDerivAt (fun u => f u * exp (-g u)) 0 u := by
      have h1 := (hf.differentiableAt (isOpen_ball.mem_nhds hu)).hasDerivAt.mul (hg u hu).neg.cexp
      convert h1 using 1
      rw [logDeriv_apply]
      field_simp [hne u hu]
      ring
    have hconst := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball c R).isPreconnected
      (fun u hu => (hd u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => (hd u hu).deriv) hw hcm
    simp only [hg0, neg_zero, exp_zero, mul_one] at hconst
    rw [← hconst, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
  have hre (w : ℂ) (hw : w ∈ ball c R) : (g w).re ≤ M := by
    have h1 := hb w hw
    have hfc : 0 < ‖f c‖ := norm_pos_iff.mpr (hne c hcm)
    rw [hfg w hw, norm_mul, norm_exp, mul_comm] at h1
    exact Real.exp_le_exp.mp (le_of_mul_le_mul_right h1 hfc)
  have hbc (w : ℂ) (hw : ‖w - c‖ ≤ R - δ / 2) : ‖g w‖ ≤ 4 * M * R / δ := by
    have hw' : w - c ∈ ball (0 : ℂ) R := by rw [mem_ball_zero_iff]; linarith
    have hmaps : MapsTo (fun u => c + u) (ball 0 R) (ball c R) := fun u hu => by
      rw [mem_ball_iff_norm, add_sub_cancel_left]; exact mem_ball_zero_iff.mp hu
    have h := borelCaratheodory_zero (f := fun u => g (c + u)) hM
      (hgd.comp (by fun_prop) hmaps) (fun u hu => hre _ (hmaps hu)) hR hw' (by simpa using hg0)
    simp only [add_sub_cancel] at h
    refine h.trans ?_
    rw [div_le_div_iff₀ (by linarith) hδ]
    nlinarith [mul_nonneg hM.le (sub_nonneg.mpr hw), mul_nonneg hM.le (norm_nonneg (w - c)),
      mul_pos hM hδ, mul_pos hM hR, mul_nonneg (mul_nonneg hM.le hδ.le) (sub_nonneg.mpr hw),
      mul_nonneg (mul_nonneg hM.le hR.le) (sub_nonneg.mpr hw)]
  have hsub : closedBall z (δ / 2) ⊆ ball c R := fun w hw => by
    rw [mem_closedBall_iff_norm] at hw
    rw [mem_ball_iff_norm]
    linarith [norm_sub_le_norm_sub_add_norm_sub w z c]
  have hzm : z ∈ ball c R := hsub (mem_closedBall_self (by positivity))
  rw [← (hg z hzm).deriv]
  have h := norm_deriv_le_of_forall_mem_sphere_norm_le (C := 4 * M * R / δ) (half_pos hδ)
    (hgd.diffContOnCl_ball hsub) fun w hw => hbc w ?_
  · refine h.trans (le_of_eq ?_)
    field_simp
    ring
  · rw [mem_sphere_iff_norm] at hw
    linarith [norm_sub_le_norm_sub_add_norm_sub w z c]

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
    calc ‖poleFreeLFunction χ w‖ ≤ 6 * N * (‖w‖ + 1) ^ 2 := by
        apply norm_poleFreeLFunction_le_of_re χ (by linarith) (by linarith)
        nlinarith [mul_le_mul_of_nonneg_right hw1.le (by positivity : 0 ≤ (6 : ℝ) * N)]
      _ ≤ 6 * N * (3 * T) ^ 2 := by gcongr
      _ = 108 * N * T ^ 2 * (1 / 2) := by ring
      _ ≤ Real.exp 5 * N * T ^ 2 * ‖poleFreeLFunction χ c‖ := by gcongr
      _ = _ := by rw [hlog]
  · have : s - c = ((s.re - 2 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [c]
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith

end TruthMines.Core.NumberTheory.Analytic
