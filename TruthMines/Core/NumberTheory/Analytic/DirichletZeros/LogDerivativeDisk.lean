module

public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Liouville

/-! # A quantitative Borel–Carathéodory bound for zero-free factors -/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic

open Complex Metric Set Topology

/-! ## Borel–Carathéodory -/

/-- If `f` has no zero in a disc and `|f| ≤ eᴹ |f(centre)|` there, then `f' / f` is `O(M R / δ²)` at
distance `δ` from the boundary. -/
theorem norm_logDeriv_le_of_norm_le {f : ℂ → ℂ} {c z : ℂ} {R M δ : ℝ} (hM : 0 < M)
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

end TruthMines.Core.NumberTheory.Analytic
