module

public import TruthMines.Results.TwistDivisors.Weights
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Horizontal monotonicity without a global choice of argument -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistDivisors.Arch

open TruthMines.Results.HybridDensity
open Complex Filter Set Topology
open scoped ComplexConjugate

lemma modulus_deriv {f : ℂ → ℂ} {x t : ℝ} (hd : DifferentiableAt ℂ f (pt x t))
    (hn : f (pt x t) ≠ 0) :
    HasDerivAt (fun y => Real.log ‖f (pt y t)‖) (logDeriv f (pt x t)).re x := by
  let a := f (pt x t)
  let g (z : ℂ) := f (z + t * I) / a
  have h₀ : a ≠ 0 := hn
  have he : g x = 1 := div_self h₀
  have h₁ : HasDerivAt g (logDeriv f (pt x t)) (x : ℂ) := by
    have hh := (hd.hasDerivAt.comp_of_eq (x:ℂ) ((hasDerivAt_id' (x:ℂ)).add_const (t*I))
      (show (x:ℂ) + t * I = pt x t from rfl)).div_const a
    simpa only [g, a, logDeriv_apply, mul_one, Function.comp_def] using hh
  have h₂ := h₁.clog (by rw [he]; exact one_mem_slitPlane)
  rw [he, div_one] at h₂
  apply (h₂.real_of_complex.add_const (Real.log ‖a‖)).congr_of_eventuallyEq
  have hc : ContinuousAt (fun y => f (pt y t)) x :=
    hd.continuousAt.comp (f := fun y : ℝ => pt y t) (by unfold pt; fun_prop)
  filter_upwards [hc.eventually_ne hn] with y hy
  unfold pt at hy
  simp only [g, log_re, norm_div, Real.log_div (norm_ne_zero_iff.mpr hy)
    (norm_ne_zero_iff.mpr h₀), sub_add_cancel, pt]

lemma horizontal {f : ℂ → ℂ} {a x t B : ℝ} (hx : 0 ≤ x) (ha : x ≤ a)
    (hf : ∀ y : ℝ, |y| ≤ a → DifferentiableAt ℂ f (pt y t) ∧ f (pt y t) ≠ 0)
    (hl : ∀ y : ℝ, |y| ≤ a → B ≤ (logDeriv f (pt y t)).re) :
    ‖f (pt (-x) t)‖ ≤ Real.exp (-(2*x) * B) * ‖f (pt x t)‖ := by
  let g (y : ℝ) := Real.log ‖f (pt y t)‖
  have hd (y : ℝ) (hy : y ∈ Icc (-a) a) : HasDerivAt g (logDeriv f (pt y t)).re y :=
    modulus_deriv (hf y (abs_le.mpr hy)).1 (hf y (abs_le.mpr hy)).2
  have hg : DifferentiableOn ℝ g (Icc (-a) a) :=
    fun y hy => (hd y hy).differentiableAt.differentiableWithinAt
  have hp : x ∈ Icc (-a) a := ⟨by linarith, ha⟩
  have hm : -x ∈ Icc (-a) a := ⟨by linarith, by linarith⟩
  have e := (convex_Icc (-a) a).mul_sub_le_image_sub_of_le_deriv hg.continuousOn
    (hg.mono interior_subset) (C := B) (fun y hy => by
      rw [(hd y (interior_subset hy)).deriv]
      exact hl y (abs_le.mpr (show y ∈ Icc (-a) a from interior_subset hy))) _ hm _ hp (by linarith)
  have h₀ := Real.exp_le_exp.mpr (show g (-x) ≤ -(2*x) * B + g x by linarith)
  dsimp only [g] at h₀
  rw [Real.exp_add, Real.exp_log (norm_pos_iff.mpr (hf _ (abs_le.mpr hm)).2),
    Real.exp_log (norm_pos_iff.mpr (hf _ (abs_le.mpr hp)).2)] at h₀
  exact h₀

end TruthMines.Results.TwistDivisors.Arch
