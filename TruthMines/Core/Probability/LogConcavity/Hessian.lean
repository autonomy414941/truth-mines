module

public import TruthMines.Core.Probability.LogConcavity.Coercivity
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Brascamp–Lieb with an actual Hessian lower bound

The pointwise lower bound on the twice differentiable potential is
converted to strong convexity by restricting to every straight line.
This is the constant-curvature case of the Brascamp–Lieb variance
inequality; it does not replace the pointwise Hessian by an assumed
variance inequality.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped ProbabilityTheory NNReal Topology

noncomputable section

namespace TruthMines.Core.Probability.LogConcavity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A pointwise lower bound on the genuine second Fréchet derivative
implies Mathlib's strong convexity inequality. -/
theorem strongConvexOn_of_hessian_lower {V : E → ℝ} {ρ : ℝ} (hV : ContDiff ℝ 2 V)
    (hH : ∀ x v : E, ρ * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ V) x v v) :
    StrongConvexOn univ ρ V := by
  have hD : Differentiable ℝ V := hV.differentiable (by norm_num)
  have hD₂ : Differentiable ℝ (fderiv ℝ V) := by
    have hc : ContDiff ℝ (1 + 1) V := hV
    exact (contDiff_succ_iff_fderiv.mp hc).2.2.differentiable (by norm_num)
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy a b ha hb hab
  let u := y - x
  let L (t : ℝ) := x + t • u
  let F (t : ℝ) := V (L t) - ρ / 2 * ‖u‖ ^ 2 * t ^ 2
  have hLd (t : ℝ) : HasDerivAt L u t := by
    simpa only [L, one_smul, id_eq] using ((hasDerivAt_id t).smul_const u).const_add x
  have hF₁ (t : ℝ) : HasDerivAt F (fderiv ℝ V (L t) u - ρ * ‖u‖ ^ 2 * t) t := by
    have h₁ := HasFDerivAt.comp_hasDerivAt t (hD (L t)).hasFDerivAt (hLd t)
    have h₂ := (hasDerivAt_pow 2 t).const_mul (ρ / 2 * ‖u‖ ^ 2)
    have h := h₁.sub h₂
    convert h using 1
    · funext s; rfl
    · norm_num; ring
  have hderiv : deriv F = fun t ↦ fderiv ℝ V (L t) u - ρ * ‖u‖ ^ 2 * t :=
    funext fun t ↦ (hF₁ t).deriv
  have hF₂ (t : ℝ) :
      HasDerivAt (deriv F) (fderiv ℝ (fderiv ℝ V) (L t) u u - ρ * ‖u‖ ^ 2) t := by
    have h₁ := HasFDerivAt.comp_hasDerivAt t (hD₂ (L t)).hasFDerivAt (hLd t)
    have h₂ := h₁.clm_apply (hasDerivAt_const t u)
    have h₃ := (hasDerivAt_id t).const_mul (ρ * ‖u‖ ^ 2)
    rw [hderiv]
    have hd := h₂.sub h₃
    simp only [map_zero, add_zero, mul_one] at hd
    exact hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hc : ConvexOn ℝ univ F :=
    convexOn_univ_of_deriv2_nonneg (fun t ↦ (hF₁ t).differentiableAt)
      (fun t ↦ (hF₂ t).differentiableAt)
      (fun t ↦ by change 0 ≤ deriv (deriv F) t; rw [(hF₂ t).deriv]; exact sub_nonneg.mpr (hH (L t) u))
  obtain ⟨_, hcv⟩ := hc
  have h := hcv (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ)) ha hb hab
  simp only [smul_eq_mul] at h
  have hL0 : L 0 = x := by simp [L]
  have hL1 : L 1 = y := by simp [L, u, one_smul]
  have hLb : L b = a • x + b • y := by
    have ha' : a = 1 - b := by linarith
    rw [ha']
    dsimp [L, u]
    module
  dsimp [F] at h
  simp only [mul_zero, zero_add, mul_one, zero_pow (by norm_num : (2 : ℕ) ≠ 0), one_pow, sub_zero] at h
  rw [hL0, hL1, hLb] at h
  have hnorm : ‖u‖ = ‖x - y‖ := norm_sub_rev _ _
  rw [hnorm] at h
  simp only [smul_eq_mul]
  have he : ρ / 2 * ‖x - y‖ ^ 2 * b ^ 2 - b * (ρ / 2 * ‖x - y‖ ^ 2) =
      - (a * b * (ρ / 2 * ‖x - y‖ ^ 2)) := by
    rw [show a = 1 - b by linarith]; ring
  linarith only [h, he]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Constant-curvature Brascamp–Lieb, directly from an operator Hessian
lower bound. No PDE solvability or exponential-moment premise is used. -/
theorem brascampLieb_uniform {V f : E → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hV : ContDiff ℝ 2 V)
    (hH : ∀ x v : E, ρ * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ V) x v v)
    (hf : ContDiff ℝ 2 f) {K M : ℝ≥0}
    (hK : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ K) (hM : ∀ x, ‖fderiv ℝ f x‖ ≤ M)
    [IsProbabilityMeasure (expPotentialMeasure V)] :
    Var[f; expPotentialMeasure V] ≤ (∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂expPotentialMeasure V) / ρ := by
  have hD₂ : Differentiable ℝ (fderiv ℝ f) := by
    have hc : ContDiff ℝ (1 + 1) f := hf
    exact (contDiff_succ_iff_fderiv.mp hc).2.2.differentiable (by norm_num)
  have hLip : LipschitzWith K (fderiv ℝ f) := by
    apply lipschitzWith_of_nnnorm_fderiv_le hD₂
    intro x
    exact hK x
  exact strongLogConcave_poincare hρ hV.continuous (strongConvexOn_of_hessian_lower hV hH)
    (hV.differentiable (by norm_num) 0) (hf.differentiable (by norm_num)) hLip hM

end TruthMines.Core.Probability.LogConcavity
