import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The three-dimensional screen comparison used in Index.md.
The differential inequalities are hypotheses from the Jacobi equation
and null convergence before the first focal point.
-/

open Set

namespace Flight
noncomputable section

/-- The optical trace inequality in a parallel orthonormal screen basis. -/
theorem screen_trace (a b c d e f r : ℝ) (hr : 0 ≤ r) :
    3 * (-(a^2 + b^2 + c^2 + 2*(d^2 + e^2 + f^2)) - r) ≤ -(a + b + c)^2 := by
  linarith only [sq_nonneg (a-b), sq_nonneg (a-c), sq_nonneg (b-c), sq_nonneg d,
    sq_nonneg e, sq_nonneg f, hr]

private theorem compare {t : ℝ} {F : ℝ → ℝ} (ht : 0 ≤ t)
    (h : ∀ x ∈ Icc 0 t, ∃ v : ℝ, HasDerivAt F v x ∧ v ≤ 0) :
    F t ≤ F 0 := by
  rcases ht.eq_or_lt with he|hl
  · exact he ▸ le_rfl
  obtain ⟨x,hx,hs⟩ := exists_deriv_eq_slope F hl
    (fun y hy => (h y hy).choose_spec.1.continuousAt.continuousWithinAt)
    (fun y hy => (h y (Ioo_subset_Icc_self hy)).choose_spec.1.differentiableAt.differentiableWithinAt)
  obtain ⟨v,hv,hv'⟩ := h x (Ioo_subset_Icc_self hx)
  rw [hv.deriv] at hs
  rw [hs] at hv'
  have hm := (div_le_iff₀ (sub_pos.mpr hl)).mp hv'
  linarith

private theorem linear {C x : ℝ} :
    HasDerivAt (fun y : ℝ => 1+C*y) C x := by
  simpa using (((hasDerivAt_id' x).const_mul C).const_add (1:ℝ))

variable {C t : ℝ} {θ J : ℝ → ℝ}

/-- Comparison before the first focal point, also for negative expansion. -/
theorem expansion (hC : 0 ≤ C) (ht : 0 ≤ t) (h₀ : θ 0 ≤ 3*C)
    (hθ : ∀ x ∈ Icc 0 t, ∃ v : ℝ, HasDerivAt θ v x ∧ 3*v ≤ -(θ x)^2) :
    (1+C*t)*θ t ≤ 3*C := by
  let F := fun x => (1+C*x)^2 * θ x - 3*C*(1+C*x)
  have h : F t ≤ F 0 := by
    apply compare ht
    intro x hx
    obtain ⟨v,hv,hs⟩ := hθ x hx
    have hd : HasDerivAt (fun y : ℝ => 1+C*y) C x := linear
    refine ⟨_, ((hd.pow 2).mul hv).fun_sub (hd.const_mul (3*C)), ?_⟩
    have hk := mul_le_mul_of_nonneg_left hs (sq_nonneg (1+C*x))
    norm_num
    linarith only [hk, sq_nonneg ((1+C*x)*θ x - 3*C)]
  have h₁ : F 0 ≤ 0 := by simpa [F] using sub_nonpos.mpr h₀
  apply le_of_mul_le_mul_left _ (show 0 < 1+C*t by positivity)
  unfold F at h h₁
  linarith only [h, h₁]

/-- The screen determinant has at most cubic growth. -/
theorem volume (hC : 0 ≤ C) (ht : 0 ≤ t) (h₀ : θ 0 ≤ 3*C) (hJ₀ : J 0 = 1)
    (hθ : ∀ x ∈ Icc 0 t, ∃ v : ℝ, HasDerivAt θ v x ∧ 3*v ≤ -(θ x)^2)
    (hJ : ∀ x ∈ Icc 0 t, HasDerivAt J (θ x * J x) x ∧ 0 ≤ J x) :
    J t ≤ (1+C*t)^3 := by
  let F := fun x => J x / (1+C*x)^3
  have h : F t ≤ F 0 := by
    apply compare ht
    intro x hx
    have hp := hx.1
    have hd : HasDerivAt (fun y : ℝ => 1+C*y) C x := linear
    have hb : 0 < 1+C*x := by positivity
    have hs := expansion hC hp h₀ (fun y hy => hθ y ⟨hy.1, hy.2.trans hx.2⟩)
    obtain ⟨hj,hj'⟩ := hJ x hx
    refine ⟨_, hj.div (hd.pow 3) (pow_ne_zero _ hb.ne'), ?_⟩
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    have hk := mul_le_mul_of_nonneg_left hs (mul_nonneg hj' (sq_nonneg (1+C*x)))
    norm_num
    linarith only [hk]
  have h₁ : F 0 = 1 := by simp [F,hJ₀]
  rw [h₁] at h
  simpa using (div_le_iff₀ (show 0 < (1+C*t)^3 by positivity)).mp h

end
end Flight
