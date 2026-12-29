import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The differential inequality common to Estimate.md and Cylinder.md.
Take G here equal to 1 + G in those files, and D equal to the
two-thirds power of the increasing angular or time derivative loss.
The reduction from the wave equation is a paper argument.
-/

open Set Filter

namespace LogarithmicContinuation
noncomputable section

structure Rate (R c : ℝ) (G D : ℝ → ℝ) : Prop where
  radius : 0 < R
  positive : 0 < c
  cost : ∀ x, R ≤ x → 0 ≤ G x
  loss : ∀ x, R ≤ x → 1 ≤ D x
  inc : MonotoneOn G (Ici R)
  incLoss : MonotoneOn D (Ici R)
  smooth : ∀ x, R ≤ x → DifferentiableAt ℝ G x
  width : ∀ x, R ≤ x → c ≤ deriv G x * (1 + D x ^ 3 * (G x / x)^2)

def margin (c : ℝ) : ℝ := min 1 (c/10)

theorem margin_pos {c : ℝ} (hc : 0 < c) : 0 < margin c :=
  lt_min one_pos (by positivity)

theorem gain {d z c : ℝ} (hd : 1 ≤ d) (hz : 0 ≤ z)
    (h : c ≤ 2*z*(1 + d^3 * (2*z)^2)) :
    margin c ≤ d*z := by
  by_cases h₁ : 1 ≤ d*z
  · exact (min_le_left _ _).trans h₁
  have h₂ := le_mul_of_one_le_left hz hd
  have h₃ := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (hz.trans h₂) (le_of_not_ge h₁) 2) (hz.trans h₂)
  refine (min_le_right 1 (c/10)).trans ?_
  linarith only [h, h₂, h₃]

variable {R c : ℝ} {G D : ℝ → ℝ}

/-- The cost is bounded below on every sufficiently large scale. -/
theorem Rate.lower (h : Rate R c G D) {t : ℝ} (ht : 2*R ≤ t) :
    margin c ≤ D t * (G t / t) := by
  have hr := h.radius
  have ht₀ : 0 < t := by linarith
  have ht₁ : R ≤ t := by linarith
  have ht₂ : R ≤ t/2 := by linarith
  have hu : t/2 < t := by linarith
  obtain ⟨x,hx,he⟩ := exists_deriv_eq_slope G hu
    (fun y hy => (h.smooth y (ht₂.trans hy.1)).continuousAt.continuousWithinAt)
    (fun y hy => (h.smooth y (ht₂.trans hy.1.le)).differentiableWithinAt)
  have hx₁ := ht₂.trans hx.1.le
  have hx₀ := hr.trans_le hx₁
  have hx₂ := hx.2.le
  have hg := h.inc (mem_Ici.mpr hx₁) (mem_Ici.mpr ht₁) hx₂
  have hd := h.incLoss (mem_Ici.mpr hx₁) (mem_Ici.mpr ht₁) hx₂
  have hg₀ := h.cost x hx₁
  have hd₀ : 0 ≤ D x := le_trans zero_le_one (h.loss x hx₁)
  have hz := div_nonneg (h.cost t ht₁) ht₀.le
  have hquot : G x / x ≤ 2 * (G t / t) := by
    apply (div_le_iff₀ hx₀).mpr
    calc
      G x ≤ G t := hg
      _ = 2 * (G t / t) * (t/2) := by field_simp
      _ ≤ 2 * (G t / t) * x := mul_le_mul_of_nonneg_left hx.1.le (by positivity)
  have hder : deriv G x ≤ 2 * (G t / t) := by
    rw [he]
    apply (div_le_iff₀ (sub_pos.mpr hu)).mpr
    calc
      G t - G (t/2) ≤ G t := sub_le_self _ (h.cost _ ht₂)
      _ = 2 * (G t / t) * (t-t/2) := by rw [show t-t/2=t/2 by ring]; field_simp
  apply gain (h.loss t ht₁) hz
  refine (h.width x hx₁).trans (mul_le_mul hder ?_ (by positivity) (by positivity))
  exact add_le_add le_rfl (mul_le_mul (pow_le_pow_left₀ hd₀ hd 3)
    (pow_le_pow_left₀ (div_nonneg hg₀ hx₀.le) hquot 2)
    (sq_nonneg _) (pow_nonneg (hd₀.trans hd) 3))

/-- Comparison with a primitive of 1/(t D(t)) using the mean value theorem. -/
theorem Rate.growth (h : Rate R c G D) {Q P : ℝ → ℝ}
    (hQ : ∀ x, 2*R ≤ x → HasDerivAt Q (G x / x^2) x)
    (hP : ∀ x, 2*R ≤ x → HasDerivAt P (1 / (x * D x)) x)
    {t : ℝ} (ht : 2*R < t) :
    margin c * (P t - P (2*R)) ≤ Q t - Q (2*R) := by
  let v := fun x => Q x - margin c * P x
  let v' := fun x => G x / x^2 - margin c * (1 / (x * D x))
  have hv : ∀ x, 2*R ≤ x → HasDerivAt v (v' x) x :=
    fun x hx => (hQ x hx).fun_sub ((hP x hx).const_mul _)
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope v v' ht
    (fun y hy => (hv y hy.1).continuousAt.continuousWithinAt)
    (fun y hy => hv y hy.1.le)
  have hr := h.radius
  have hx₀ : 0 < x := by linarith [hx.1]
  have hd₀ : 0 < D x := zero_lt_one.trans_le (h.loss x (by linarith [hx.1]))
  have hn : 0 ≤ v' x := by
    apply sub_nonneg.mpr
    calc
      margin c * (1 / (x * D x)) ≤ D x * (G x / x) * (1 / (x * D x)) :=
        mul_le_mul_of_nonneg_right (h.lower hx.1.le) (by positivity)
      _ = G x / x^2 := by field_simp
  rw [he] at hn
  have hv₀ := (le_div_iff₀ (sub_pos.mpr ht)).mp hn
  unfold v at hv₀
  linarith

/-- The single logarithm yields an unbounded primitive even at the endpoint. -/
theorem endpoint {Q : ℝ → ℝ} (h : Rate R c G Real.log)
    (hQ : ∀ x, 2*R ≤ x → HasDerivAt Q (G x / x^2) x) (M : ℝ) :
    ∃ t, 2*R < t ∧ M < Q t := by
  have hr := h.radius
  have hP : ∀ x, 2*R ≤ x →
      HasDerivAt (fun y => Real.log (Real.log y)) (1 / (x * Real.log x)) x := by
    intro x hx
    have hp : 0 < x := by linarith
    have hl : 0 < Real.log x := zero_lt_one.trans_le (h.loss _ (by linarith))
    have hf := (Real.hasDerivAt_log hp.ne').log hl.ne'
    rw [show x⁻¹ / Real.log x = 1 / (x * Real.log x) by field_simp] at hf
    exact hf
  have hk := margin_pos h.positive
  have htend := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  let A := (M-Q (2*R))/margin c + Real.log (Real.log (2*R))
  obtain ⟨t,ht,hu⟩ := ((eventually_gt_atTop (2*R)).and
    (htend.eventually (eventually_gt_atTop A))).exists
  change A < Real.log (Real.log t) at hu
  have hu' := (div_lt_iff₀ hk).mp
    (show (M-Q (2*R))/margin c < Real.log (Real.log t) - Real.log (Real.log (2*R))
      from lt_sub_iff_add_lt.mpr hu)
  refine ⟨t,ht,?_⟩
  linarith [h.growth hQ hP ht]

end
end LogarithmicContinuation

#print axioms LogarithmicContinuation.Rate.lower
#print axioms LogarithmicContinuation.Rate.growth
#print axioms LogarithmicContinuation.endpoint
