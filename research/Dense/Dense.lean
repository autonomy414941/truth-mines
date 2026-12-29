import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Scalar inequalities in Characters.md and Improvement.md.
The variables in the rate comparison are real. No analytic or geometric
statement is assumed or concluded here.
-/
namespace DenseCritical

/-- Pairing with a signed multiple of the equation. -/
theorem signed (s h k : ℝ) :
    -s*(h+k)^2+2*(h+k)*h =
    (2-s)*h^2+2*(1-s)*h*k-s*k^2 := by ring

theorem choice (a : ℝ) :
    ∃ s : ℝ, 1/2 ≤ s ∧ s ≤ 3/2 ∧ 2*(1-s)*a = |a| := by
  by_cases h : 0 ≤ a
  · refine ⟨1/2, le_rfl, by norm_num, ?_⟩
    rw [abs_of_nonneg h]
    ring
  · refine ⟨3/2, by norm_num, le_rfl, ?_⟩
    rw [abs_of_neg (lt_of_not_ge h)]
    ring

/-- Completing the square at fixed radius rho. -/
theorem linear_loss {ρ β : ℝ} (r : 0 < ρ) (b : 0 < β) (k c : ℝ) :
    c*k ≤ β*ρ*k^2/2+c^2/(2*β*ρ) := by
  field_simp
  linarith only [sq_nonneg (β*ρ*k-c)]

/-- Uncapped mode correction to the slope. -/
theorem slope {l J d t : ℝ} (hl : J ≤ l) (hj : 0 < J)
    (ht : 0 ≤ t) (hd : 2*(l+J)*d = (l+J)^2 + t) :
    J*l+t/2 ≤ 2*l*d-l^2 := by
  apply le_of_mul_le_mul_right _ (show 0 < l+J by linarith)
  linarith only [congrArg (fun x : ℝ => x*l) hd, mul_nonneg (sub_nonneg.mpr hl) ht]

/-- Comparing squared positive rates gives the strict gain. -/
theorem bootstrap {A a P μ : ℝ} (hA : 0 < A) (ha : A ≤ a)
    (hp : 4*P ≤ A^2) (hr : μ^2 = (5*a/4)^2+P) :
    2*μ < 3*a ∧ 6*a/5 < 5*a/4 := by
  have ap : 0 < a := by linarith
  have gap : 0 ≤ (a-A)*(a+A) :=
    mul_nonneg (by linarith) (by linarith)
  constructor
  · by_contra! h
    have hn : 0 ≤ (2*μ-3*a)*(2*μ+3*a) :=
      mul_nonneg (by linarith) (by linarith)
    linarith only [hn, hr, hp, gap, sq_pos_of_pos ap]
  · linarith

/-- The upper exponent on the source exceeds the lower one by at most A/4. -/
theorem spare {A t P μ : ℝ} (hA : 0 < A) (ht : A ≤ t)
    (hp : 4*P ≤ A^2) (hr : μ^2 = t^2+P) :
    2*(μ-t) ≤ A/4 := by
  by_contra! h
  have hn : 0 < (8*μ-8*t-A)*(8*μ+8*t+A) :=
    mul_pos (by linarith) (by linarith)
  linarith only [hn, hr, hp, mul_nonneg hA.le (sub_nonneg.mpr ht), sq_pos_of_pos hA]

end DenseCritical
