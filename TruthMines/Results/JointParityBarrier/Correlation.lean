module
public import TruthMines.Results.JointParityBarrier.SectorApprox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Correlations of Hermitian contractions with reference observables remain Hermitian contractions. -/

open scoped Matrix InnerProductSpace
open Finset

namespace TruthMines.Results.JointParityBarrier
noncomputable section

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
local notation "EndE" => E →L[ℂ] E
attribute [local instance] InnerProductSpace.complexToReal


variable {P A : Label n → E →L[ℂ] E}

public theorem correlation_self (hp : ∀ s, reflection (P s)) (ha : ∀ s, star (A s) = A s)
    (hc : ∀ s, Commute (P s) (A s)) :
    star (correlation P A) = correlation P A := by
  rw [correlation, average, star_smul, star_trivial, star_sum]
  congr 1
  refine sum_congr rfl fun s _ => ?_
  rw [star_mul, ha, (hp s).1, (hc s).eq]

public theorem correlation_contract (hp : ∀ s, reflection (P s))
    (ha : ∀ s x, ‖A s x‖ ≤ ‖x‖) (x : E) : ‖correlation P A x‖ ≤ ‖x‖ := by
  have h (s : Label n) : ‖(P s * A s) x - 0‖ ≤ ‖x‖ := by
    rw [sub_zero, mul_apply_eq_comp, (hp s).iso]
    exact ha s x
  rw [correlation_apply]
  simpa only [sub_zero] using average_error _ _ h

omit [CompleteSpace E] in
public theorem correlation_ray (P A : Label n → E →L[ℂ] E) (x : E) :
    (∑ s, ray (P s * A s) x) = (2:ℝ)^n * ⟪x,correlation P A x⟫_ℝ := by
  rw [correlation_apply, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  simp only [ray_real, inner_sum]

omit [CompleteSpace E] in
public theorem off_diagonal {C D : EndE} {e : ℝ}
    (h : ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ⟪C x,D y⟫_ℝ ≤ e) (x y : E) :
    ⟪C x, D y⟫_ℝ ≤ e * ‖x‖ * ‖y‖ := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  have hp := norm_pos_iff.mpr hx
  have hq := norm_pos_iff.mpr hy
  have h₁ := h (‖x‖⁻¹ • x) (‖y‖⁻¹ • y)
    (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_cancel₀ hp.ne'])
    (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_cancel₀ hq.ne'])
  rw [ContinuousLinearMap.map_smul_of_tower, ContinuousLinearMap.map_smul_of_tower,
    real_inner_smul_left, real_inner_smul_right, inv_mul_le_iff₀ hp, inv_mul_le_iff₀ hq] at h₁
  exact h₁.trans_eq (by ring)

end
end TruthMines.Results.JointParityBarrier
