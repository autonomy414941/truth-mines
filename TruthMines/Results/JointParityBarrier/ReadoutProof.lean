module
public import TruthMines.Results.JointParityBarrier.Correlation
public import TruthMines.Results.JointParityBarrier.Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A quantitative simultaneous-readout bound for arbitrary physical observables. -/

open scoped Matrix InnerProductSpace
open Finset

namespace TruthMines.Results.JointParityBarrier
noncomputable section

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
local notation "EndE" => E →L[ℂ] E
attribute [local instance] InnerProductSpace.complexToReal


private theorem test_sum {C D : EndE} {e : ℝ} (he : 0 ≤ e)
    (hc : star C = C) (hd : star D = D) (hc' : ∀ x, ‖C x‖ ≤ ‖x‖) (hd' : ∀ x, ‖D x‖ ≤ ‖x‖)
    (h : ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ⟪C x,D y⟫_ℝ ≤ e) {u : E} (hu : ‖u‖ = 1) :
    (⟪u, C u⟫_ℝ + ⟪u, D u⟫_ℝ)^2 ≤ 1 + 3*e := by
  have upper (x : E) : ⟪u,x⟫_ℝ^2 ≤ ‖x‖^2 := by
    have hv := abs_real_inner_le_norm u x
    rw [hu, one_mul] at hv
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hv 2
  have h₁ := upper (C (C u) + D (D u))
  rw [inner_add_right, ← move hc u (C u), ← move hd u (D u),
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_add_sq_real] at h₁
  have h₂ : (‖C u‖^2 + ‖D u‖^2)^2 ≤ (1+e)*(‖C u‖^2 + ‖D u‖^2) := by
    linarith only [h₁, off_diagonal h (C u) (D u),
      mul_nonneg he (sq_nonneg (‖C u‖ - ‖D u‖)),
      pow_le_pow_left₀ (norm_nonneg _) (hc' (C u)) 2, pow_le_pow_left₀ (norm_nonneg _) (hd' (D u)) 2]
  have h₃ : ‖C u‖^2 + ‖D u‖^2 ≤ 1+e := by
    by_contra! hf
    have hp : 0 < ‖C u‖^2 + ‖D u‖^2 := by linarith only [he,hf]
    linarith only [h₂, mul_lt_mul_of_pos_right hf hp]
  have h₄ := upper (C u + D u)
  rw [inner_add_right, norm_add_sq_real] at h₄
  linarith only [h₃, h₄, h u u hu.le hu.le]

public theorem readout_verified : Claim.readout := by
  intro n k E _ _ _ σ _ _ G P Q A B u c _ hu h hA hB ha hb
  have hr := test_sum (C := correlation P A) (D := correlation Q B)
    (e := 3^k*c^2 / Real.sqrt (2^n)) (by positivity)
    (correlation_self h.first (fun s => (ha s).1) (fun s => h.pa s s))
    (correlation_self h.second (fun t => (hb t).1) (fun t => h.qb t t))
    (correlation_contract h.first (fun s => (ha s).2))
    (correlation_contract h.second (fun t => (hb t).2))
    (fun _ _ hx hy => h.cross (fun s => (ha s).1) hA hB hx hy) hu
  rw [correlation_ray, correlation_ray, ← mul_add, mul_pow]
  exact mul_le_mul_of_nonneg_left hr (sq_nonneg _)

end
end TruthMines.Results.JointParityBarrier
