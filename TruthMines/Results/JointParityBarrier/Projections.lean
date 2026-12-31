module
public import TruthMines.Results.JointParityBarrier.Ray
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Conditional YES states and two bounded vectors for the signed score. -/

open scoped Matrix InnerProductSpace
open Finset

namespace TruthMines.Results.JointParityBarrier
noncomputable section

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
local notation "EndE" => E →L[ℂ] E
attribute [local instance] InnerProductSpace.complexToReal


omit [CompleteSpace E] in
public theorem commute_at {P Q : EndE} (h : Commute P Q) (u : E) : P (Q u) = Q (P u) :=
  DFunLike.congr_fun h.eq u

public theorem projection.fix {P : EndE} (h : projection P) (u : E) : P (P u) = P u :=
  DFunLike.congr_fun h.2 u

public theorem projection.bound {P : EndE} (h : projection P) (u : E) : ‖P u‖ ≤ ‖u‖ := by
  rcases (norm_nonneg (P u)).eq_or_lt with hz|hp
  · rw [← hz]
    exact norm_nonneg _
  apply le_of_mul_le_mul_right _ hp
  rw [← sq, ← real_inner_self_eq_norm_sq, move h.1, h.fix]
  exact real_inner_le_norm u _

public theorem projection.conditional {P Q A : EndE} (hp : projection P) (hq : projection Q)
    (hpq : Commute P Q) (hpa : Commute P A) (hqa : Commute Q A) (u : E) :
    (⟪P u, A (Q u)⟫_ℂ).re = ray A (P (Q u)) := by
  rw [ray_real, commute_at hpq u, move hq.1, commute_at hqa, hq.fix,
    ← commute_at hpq, ← commute_at hpa, ← move hp.1, hp.fix,
    real_inner_eq_re_inner ℂ]
  rfl

public theorem projection.reject {P Q A : EndE} (hp : projection P) (hq : projection Q)
    (ha : ∀ x, ‖A x‖ ≤ ‖x‖) {u : E} (hu : ‖u‖ = 1) :
    (⟪P u, A (Q u)⟫_ℂ).re ≤ 1 := by
  have h := real_inner_le_norm (P u) (A (Q u))
  rw [real_inner_eq_re_inner ℂ, RCLike.re_eq_complex_re] at h
  exact h.trans ((mul_le_of_le_one_left (norm_nonneg _) ((hp.bound u).trans hu.le)).trans
    ((ha _).trans ((hq.bound u).trans hu.le)))

end
end TruthMines.Results.JointParityBarrier
