module
public import TruthMines.Results.JointParityBarrier.Walsh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The signed score of a presented family is bounded by its row and column sums of squares. -/

open scoped Matrix InnerProductSpace
open Finset

namespace TruthMines.Results.JointParityBarrier
noncomputable section

variable {n k : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {I σ : Type} [Fintype I] [Fintype σ] [DecidableEq σ]
local notation "EndE" => E →L[ℂ] E

@[expose] public def score (H : Label n → Label n → E →L[ℂ] E) (X Y : Label n → E) : ℝ :=
  ∑ s, ∑ t, bit s t * (⟪X s, H s t (Y t)⟫_ℂ).re

omit [CompleteSpace E] in
public theorem eval_product (A B : EndE) (x : E) : (A * B) x = A (B x) := rfl

omit [CompleteSpace E] in
private theorem total {A : I → Label n → E →L[ℂ] E} {c : ℝ} {X : Label n → E}
    (h : ∀ s (x : E), ∑ i, ‖A i s x‖^2 ≤ c * ‖x‖^2)
    (hx : ∀ s, ‖X s‖ ≤ 1) (hc : 0 ≤ c) :
    ∑ i, ∑ s, ‖A i s (X s)‖^2 ≤ c * 2^n := by
  rw [sum_comm]
  calc
    _ ≤ ∑ _s : Label n, c := by
      apply sum_le_sum
      intro s _
      exact (h s _).trans (mul_le_of_le_one_right hc (pow_le_one₀ (norm_nonneg _) (hx s)))
    _ = _ := by simp [mul_comm]

public theorem presented.score_le {H : Label n → Label n → E →L[ℂ] E} {c : ℝ}
    (h : presented H k c) (hc : 0 ≤ c)
    {X Y : Label n → E} (hx : ∀ s, ‖X s‖ ≤ 1) (hy : ∀ t, ‖Y t‖ ≤ 1) :
    score H X Y ≤ Real.sqrt (2^n) * (c * 2^n) := by
  obtain ⟨ι, τ, hi, ht, hd, D, hD, rfl⟩ := h
  let := InnerProductSpace.complexToReal (G := E)
  let U := fun i s => star (D.L i s) (X s)
  let V := fun i t => D.R i t (Y t)
  have hleft := total (A := fun i s => star (D.L i s)) hD.row hx hc
  have hright := total (A := D.R) hD.col hy hc
  refine le_trans (le_of_eq ?_) (inner_estimate U V (by positivity) hleft hright)
  rw [sum_comm (s := (univ : Finset ι))]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm (s := (univ : Finset ι))]
  refine sum_congr rfl fun t _ => ?_
  simp only [Plan.eval, _root_.sum_apply, inner_sum, Complex.re_sum,
    mul_sum, U, V, eval_product, real_inner_eq_re_inner ℂ, RCLike.re_eq_complex_re,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

end
end TruthMines.Results.JointParityBarrier
