module
public import TruthMines.Results.JointParityBarrier.Phase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Adding a scalar and duplicating a test preserve its crossing supports. -/

open scoped Matrix InnerProductSpace
open Finset

namespace TruthMines.Results.JointParityBarrier
noncomputable section

variable {n k : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {I σ : Type} [Fintype I] [Fintype σ] [DecidableEq σ]
local notation "EndE" => E →L[ℂ] E

@[expose] public def Plan.affine (D : Plan n E I σ) (a r : ℝ) :
    Plan n E (Option I) σ where
  L p s := p.elim 1 (fun i => D.L i s)
  R p t := p.elim (a • (1 : EndE)) (fun i => r • D.R i t)
  left p s := p.elim ∅ (fun i => D.left i s)
  right p t := p.elim ∅ (fun i => D.right i t)

@[expose] public def Plan.twice (D : Plan n E I σ) :
    Plan n E (Bool × I) σ where
  L p := D.L p.2
  R p := D.R p.2
  left p := D.left p.2
  right p := D.right p.2

variable {D : Plan n E I σ} {c : ℝ}

omit [CompleteSpace E] [Fintype σ] [DecidableEq σ] in
public theorem Plan.affine_eval (D : Plan n E I σ) (a r : ℝ) (s t : Label n) :
    (D.affine a r).eval s t = a • (1 : EndE) + r • D.eval s t := by
  simp only [Plan.eval, Fintype.sum_option, Plan.affine, Option.elim, one_mul,
    mul_smul_comm, smul_sum]

public theorem Plan.Valid.affine (h : D.Valid k c) {a r : ℝ} (ha : a^2 ≤ 1) (hr : r^2 ≤ 1) :
    (D.affine a r).Valid k (c + 1) where
  lsize i s := by cases i with
    | none => simp [Plan.affine]
    | some i => exact h.lsize i s
  rsize i t := by cases i with
    | none => simp [Plan.affine]
    | some i => exact h.rsize i t
  swap i j s t := by
    cases i <;> cases j <;>
      simp [Plan.affine, phase_empty, show ∀ S : Finset σ, phase S ∅ = 1 from
        fun S => (phase_comm S ∅).trans (phase_empty S), h.swap, smul_smul, mul_comm]
  row s x := by
    simp only [Fintype.sum_option, Plan.affine, Option.elim, star_one, one_apply_eq_self]
    linarith only [h.row s x]
  col t y := by
    simp only [Fintype.sum_option, Plan.affine, Option.elim, smul_apply,
      one_apply_eq_self, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← mul_sum]
    have ha' := mul_le_of_le_one_left (sq_nonneg ‖y‖) ha
    have hr' := mul_le_of_le_one_left
      (show 0 ≤ ∑ i, ‖D.R i t y‖^2 by positivity) hr
    linarith only [ha', hr', h.col t y]

omit [CompleteSpace E] [Fintype σ] [DecidableEq σ] in
public theorem Plan.twice_eval (D : Plan n E I σ) (s t : Label n) :
    D.twice.eval s t = (2 : ℝ) • D.eval s t := by
  simp only [Plan.eval, Plan.twice, Fintype.sum_prod_type, Fintype.sum_bool, two_smul]

public theorem Plan.Valid.twice (h : D.Valid k c) : D.twice.Valid k (2*c) where
  lsize _ s := h.lsize _ s
  rsize _ t := h.rsize _ t
  swap _ _ s t := h.swap _ _ s t
  row s x := by
    simp only [Fintype.sum_prod_type, Plan.twice, Fintype.sum_bool]
    linarith only [h.row s x]
  col t y := by
    simp only [Fintype.sum_prod_type, Plan.twice, Fintype.sum_bool]
    linarith only [h.col t y]

end
end TruthMines.Results.JointParityBarrier
