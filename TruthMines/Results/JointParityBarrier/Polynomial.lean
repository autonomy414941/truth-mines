module
public import TruthMines.Results.JointParityBarrier.Statement.Overlap
public import TruthMines.Results.JointParityBarrier.Shift
public import TruthMines.Results.JointParityBarrier.SquareCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Shift the spectrum at b and double the degree in each round. -/

open scoped Matrix InnerProductSpace
open Finset

namespace TruthMines.Results.JointParityBarrier
noncomputable section

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
local notation "EndE" => E →L[ℂ] E

public theorem budget_pos (k : ℕ) {c : ℝ} (hc : 0 ≤ c) (j : ℕ) :
    0 < budget k c j := by
  cases j <;> rw [budget] <;> positivity

public theorem presented.test_bound {H : Label n → Label n → E →L[ℂ] E}
    {k : ℕ} {c b : ℝ} (h : presented H k c) (hc : 0 ≤ c) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (j : ℕ) : presented (fun s t => test (H s t) b j) (2^j*k) (budget k c j) := by
  induction j with
  | zero =>
    obtain ⟨I, σ, hi, hs, he, D, hD, rfl⟩ := h
    have h₁ := hD.affine (a := 1) (r := -1) (by norm_num) (by norm_num)
    have h₂ := h₁.affine (a := b) (r := 1) (pow_le_one₀ hb hb') (by norm_num)
    rw [pow_zero, one_mul, budget, show c + 2 = c + 1 + 1 by ring]
    refine ⟨_, _, inferInstance, inferInstance, inferInstance, _, h₂, ?_⟩
    funext s t
    simp [Plan.affine_eval, JointParityBarrier.test, sub_eq_add_neg]
  | succ j ih =>
    obtain ⟨I, σ, hi, hs, he, D, hD, heq⟩ := ih
    have h₁ := (hD.square (budget_pos k hc j).le).twice
    have h₂ := h₁.affine (a := -1) (r := 1) (by norm_num) (by norm_num)
    rw [budget, mul_assoc (2:ℝ), pow_succ', mul_assoc]
    refine ⟨_, _, inferInstance, inferInstance, inferInstance, _, h₂, ?_⟩
    funext s t
    simp only [Plan.affine_eval, Plan.twice_eval, hD.square_eval, heq,
      JointParityBarrier.test, neg_smul, one_smul]

end
end TruthMines.Results.JointParityBarrier
