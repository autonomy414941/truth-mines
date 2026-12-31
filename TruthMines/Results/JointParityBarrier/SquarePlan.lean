module
public import TruthMines.Results.JointParityBarrier.Phase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Reordering two products and paying for the crossing sign with the shorter support. -/

open scoped Matrix InnerProductSpace
open Finset

namespace TruthMines.Results.JointParityBarrier
noncomputable section

variable {n k : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {I σ : Type} [Fintype I] [Fintype σ] [DecidableEq σ]
local notation "EndE" => E →L[ℂ] E

@[expose] public def Plan.square (D : Plan n E I σ) :
    Plan n E (I × I × (σ → Fin 3)) σ where
  L p s := feature false (D.left p.2.1 s) p.2.2 • (D.L p.1 s * D.L p.2.1 s)
  R p t := feature true (D.right p.1 t) p.2.2 • (D.R p.1 t * D.R p.2.1 t)
  left p s := symmDiff (D.left p.1 s) (D.left p.2.1 s)
  right p t := symmDiff (D.right p.1 t) (D.right p.2.1 t)

variable {D : Plan n E I σ} {c : ℝ}

public theorem Plan.Valid.square_eval (h : D.Valid k c) (s t : Label n) :
    D.square.eval s t = D.eval s t * D.eval s t := by
  rw [Plan.eval, Plan.eval, Fintype.sum_prod_type, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [Plan.square, smul_mul_assoc]
  simp only [mul_smul_comm, smul_smul, ← sum_smul, feature_pair]
  rw [mul_assoc (D.L i s) (D.R i t), ← mul_assoc (D.R i t), h.swap i j s t,
    smul_mul_assoc, mul_smul_comm]
  simp only [mul_assoc]

private theorem move_two (h : D.Valid k c) (i j l : I) (s t : Label n) :
    D.R i t * (D.L j s * D.L l s) =
      phase (symmDiff (D.left j s) (D.left l s)) (D.right i t) •
        (D.L j s * D.L l s * D.R i t) := by
  rw [← mul_assoc, h.swap, smul_mul_assoc, mul_assoc, h.swap,
    mul_smul_comm, smul_smul, phase_join, mul_assoc]

public theorem Plan.Valid.square_swap (h : D.Valid k c)
    (i j : I × I × (σ → Fin 3)) (s t : Label n) :
    D.square.R i t * D.square.L j s =
      phase (D.square.left j s) (D.square.right i t) •
        (D.square.L j s * D.square.R i t) := by
  simp only [Plan.square, smul_mul_assoc, mul_smul_comm, smul_smul, phase_merge]
  rw [mul_assoc (D.R i.1 t), move_two h, mul_smul_comm,
    ← mul_assoc (D.R i.1 t), move_two h, smul_mul_assoc, smul_smul, smul_smul,
    mul_assoc (D.L j.1 s * D.L j.2.1 s)]
  congr 1
  ring

end
end TruthMines.Results.JointParityBarrier
