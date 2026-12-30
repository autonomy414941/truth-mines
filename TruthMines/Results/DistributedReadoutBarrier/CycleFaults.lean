module
public import TruthMines.Results.DistributedReadoutBarrier.CyclePaths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
/-! One corrupted host can spoil two pairs. One row or link can spoil at most one. -/

open scoped Matrix Fin.NatCast
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section
namespace ParityCycle

variable {n d : ℕ} [NeZero n]


private theorem fst_card {α β : Type} [DecidableEq α] (s : Finset (α × β)) :
    (s.image Prod.fst).card ≤ s.card := card_image_le

public theorem damage_bound (d : ℕ) (h : Finset (Fin n)) (r : Finset (Site n))
    (e : Finset (Site n × Bool)) :
    (damaged d h r e).card ≤ 2*h.card + r.card + e.card := by
  unfold damaged
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ card_image_le)
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ (fst_card _))
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)

public theorem faults (hd : d ≤ n) : robust n d := by
  intro r x hr h v e z hz
  let S := damaged d h v e
  have hg : n ≤ rejects z + S.card := by
    unfold rejects
    rw [Fintype.sum_prod_type]
    have e1 : (∑ i : Fin n, if i ∈ S then 1 else 0 : ℕ) = S.card := by simp
    have e2 : (∑ _ : Fin n, (1 : ℕ)) = n := by simp
    nth_rw 1 [← e2]
    rw [← e1, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    by_cases hi : i ∈ S
    · rw [ite_eq_left hi]
      omega
    · rw [ite_eq_right hi, add_zero]
      simp only [hz i hi]
      exact (pair_rejects hd hr x i).symm.le
  have hc := damage_bound d h v e
  unfold S at hg
  omega

end ParityCycle
end
end TruthMines.Results.DistributedReadoutBarrier
