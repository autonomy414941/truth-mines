module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Relay
public import TruthMines.Results.DistributedReadoutBarrier.CycleFaults
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! Regular incidence of relay hosts and the loss from damaged positions. -/

open scoped Matrix Fin.NatCast
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section


namespace ParityCycle

variable {n l m D : ℕ} [NeZero n]

public theorem relay_layout (hn : n = 2*l+1) (hm : m < l) (i : Fin n) :
    Function.Injective (relayHost (m := m) i) ∧
      ∀ j : Fin m, relayHost i j ≠ i ∧ relayHost i j ≠ i + (l : Fin n) := by
  have hj (j : Fin m) : (((j.val+1:ℕ) : Fin n)).val = j.val+1 := by
    rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
  constructor
  · intro j k h
    unfold relayHost at h
    have h' := congrArg Fin.val (add_left_cancel h)
    rw [hj,hj] at h'
    exact Fin.ext (by omega)
  intro j
  unfold relayHost
  constructor
  · intro h
    have h' := congrArg Fin.val (add_left_cancel (h.trans (add_zero i).symm))
    rw [hj,Fin.val_zero] at h'
    omega
  · intro h
    have h' := congrArg Fin.val (add_left_cancel h)
    rw [hj,Fin.val_natCast,Nat.mod_eq_of_lt (by omega)] at h'
    omega

public theorem relay_count (F : FaultSet n m) :
    (∑ p, F.seats p) = 2*m*F.hosts.card := by
  have hc (j : Fin m) :
      (∑ i : Fin n, if relayHost i j ∈ F.hosts then 1 else 0 : ℕ) = F.hosts.card := by
    let e := Equiv.addRight (((j.val + 1 : ℕ)) : Fin n)
    exact (Equiv.sum_comp e (fun i => if i ∈ F.hosts then (1 : ℕ) else 0)).trans (by simp)
  unfold FaultSet.seats
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, ← sum_add_distrib]
  rw [sum_comm]
  simp only [sum_add_distrib,hc,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  ring

public theorem weak_bound (F : FaultSet n m) (hd : D ≤ m) :
    D*(F.weak D).card ≤ 2*(F.links+2*m*F.hosts.card) := by
  rw [← relay_count F]
  unfold FaultSet.links
  rw [← sum_add_distrib, mul_sum]
  have he : D*(F.weak D).card =
      ∑ p ∈ F.weak D, D := by simp [mul_comm]
  rw [he]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (F.weak D))
    (fun _ _ _ => Nat.zero_le _))
  apply sum_le_sum
  intro p hp
  have h := (mem_filter.mp hp).2
  unfold FaultSet.direct
  omega

end ParityCycle

end
end TruthMines.Results.DistributedReadoutBarrier
