module
public import TruthMines.Results.DistributedReadoutBarrier.Statement
public import TruthMines.Results.DistributedReadoutBarrier.RelayLayout
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! Soundness loss from endpoint faults, majority failures and bad relay seats. -/

open scoped Matrix Fin.NatCast
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section


open ParityCycle

private theorem relay_fractions {n x a c f m D : ℕ} (hd : 0 < D) (hm : m ≤ 16*D)
    (h : D*n ≤ D*(x+2*a+c) + 2*(f+2*m*a)) :
    m*n ≤ m*(x+66*(a+c)) + 32*f := by
  apply Nat.le_of_mul_le_mul_left _ hd
  have h1 := Nat.mul_le_mul_left m h
  have h2 := Nat.mul_le_mul_right f hm
  have h3 := Nat.mul_le_mul_right (m*a) hm
  nlinarith [Nat.zero_le (D*m*c)]

public theorem relay_verified : Claim.relay_faults := by
  intro n l m D _ hn hm hd hdm hmd F
  refine ⟨relay_count F, relay_layout hn hm, ?_⟩
  intro r x z hr hz
  have hc := faults (show l ≤ n by omega) r x hr F.hosts (F.rows ∪ F.weak D) ∅ z hz
  rw [card_empty, add_zero] at hc
  have he := card_union_le F.rows (F.weak D)
  have h1 := Nat.mul_le_mul_left D (show n ≤ rejects z + 2*F.hosts.card +
      F.rows.card + (F.weak D).card by omega)
  rw [Nat.mul_add] at h1
  have h2 := h1.trans (Nat.add_le_add_left (weak_bound F hdm) _)
  exact ⟨h2,relay_fractions hd hmd h2⟩

end
end TruthMines.Results.DistributedReadoutBarrier
