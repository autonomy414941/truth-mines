module

public import TruthMines.Results.LatticeSandglass.Statement
import TruthMines.Results.LatticeSandglass.Recovery
import TruthMines.Results.LatticeSandglass.Intervals

/-!
# Proofs for Unbounded Separation from Full Sandglasses in Finite Lattices
-/

noncomputable section

namespace TruthMines.Results.LatticeSandglass

open Finset Concept
open scoped Classical

private theorem separation {k n : ℕ} (h : 432 * k < n) :
    Recovers (first n) (second n) ∧
    ∀ c : Model n, k * sand c < (first n).card * (second n).card := by
  refine ⟨recovers n, fun c ↦ ?_⟩
  rw [first_card, second_card]
  refine (Nat.mul_le_mul_left k (sand_bound c)).trans_lt ?_
  have hm : 0 < copies n := one_le_copies n
  have he := Nat.mul_lt_mul_of_pos_right h (show 0 < 3 ^ n * copies n ^ 2 by positivity)
  linarith only [he]

public theorem unbounded_gap : Claim.unbounded_gap := by
  intro k
  let n := 432 * k + 1
  have hn : 0 < n := Nat.succ_pos _
  have hm : 0 < copies n := one_le_copies n
  refine ⟨Model n, inferInstance, inferInstance, ⟨⊥⟩, first n, second n, ?_, ?_,
    separation (Nat.lt_succ_self _)⟩
  · rw [← card_pos, first_card]
    positivity
  rw [← card_pos, second_card]
  positivity

end TruthMines.Results.LatticeSandglass

end
