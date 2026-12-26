module

public import TruthMines.Results.EDSFixedAlphabet.Statement

/-!
# Budget superadditivity helper for EDSFixedAlphabet
-/

@[expose] public section

namespace TruthMines.Results.EDSFixedAlphabet

private theorem budgetFactor_mono (k : ℕ) : Monotone (budgetFactor k) := by
  intro a b hab
  have hL : Nat.log 2 (a+1)+1 ≤ Nat.log 2 (b+1)+1 :=
    Nat.add_le_add_right (Nat.log_mono_right (Nat.add_le_add_right hab 1)) 1
  exact Nat.add_le_add hL (Nat.add_le_add_right
    (Nat.sqrt_le_sqrt (Nat.mul_le_mul (Nat.mul_le_mul_left k hab) hL)) 1)

/-- Concatenating zero words on separate factors conserves the global budget. -/
theorem budget_superadditive (k a b : ℕ) : budget k a + budget k b ≤ budget k (a+b) := by
  unfold budget
  rw [Nat.add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left a (budgetFactor_mono k (by omega)))
    (Nat.mul_le_mul_left b (budgetFactor_mono k (by omega)))

end TruthMines.Results.EDSFixedAlphabet
