module

public import TruthMines.SwapFrontier.Progress
public import TruthMines.SwapFrontier.Safety
public import TruthMines.SwapFrontier.Empty
public import TruthMines.SwapFrontier.Lower

/-!
# The exact swap-only space complexity of k-set agreement

For positive n and k the minimum number of swap-only objects is
floor((n−1)/k), equivalently ceil(n/k)−1. This closes the gap in
Sean Ovens, The Space Complexity of Consensus from Swap, Section 6.
The upper bound is new. The converse formalizes the deterministic
special case of Theorem 10 in the same model.
-/

@[expose] public section

namespace TruthMines.SwapFrontier

open Finset Function

variable {n m k : ℕ} {S : Type}

theorem frontier : Possible n m k ↔ n ≤ k * (m+1) := by
  constructor
  · rintro ⟨_,_,hs,ht⟩
    exact Protocol.lower hs ht
  intro space
  by_cases hm : 0 < m
  · exact ⟨_,algorithm n hm,safe hm space,progress n hm⟩
  have e : m = 0 := by omega
  subst m
  exact zero_objects (by simpa using space)

/-- The minimum space, in whole swap objects. -/
theorem sharp (hn : 0 < n) (hk : 0 < k) : Possible n m k ↔ (n-1) / k ≤ m := by
  rw [frontier,Nat.div_le_iff_le_mul hk,Nat.mul_add,Nat.mul_one,Nat.mul_comm k m]
  omega

end TruthMines.SwapFrontier
