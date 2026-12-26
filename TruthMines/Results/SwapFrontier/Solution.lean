module

public import TruthMines.Results.SwapFrontier.Statement
import TruthMines.Results.SwapFrontier.Progress
import TruthMines.Results.SwapFrontier.Safety
import TruthMines.Results.SwapFrontier.Empty
import TruthMines.Results.SwapFrontier.Lower

/-!
# Solutions for the Exact Swap-Only Space Complexity of k-Set Agreement
-/

namespace TruthMines.Results.SwapFrontier

open Finset Function

public theorem frontier : Claim.frontier := by
  intro n m k
  constructor
  · rintro ⟨_, _, hs, ht⟩
    exact Protocol.lower hs ht
  intro space
  by_cases hm : 0 < m
  · exact ⟨_, algorithm n hm, safe hm space, progress n hm⟩
  have e : m = 0 := by omega
  subst m
  exact zero_objects (by simpa using space)

public theorem sharp : Claim.sharp := by
  intro n m k hn hk
  rw [frontier, Nat.div_le_iff_le_mul hk, Nat.mul_add, Nat.mul_one, Nat.mul_comm k m]
  omega

end TruthMines.Results.SwapFrontier
