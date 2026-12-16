module

public import TruthMines.BitConsensus.Progress
public import TruthMines.BitConsensus.Safety

/-!
# Binary consensus with fewer than 2n−1 readable binary swaps

For n = k+1 ≥ 2, the anonymous protocol on 2k shared bits is
safe and obstruction-free. Each step reads one bit or swaps one
bit, with no additional objects. See the accompanying guide for
the space question of Ovens and the distinction from swap-only
objects.
-/

@[expose] public section

namespace TruthMines.BitConsensus

/-- Anonymous obstruction-free binary consensus with 2n−2
readable binary swap objects, for all n ≥ 2. -/
theorem upper (n : ℕ) (hn : 2 ≤ n) : Possible (n-1) :=
  let hk : 0 < n-1 := by omega
  ⟨Local (n-1),protocol hk,safe hk,obstructionFree hk⟩

end TruthMines.BitConsensus
