module

public import TruthMines.OneSwap.Safety

/-!
# Four-process obstruction-free 2-set agreement with a single swap object

This refutes the n − k conjecture in Sean Ovens, *Brief Announcement:
The Space Complexity of Set Agreement Using Swap*, DISC 2023, §5.
-/

@[expose] public section

namespace TruthMines.OneSwap

/-- For n = 4 and k = 2 a single swap object with natural-number
contents suffices. Three consecutive steps suffice from every prefix. -/
theorem counterexample :
    Fintype.card Name = 4 ∧ 1 < Fintype.card Name - 2 ∧ Possible :=
  ⟨by decide,by decide,Local,algorithm,safe,three_steps⟩

end TruthMines.OneSwap
