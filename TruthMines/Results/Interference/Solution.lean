module

public import TruthMines.Results.Interference.Statement
import TruthMines.Results.Interference.Capacity

/-!
# Solutions for simultaneous contention in wait-free set agreement
-/

namespace TruthMines.Results.Interference

open Function

public theorem simultaneous : Claim.simultaneous :=
  fun t hs hw many => RMW.Program.simultaneous t hs hw many

public theorem capacity : Claim.capacity := by
  intro P D _ _ _ k many t c
  constructor
  · rintro ⟨S, A, W, inst, M, hs, hw, hc⟩
    exact RMW.Program.lower hs hw many hc
  intro h
  obtain ⟨g⟩ : Nonempty (P ↪ Fin k × Fin (max t.cost c)) :=
    Embedding.nonempty_of_card_le
      (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact h)
  exact ⟨_, _, _, inferInstance, RMW.Groups.program D g, RMW.Groups.safe D g,
    RMW.Groups.waitFree D g, RMW.Groups.limited D t c g⟩

end TruthMines.Results.Interference
