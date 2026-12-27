module

public import TruthMines.Results.SymplecticTorus.Statement
import TruthMines.Results.SymplecticTorus.Minors

namespace TruthMines.Results.SymplecticTorus

public theorem lowDegrees : Claim.lowDegrees := by
  intro V G _ _ _ _ _ Λ _ _ A ht g x hx
  obtain ⟨hi, hc, ha⟩ := Action.rigidity ht (show A.Mirror g from ⟨x, hx⟩)
  exact ⟨⟨hi, fun y hy => hc _ _ hy hx, fun h y hy => ha h ⟨y, hy⟩⟩,
    Action.transport ht ⟨x,hx⟩, Action.exact_dimensions ht hx⟩

end TruthMines.Results.SymplecticTorus
