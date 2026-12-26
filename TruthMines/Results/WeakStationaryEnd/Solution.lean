module

public import TruthMines.Results.WeakStationaryEnd.Statement
import TruthMines.Results.WeakStationaryEnd.Finish

/-! # Uniform timelikeness on a weak stationary vacuum end -/

namespace TruthMines.Results.WeakStationaryEnd

public theorem timelike_translation : Claim.timelike_translation := by
  intro g R b hR hb hv hk hd ht
  refine lt_of_le_of_ne (shift_le_one hb hd ht) ?_
  rintro rfl
  obtain ⟨a,ha,hd⟩ := hd
  exact End.impossible (g := g) (R := R) (a := a) ⟨⟨hv,hk⟩,hR,ha,hd,ht⟩

end TruthMines.Results.WeakStationaryEnd
