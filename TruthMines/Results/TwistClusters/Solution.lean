module

public import TruthMines.Results.TwistClusters.Statement
import TruthMines.Results.TwistClusters.Control

namespace TruthMines.Results.TwistClusters

public theorem exponentialTail : Claim.exponentialTail := by
  intro d hd F hf hs τ κ hτ hκ h
  obtain ⟨A,ha,hA⟩ := hs
  obtain ⟨p⟩ := lengths_exist hd hκ h
  exact finish hf hτ hκ (control hf ha hA p hτ hκ)

end TruthMines.Results.TwistClusters
