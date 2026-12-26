module

public import TruthMines.Results.StabilizerEnergy.Statement
import TruthMines.Results.StabilizerEnergy.Spectral

namespace TruthMines.Results.StabilizerEnergy

/-- Stabilizer rounding and the resulting bound on coherent low-energy weight. -/
public theorem transfer : Claim.transfer := by
  intro n m g S h hd v hv s hs
  refine ⟨S.mean_bound h hd v hv hs, ?_⟩
  intro a r t hm ha hcut hr hc hb hl
  exact h.filter_law ha hs hcut hm v hv t
    (S.filtered_mean h hd hr hc v hs t hb hl)

end TruthMines.Results.StabilizerEnergy
