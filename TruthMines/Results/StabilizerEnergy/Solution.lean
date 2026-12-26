module

public import TruthMines.Results.StabilizerEnergy.Statement
import TruthMines.Results.StabilizerEnergy.Spectral
import TruthMines.Results.StabilizerEnergy.Concentration

namespace TruthMines.Results.StabilizerEnergy

/-- Stabilizer rounding and the resulting bound on coherent low-energy weight. -/
public theorem transfer : Claim.transfer := by
  intro n m g S h hd v hv s hs
  refine ⟨S.mean_bound h hd v hv hs, ?_⟩
  intro a r t hm ha hcut hr hc hb hl
  exact h.filter_law ha hs hcut hm v hv t
    (S.filtered_mean h hd hr hc v hs t hb hl)

/-- Rounding by relative entropy of coherence, with a spectral tail that is
independent of the number of possible bit shifts in each Pauli block. -/
public theorem concentration : Claim.concentration := by
  intro n m g S h hd ρ s hs
  refine ⟨S.mixed_mean ρ h hd hs, ?_⟩
  intro a R ω t hm ha hcut hr hω hρ hb hl ht
  exact Model.concentration_bound h hd hm ha hs hcut hr hω hρ hb hl t ht

end TruthMines.Results.StabilizerEnergy
