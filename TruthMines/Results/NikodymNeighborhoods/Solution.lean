module

public import TruthMines.Results.NikodymNeighborhoods.Statement
import TruthMines.Results.NikodymNeighborhoods.Euclidean
import TruthMines.Results.NikodymNeighborhoods.Powers

/-!
# Proofs for Neighborhoods of Truncated Planar Nikodym Sets
-/

namespace TruthMines.Results.NikodymNeighborhoods

public theorem sharp : Claim.sharp := sharp_proof

public theorem divergence : Claim.divergence := by
  intro z hz ε hε hε'
  exact divergence_proof hz hε hε'

public theorem euclidean_divergence : Claim.euclidean_divergence := by
  intro z hz ε hε hε'
  exact euclidean_divergence_proof hz hε hε'

public theorem euclidean_sharp : Claim.euclidean_sharp := euclidean_sharp_proof

public theorem all_scales : Claim.all_scales := by
  intro u f hu hf hU hF hs ht
  exact Uniform.all_scales hu hf hU hF hs ht

public theorem shrinking : Claim.shrinking := by
  intro α hα hα' g hg hm hs
  exact Uniform.shrinking hα hα' hg hm hs

public theorem powers : Claim.powers := by
  intro α hα hα' q hq
  exact Uniform.powers hα hα' hq

end TruthMines.Results.NikodymNeighborhoods
