module

public import TruthMines.Core.GameTheory.ShapleyNetworkDesign

/-!
# Undirected Shapley Network Design Games and Rosenthal's Potential

Backwards-compatible re-export of undirected Shapley network design game foundations from
`TruthMines.Core.GameTheory.ShapleyNetworkDesign`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.ShapleyNetworkDesignPoS

export TruthMines.Core.GameTheory (path_finite ShapleyNetworkGame)

namespace ShapleyNetworkGame

export TruthMines.Core.GameTheory.ShapleyNetworkGame
  (Profile profile_nonempty profile_finite pathEdgeFinset mem_pathEdgeFinset
   pathEdgeFinset_subset_edgeFinset edgeLoad edgeLoad_pos_of_mem playerCost socialCost
   socialCost_nonneg IsPureNash harmonicSum harmonicSum_succ_sub rosenthalPotential
   edgeLoadOther edgeLoad_eq_edgeLoadOther_add edgeLoadOther_update
   rosenthalPotential_update_sub exists_isPureNash optSocialCost bestNashSocialCost
   priceOfStability optSocialCost_le exists_optSocialCost_eq le_bestNashSocialCost
   div_le_priceOfStability)

end ShapleyNetworkGame

end TruthMines.Results.ShapleyNetworkDesignPoS
