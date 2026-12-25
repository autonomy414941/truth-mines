module

public import TruthMines.Results.CyclicPhaseMomentMatching.Statement
import TruthMines.Results.CyclicPhaseMomentMatching.Realizations

set_option autoImplicit false

namespace TruthMines.Results.CyclicPhaseMomentMatching

public theorem cyclicPhaseThreeMomentOrderGap : Claim.cyclicPhaseThreeMomentOrderGap :=
  cyclicPhaseThreeMomentOrderGap_aux

public theorem acyclicPhaseCompactStripUpperBound : Claim.acyclicPhaseCompactStripUpperBound :=
  acyclicPhaseCompactStripUpperBound_aux

public theorem phaseTypeAtomRemovalOrderCrossover : Claim.phaseTypeAtomRemovalOrderCrossover :=
  phaseTypeAtomRemovalOrderCrossover_aux

end TruthMines.Results.CyclicPhaseMomentMatching
