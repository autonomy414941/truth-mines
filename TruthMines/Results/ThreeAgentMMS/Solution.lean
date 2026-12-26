/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.ThreeAgentMMS.Statement
import TruthMines.Results.ThreeAgentMMS.ProofTree

/-!
# Proofs for Three-Agent `(12 / 13)`-Maximin-Share Fair Division
-/

set_option autoImplicit false

namespace TruthMines.Results.ThreeAgentMMS

public theorem checkRootProof_sound : Claim.checkRootProof_sound :=
  fun hValid => checkRootProof_sound_proof hValid

public theorem threeAgentAdditiveGoodsMMS_of_certifiedProofTree :
    Claim.threeAgentAdditiveGoodsMMS_of_certifiedProofTree :=
  fun hCert => threeAgentAdditiveGoodsMMS_of_certifiedProofTree_proof hCert

public theorem threeAgentAdditiveGoodsMMS_twelve_thirteenths :
    Claim.threeAgentAdditiveGoodsMMS_twelve_thirteenths :=
  fun hCert => threeAgentAdditiveGoodsMMS_twelve_thirteenths_proof hCert

public theorem eleven_twelfths_lt_twelve_thirteenths :
    Claim.eleven_twelfths_lt_twelve_thirteenths :=
  eleven_twelfths_lt_twelve_thirteenths_proof

end TruthMines.Results.ThreeAgentMMS
