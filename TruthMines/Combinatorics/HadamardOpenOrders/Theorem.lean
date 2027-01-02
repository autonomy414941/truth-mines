module

public import TruthMines.Combinatorics.HadamardOpenOrders.Statement
import TruthMines.Combinatorics.HadamardOpenOrders.Proof.NormalizerObstructions
import TruthMines.Combinatorics.HadamardOpenOrders.Proof.OrbitFrameLift

/-!
# Proofs for Signed Automorphisms and Orbit Frames of Open Hadamard Orders
-/

set_option autoImplicit false

namespace TruthMines.Combinatorics.HadamardOpenOrders

public theorem oddOrbitFrameOrder2676Exists_proved :
    Claim.oddOrbitFrameOrder2676Exists_proved :=
  oddOrbitFrameOrder2676Exists_proof

public theorem order2676PrimeAutomorphismSpectrumTheorem_proved :
    Claim.order2676PrimeAutomorphismSpectrumTheorem_proved :=
  order2676PrimeAutomorphismSpectrumTheorem_proof

public theorem openHadamardOrdersForbiddenSylowNormalizersTheorem_proved :
    Claim.openHadamardOrdersForbiddenSylowNormalizersTheorem_proved :=
  openHadamardOrdersForbiddenSylowNormalizersTheorem_proof

public theorem fourOddFrameStabilizerSharpBoundEightTheorem_proved :
    Claim.fourOddFrameStabilizerSharpBoundEightTheorem_proved :=
  fourOddFrameStabilizerSharpBoundEightTheorem_proof

end TruthMines.Combinatorics.HadamardOpenOrders
