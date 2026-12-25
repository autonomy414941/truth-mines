module

public import TruthMines.Results.DujellaPellianUnicity.Statement
import TruthMines.Results.DujellaPellianUnicity.ThreePrimeUnicity
import TruthMines.Results.DujellaPellianUnicity.DominantPrimePowerUnicity
import TruthMines.Results.DujellaPellianUnicity.ValuationLatticeObstruction
import TruthMines.Results.DujellaPellianUnicity.HalfSumSectorReduction

set_option autoImplicit false

namespace TruthMines.Results.DujellaPellianUnicity

public theorem dujellaUnicityTwoMulTwoOddPrimePowers :
    Claim.dujellaUnicityTwoMulTwoOddPrimePowers :=
  dujellaUnicityTwoMulTwoOddPrimePowers_aux

public theorem dujellaPrimitiveUnicityThreePrimePowers :
    Claim.dujellaPrimitiveUnicityThreePrimePowers :=
  dujellaPrimitiveUnicityThreePrimePowers_aux

public theorem dujellaUnicityArbitraryOmegaDominantPrime :
    Claim.dujellaUnicityArbitraryOmegaDominantPrime :=
  dujellaUnicityArbitraryOmegaDominantPrime_aux

public theorem dujellaUnicityEvenDominantPrimePowers :
    Claim.dujellaUnicityEvenDominantPrimePowers :=
  dujellaUnicityEvenDominantPrimePowers_aux

public theorem dujellaThreePrimeValuationLatticePhaseTransition :
    Claim.dujellaThreePrimeValuationLatticePhaseTransition :=
  dujellaThreePrimeValuationLatticePhaseTransition_aux

public theorem dujellaEvenThreePrimesHalfSumSectorReduction :
    Claim.dujellaEvenThreePrimesHalfSumSectorReduction :=
  dujellaEvenThreePrimesHalfSumSectorReduction_aux

public theorem dujellaUnicitySubfamilies : Claim.dujellaUnicitySubfamilies :=
  dujellaUnicitySubfamilies_aux

public theorem noDMinusOneQuadrupleTwoMulTwoOddPrimePowers :
    Claim.noDMinusOneQuadrupleTwoMulTwoOddPrimePowers :=
  noDMinusOneQuadrupleTwoMulTwoOddPrimePowers_aux

end TruthMines.Results.DujellaPellianUnicity
