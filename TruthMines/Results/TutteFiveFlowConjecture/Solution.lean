module

public import TruthMines.Results.TutteFiveFlowConjecture.Statement
import TruthMines.Results.TutteFiveFlowConjecture.WeakOddnessFourFiveFlow
import TruthMines.Results.TutteFiveFlowConjecture.UnconditionalHubClawFiveFlow
import TruthMines.Results.TutteFiveFlowConjecture.CycSixSnarkOddness

/-!
# Solutions for 5-Flows on Cyclically 6-Edge-Connected Cubic Graphs of Weak Oddness at Most Four
-/

set_option autoImplicit false

namespace TruthMines.Results.TutteFiveFlowConjecture

public theorem hasNowhereZeroIntFlow_five_of_cyclicallySixConnected_hasWeakOddnessLe_four :
    Claim.hasNowhereZeroIntFlow_five_of_cyclicallySixConnected_hasWeakOddnessLe_four :=
  fun hc hcy hw =>
    WeakFour.hasNowhereZeroIntFlow_five_of_cyclicallySixConnected_hasWeakOddnessLe_four hc hcy hw

public theorem hasNowhereZeroIntFlow_five_of_cyclicallySixConnected_hubClaw_intFourFlow :
    Claim.hasNowhereZeroIntFlow_five_of_cyclicallySixConnected_hubClaw_intFourFlow :=
  fun {_ _ _ _ _ _ _} hcubic hcyc6 {_} hf {_} hZ_sub =>
    hasNowhereZeroIntFlow_five_of_cyclicallySixConnected_hubClaw_intFourFlow_proof
      hcubic hcyc6 hf hZ_sub

public theorem exists_cyclicallySixConnected_hubClaw_flowResistance_three_oddness_ge :
    Claim.exists_cyclicallySixConnected_hubClaw_flowResistance_three_oddness_ge :=
  exists_cyclicallySixConnected_hubClaw_flowResistance_three_oddness_ge_proof

end TruthMines.Results.TutteFiveFlowConjecture
