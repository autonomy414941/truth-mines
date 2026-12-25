module

public import TruthMines.Results.ShannonCapacityComputability.Statement
import TruthMines.Results.ShannonCapacityComputability.Main

/-!
# Solution for Shannon Capacity Computability
-/

set_option autoImplicit false

namespace TruthMines.Results.ShannonCapacityComputability

public theorem meiburgReversibleCapacityEqShannonGeneral.{u} :
    Claim.meiburgReversibleCapacityEqShannonGeneral.{u} := by
  intro _ _ _ _ G
  exact meiburg_reversibleCapacity_eq_shannonCapacity G

public theorem meiburgReversibleCapacityEqShannonVertexTransitive.{u} :
    Claim.meiburgReversibleCapacityEqShannonVertexTransitive.{u} := by
  intro _ _ _ _ _ hvt
  exact meiburg_reversibleCapacity_eq_shannonCapacity_vertexTransitive hvt

public theorem meiburgUnmixedFiniteTensorCommutingGapForward.{u} :
    Claim.meiburgUnmixedFiniteTensorCommutingGapForward.{u} := by
  intro _ _ hV
  exact meiburg_unmixed_finiteTensor_commuting_gap_forward hV

public theorem meiburgUnmixedFiniteTensorCommutingGapBackward.{u} :
    Claim.meiburgUnmixedFiniteTensorCommutingGapBackward.{u} := by
  intro _ _ hV
  exact meiburg_unmixed_finiteTensor_commuting_gap_backward hV

public theorem meiburgUnmixedUnboundedFiniteTensorCommutingGap :
    Claim.meiburgUnmixedUnboundedFiniteTensorCommutingGap :=
  fun M => meiburg_unmixed_unbounded_finiteTensor_commuting_gap M

public theorem meiburgUnmixedCommutingValueEqCardAllGraphs.{u} :
    Claim.meiburgUnmixedCommutingValueEqCardAllGraphs.{u} := by
  intro _ _ _ G
  exact ⟨meiburgForwardCommutingValue_eq_card G, meiburgBackwardCommutingValue_eq_card G⟩

public theorem meiburgUnmixedConjecture1SpatialVsCommutingRefuted.{u} :
    Claim.meiburgUnmixedConjecture1SpatialVsCommutingRefuted.{u} := by
  intro _ _ hV
  exact meiburg_unmixed_conjecture1_spatial_vs_commuting_refuted hV

public theorem meiburgTheorem11JoinAmplificationDiverges.{u} :
    Claim.meiburgTheorem11JoinAmplificationDiverges.{u} := by
  intro _ _ _ G m
  exact meiburg_theorem11_join_amplification_diverges G m

public theorem meiburgSection62LiteralMixedDichotomy :
    Claim.meiburgSection62LiteralMixedDichotomy :=
  meiburg_section62_literal_mixed_dichotomy

public theorem petersenAuxiliaryFactorSummary :
    Claim.petersenAuxiliaryFactorSummary :=
  petersen_auxiliaryFactor_summary

public theorem chvatalGraphAuxiliaryFactorSummary :
    Claim.chvatalGraphAuxiliaryFactorSummary :=
  chvatalGraph_auxiliaryFactor_summary

public theorem mycielskianOddCycleGraphAuxiliaryFactorSummary :
    Claim.mycielskianOddCycleGraphAuxiliaryFactorSummary :=
  fun k hk => mycielskian_odd_cycleGraph_auxiliaryFactor_summary k hk

public theorem schrijverGraphAuxiliaryFactorSummary :
    Claim.schrijverGraphAuxiliaryFactorSummary :=
  fun k hk => schrijverGraph_auxiliaryFactor_summary k hk

public theorem grotzschAuxiliaryFactorSummary :
    Claim.grotzschAuxiliaryFactorSummary :=
  grotzsch_auxiliaryFactor_summary

end TruthMines.Results.ShannonCapacityComputability
