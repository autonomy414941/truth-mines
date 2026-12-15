import TruthMines.RealGrothendieckConstant.InnerWaveHermiteSlicesUpperMid

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

open scoped BigOperators Real
open MeasureTheory ProbabilityTheory

namespace TruthMines.RealGrothendieckConstant

noncomputable section

attribute [local irreducible]
  hevFundamentalRows36 hevLowerCarrierRows36 hevCentralCarrierRows36
  hevUpperCarrierRows36 hevEvanescentRows36
  hodFundamentalRows36 hodLowerCarrierRows36 hodCentralCarrierRows36
  hodUpperCarrierRows36 hodEvanescentRows36
  allInnerEvenRows36 allInnerOddRows36
  innerGaussEvenSubharmonic68 innerGaussOddSubharmonic68
  innerGaussEvenLowerCarrier68 innerGaussOddLowerCarrier68
  innerGaussEvenMidCarrier68 innerGaussOddMidCarrier68
  innerGaussEvenUpperCarrier68 innerGaussOddUpperCarrier68
  pop32ToGroup innerSeedE1Twos321
  build4SuperTilesCPS strictRevSuperTilesCPS
  mkSwarSumSpec mkSwarSumSpecStrict mkRev512Steps160 mkRev2048Steps192 mkExpandStrideSteps
  mkInnerPowerStageCPS unbiasTwosInner
  mkInnerFastStageVal liftInnerStageMod runInnerStageStepsFast
  innerEtaHi64 outerGershColNormHi32
  innerCheckpointFundamentalMid innerCheckpointFundamentalTop
  innerCheckpointSubharmonicMid innerCheckpointSubharmonicTop
  innerCheckpointLowMid innerCheckpointLowTop
  innerCheckpointLowerMidMid innerCheckpointLowerMidTop
  innerCheckpointMidCore innerCheckpointMidTop
  innerCheckpointUpperMidCore innerCheckpointUpperMidTop
  innerCheckpointHighMid


lemma slice13_certified : InnerSliceCert 5344 38 557 innerCheckpointUpperMidTop.propAcc96 innerCheckpointHighMid :=
  certifyInnerSlice 5344 14 (by decide) (by decide) (by decide) (by decide)
    38 557 (by decide) (by decide)
    (fun _ => innerCheckpointUpperMidTop)
    innerCheckpointHighMid innerHighBandwidthLower_ok hok_ckpt13
    (slice12_certified.2.2 (by decide))

lemma prop_up_to_594 :
    innerCheckpointHighMid.propAcc96 = ∑ i ∈ Finset.range 594, innerPropTerm (1 + i) := by
  have p11 := slice11_certified.1.trans (cat_innerPropTerm (a := 480) (k := 38) innerStages_1_to_10_certified.2.1)
  have p12 := slice12_certified.1.trans (cat_innerPropTerm (a := 518) (k := 38) p11)
  exact slice13_certified.1.trans (cat_innerPropTerm (a := 556) (k := 38) p12)

end

end TruthMines.RealGrothendieckConstant
