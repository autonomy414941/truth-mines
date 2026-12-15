import TruthMines.RealGrothendieckConstant.InnerWaveHermiteSlicesMid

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
  mkInnerFastStageVal liftInnerStageMod
  innerEtaHi64 outerGershColNormHi32
  innerCheckpointFundamentalMid innerCheckpointFundamentalTop
  innerCheckpointSubharmonicMid innerCheckpointSubharmonicTop
  innerCheckpointLowMid innerCheckpointLowTop
  innerCheckpointLowerMidMid innerCheckpointLowerMidTop
  innerCheckpointMidCore innerCheckpointMidTop
  innerCheckpointUpperMidCore innerCheckpointUpperMidTop
  innerCheckpointHighMid


lemma slice11_certified : InnerSliceCert 5344 38 481 innerCheckpointMidTop.propAcc96 innerCheckpointUpperMidCore :=
  certifyInnerSlice 5344 14 (by decide) (by decide) (by decide) (by decide)
    38 481 (by decide) (by decide)
    (fun fst => { innerCheckpointMidTop with
                  curMod := liftInnerStageMod innerCheckpointMidTop.curMod 4096 fst.base })
    innerCheckpointUpperMidCore innerUpperMidLower_ok hok_ckpt11
    (liftInnerCurBound 4096 5344 14 481 (by decide) (by decide) _ _ innerStages_1_to_10_certified.2.2)

lemma slice12_certified : InnerSliceCert 5344 38 519 innerCheckpointUpperMidCore.propAcc96 innerCheckpointUpperMidTop :=
  certifyInnerSlice 5344 14 (by decide) (by decide) (by decide) (by decide)
    38 519 (by decide) (by decide)
    (fun _ => innerCheckpointUpperMidCore)
    innerCheckpointUpperMidTop innerUpperMidUpper_ok hok_ckpt12
    (slice11_certified.2.2 (by decide))

end

end TruthMines.RealGrothendieckConstant
