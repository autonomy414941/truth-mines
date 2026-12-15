import TruthMines.RealGrothendieckConstant.InnerWaveHermiteSlicesLo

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


private lemma slice6_certified : InnerSliceCert 4096 46 225 innerCheckpointLowMid.propAcc96 innerCheckpointLowTop :=
  certifyInnerSlice 4096 14 (by decide) (by decide) (by decide) (by decide)
    46 225 (by decide) (by decide)
    (fun fst => { innerCheckpointLowMid with
                  curMod := liftInnerStageMod innerCheckpointLowMid.curMod 2048 fst.base })
    innerCheckpointLowTop innerLowCarrierUpper_ok hok_ckpt6
    (liftInnerCurBound 2048 4096 14 225 (by decide) (by decide) _ _ innerStages_1_to_5_certified.2.2)

private lemma slice7_certified : InnerSliceCert 4096 46 271 innerCheckpointLowTop.propAcc96 innerCheckpointLowerMidMid :=
  certifyInnerSlice 4096 14 (by decide) (by decide) (by decide) (by decide)
    46 271 (by decide) (by decide)
    (fun _ => innerCheckpointLowTop)
    innerCheckpointLowerMidMid innerLowerMidBase_ok hok_ckpt7
    (slice6_certified.2.2 (by decide))

private lemma slice8_certified : InnerSliceCert 4096 55 317 innerCheckpointLowerMidMid.propAcc96 innerCheckpointLowerMidTop :=
  certifyInnerSlice 4096 14 (by decide) (by decide) (by decide) (by decide)
    55 317 (by decide) (by decide)
    (fun _ => innerCheckpointLowerMidMid)
    innerCheckpointLowerMidTop innerLowerMidCrest_ok hok_ckpt8
    (slice7_certified.2.2 (by decide))

private lemma slice9_certified : InnerSliceCert 4096 55 372 innerCheckpointLowerMidTop.propAcc96 innerCheckpointMidCore :=
  certifyInnerSlice 4096 14 (by decide) (by decide) (by decide) (by decide)
    55 372 (by decide) (by decide)
    (fun _ => innerCheckpointLowerMidTop)
    innerCheckpointMidCore innerMidCarrierLower_ok hok_ckpt9
    (slice8_certified.2.2 (by decide))

private lemma slice10_certified : InnerSliceCert 4096 54 427 innerCheckpointMidCore.propAcc96 innerCheckpointMidTop :=
  certifyInnerSlice 4096 14 (by decide) (by decide) (by decide) (by decide)
    54 427 (by decide) (by decide)
    (fun _ => innerCheckpointMidCore)
    innerCheckpointMidTop innerMidCarrierUpper_ok hok_ckpt10
    (slice9_certified.2.2 (by decide))

lemma innerStages_1_to_10_certified :
    (∀ n ∈ Finset.Icc 1 480,
      (∑ k ∈ Finset.range 2944, ‖innerExactComplex n k - innerQuantComplex n k‖ ^ 2) ≤
        ((innerEtaHi64.getD (n - 1) 0 : ℝ) / (2 : ℝ) ^ 64) ^ 2) ∧
    innerCheckpointMidTop.propAcc96 = ∑ i ∈ Finset.range 480, innerPropTerm (1 + i) ∧
    (∀ y : ℝ,
      ‖evalLaurentInnerC 4096 (unbiasTwosInner 4096 innerCheckpointMidTop.curMod) y -
        Complex.exp ((((((481 : ℕ) : ℝ) / 4) * innerPeriodicWave y : ℝ) : ℂ) * Complex.I)‖ ≤
      (innerCheckpointMidTop.errCur : ℝ) / (2 : ℝ) ^ 64) := by
  obtain ⟨hl2_15, hp5, _⟩ := innerStages_1_to_5_certified
  refine ⟨fun n hn => ?_, ?_, slice10_certified.2.2 (by decide)⟩
  · obtain ⟨hn1, hn480⟩ := Finset.mem_Icc.mp hn
    by_cases h224 : n ≤ 224
    · exact hl2_15 n (Finset.mem_Icc.mpr ⟨hn1, h224⟩)
    · by_cases h270 : n < 271
      · have h := slice6_certified.2.1 (n - 225) (by omega_safe)
        rwa [show 225 + (n - 225) = n by omega_safe] at h
      · by_cases h316 : n < 317
        · have h := slice7_certified.2.1 (n - 271) (by omega_safe)
          rwa [show 271 + (n - 271) = n by omega_safe] at h
        · by_cases h371 : n < 372
          · have h := slice8_certified.2.1 (n - 317) (by omega_safe)
            rwa [show 317 + (n - 317) = n by omega_safe] at h
          · by_cases h426 : n < 427
            · have h := slice9_certified.2.1 (n - 372) (by omega_safe)
              rwa [show 372 + (n - 372) = n by omega_safe] at h
            · have h := slice10_certified.2.1 (n - 427) (by omega_safe)
              rwa [show 427 + (n - 427) = n by omega_safe] at h
  · have p6 := slice6_certified.1.trans (cat_innerPropTerm (a := 224) (k := 46) hp5)
    have p7 := slice7_certified.1.trans (cat_innerPropTerm (a := 270) (k := 46) p6)
    have p8 := slice8_certified.1.trans (cat_innerPropTerm (a := 316) (k := 55) p7)
    have p9 := slice9_certified.1.trans (cat_innerPropTerm (a := 371) (k := 55) p8)
    exact slice10_certified.1.trans (cat_innerPropTerm (a := 426) (k := 54) p9)

end

end TruthMines.RealGrothendieckConstant
