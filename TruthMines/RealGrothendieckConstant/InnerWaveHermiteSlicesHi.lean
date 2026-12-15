import TruthMines.RealGrothendieckConstant.InnerWaveHermiteSlicesHighLo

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


private def endBoundPredHi (sEnd : InnerWaveState) : Bool :=
  Bool.and sEnd.okAll
    (@Decidable.decide (sEnd.propAcc96 * 100000000 ≤ 11 * (1 <<< 96))
      (Nat.decLe (sEnd.propAcc96 * 100000000) (11 * (1 <<< 96))))

private lemma extract_end_ok_and_bd_hi {s : InnerWaveState}
    (h : endBoundPredHi s = true) :
    s.okAll = true ∧ s.propAcc96 * 100000000 ≤ 11 * 2 ^ 96 := by
  unfold endBoundPredHi at h
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨hok, hbd⟩
  refine ⟨hok, ?_⟩
  have hle : s.propAcc96 * 100000000 ≤ 11 * (1 <<< 96) :=
    @of_decide_eq_true _ (Nat.decLe _ _) hbd
  have hpow : (1 <<< 96 : ℕ) = 2 ^ 96 := by decide
  rwa [hpow] at hle

private lemma certifyInnerEndSlice (mBuf depthL : ℕ)
    (hm_lo : 512 ≤ mBuf) (hm_hi : mBuf ≤ 5344)
    (hpow : 2 * mBuf + 1 ≤ 2 ^ depthL) (hdepth : depthL ≤ 14)
    (steps nStart aPrev : ℕ) (hn1 : 1 ≤ nStart) (hnhi : nStart + steps ≤ 633)
    (haPrev : aPrev + 1 = nStart)
    (initSt : InnerWaveState)
    (hslice : runInnerFastSliceCPS mBuf depthL steps nStart (fun _ => initSt) endBoundPredHi = true)
    (hinit : ∀ y : ℝ,
      ‖evalLaurentInnerC mBuf (unbiasTwosInner mBuf initSt.curMod) y -
        Complex.exp ((((((nStart : ℕ) : ℝ) / 4) * innerPeriodicWave y : ℝ) : ℂ) * Complex.I)‖ ≤
      (initSt.errCur : ℝ) / (2 : ℝ) ^ 64)
    (hprev_prop : initSt.propAcc96 = ∑ i ∈ Finset.range aPrev, innerPropTerm (1 + i)) :
    (∑ i ∈ Finset.range (aPrev + steps), innerPropTerm (1 + i)) * 100000000 ≤ 11 * 2 ^ 96 ∧
    (∀ j < steps,
      (∑ k ∈ Finset.range 2944,
        ‖innerExactComplex (nStart + j) k - innerQuantComplex (nStart + j) k‖ ^ 2) ≤
      ((innerEtaHi64.getD (nStart + j - 1) 0 : ℝ) / (2 : ℝ) ^ 64) ^ 2) := by
  rw [runInnerFastSliceCPS_eq] at hslice
  obtain ⟨hok_end, hbd_end⟩ := extract_end_ok_and_bd_hi hslice
  have hs := runInnerStageStepsFast_sound mBuf depthL hm_lo hm_hi hpow hdepth
    steps nStart initSt hn1 hnhi hinit hok_end
  refine ⟨?_, hs.2.2.1⟩
  have hsum :
      initSt.propAcc96 +
        (∑ j ∈ Finset.range steps,
          4 * (innerEtaHi64.getD (nStart + j - 1) 0) * (outerGershColNormHi32.getD (nStart + j) 0)) =
      ∑ i ∈ Finset.range (aPrev + steps), innerPropTerm (1 + i) := by
    subst haPrev
    exact cat_innerPropTerm hprev_prop
  have htot := hs.2.1.trans hsum
  exact htot ▸ hbd_end

private lemma slice14_certified :
    (∑ i ∈ Finset.range (594 + 38), innerPropTerm (1 + i)) * 100000000 ≤ 11 * 2 ^ 96 ∧
    (∀ j < 38,
      (∑ k ∈ Finset.range 2944,
        ‖innerExactComplex (595 + j) k - innerQuantComplex (595 + j) k‖ ^ 2) ≤
      ((innerEtaHi64.getD (595 + j - 1) 0 : ℝ) / (2 : ℝ) ^ 64) ^ 2) :=
  certifyInnerEndSlice 5344 14 (by decide) (by decide) (by decide) (by decide)
    38 595 594 (by decide) (by decide) rfl innerCheckpointHighMid
    innerHighBandwidthUpper_ok
    (slice13_certified.2.2 (by decide)) prop_up_to_594

lemma allInnerStages_certified :
    (∀ n ∈ Finset.Icc 1 632,
      (∑ k ∈ Finset.range 2944, ‖innerExactComplex n k - innerQuantComplex n k‖ ^ 2) ≤
        ((innerEtaHi64.getD (n - 1) 0 : ℝ) / (2 : ℝ) ^ 64) ^ 2) ∧
    (∑ n ∈ Finset.Icc 1 632,
      4 * (innerEtaHi64.getD (n - 1) 0) * (outerGershColNormHi32.getD n 0)) *
        100000000 ≤ 11 * 2 ^ 96 := by
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨hn1, hn632⟩ := Finset.mem_Icc.mp hn
    by_cases h480 : n ≤ 480
    · exact innerStages_1_to_10_certified.1 n (Finset.mem_Icc.mpr ⟨hn1, h480⟩)
    · by_cases h518 : n < 519
      · have h := slice11_certified.2.1 (n - 481) (by omega_safe)
        rwa [show 481 + (n - 481) = n by omega_safe] at h
      · by_cases h556 : n < 557
        · have h := slice12_certified.2.1 (n - 519) (by omega_safe)
          rwa [show 519 + (n - 519) = n by omega_safe] at h
        · by_cases h594 : n < 595
          · have h := slice13_certified.2.1 (n - 557) (by omega_safe)
            rwa [show 557 + (n - 557) = n by omega_safe] at h
          · have h := slice14_certified.2 (n - 595) (by omega_safe)
            rwa [show 595 + (n - 595) = n by omega_safe] at h
  · have hicc_eq :
        (∑ n ∈ Finset.Icc 1 632, innerPropTerm n) =
          ∑ i ∈ Finset.range 632, innerPropTerm (1 + i) := by
      refine Finset.sum_bij (fun n _ => n - 1)
        (fun n hn => by have := Finset.mem_Icc.mp hn; exact Finset.mem_range.mpr (by omega_safe))
        (fun a ha b hb h => by have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega_safe)
        (fun i hi => ⟨1 + i, Finset.mem_Icc.mpr ⟨by omega_safe, by have := Finset.mem_range.mp hi; omega_safe⟩, by omega_safe⟩)
        (fun n hn => by have := Finset.mem_Icc.mp hn; exact congrArg innerPropTerm (by omega_safe))
    have hdef : (∑ n ∈ Finset.Icc 1 632,
        4 * (innerEtaHi64.getD (n - 1) 0) * (outerGershColNormHi32.getD n 0)) =
        ∑ n ∈ Finset.Icc 1 632, innerPropTerm n :=
      Finset.sum_congr rfl (fun _ _ => rfl)
    have h14 := slice14_certified.1
    have h632 : 594 + 38 = 632 := by decide
    rw [h632] at h14
    rwa [hdef, hicc_eq]

end

end TruthMines.RealGrothendieckConstant
