import TruthMines.RealGrothendieckConstant.InnerWaveHermiteStepSoundness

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


def innerPropTerm (n : ℕ) : ℕ :=
  4 * (innerEtaHi64.getD (n - 1) 0) * (outerGershColNormHi32.getD n 0)

lemma runInnerFastSliceCPS_eq {α : Type} (mBuf depthL steps nStart : ℕ)
    (initFn : InnerFastStage → InnerWaveState) (k : InnerWaveState → α) :
    runInnerFastSliceCPS mBuf depthL steps nStart initFn k =
      let fst := mkInnerFastStageVal mBuf depthL innerSeedE1Twos321
      k (runInnerStageStepsFast fst innerSeedErrE1 steps nStart
          (allInnerEvenRows36.drop nStart) (allInnerOddRows36.drop nStart)
          (innerEtaHi64.drop (nStart - 1)) (outerGershColNormHi32.drop nStart) (initFn fst)) := by
  simp (config := { dsimp := false }) only [runInnerFastSliceCPS, withStrictFastStage_eq,
    withStrictList_eq, withStrictInnerWaveState_eq, dropStrict_eq_drop]

lemma unpackInnerFastSlice {mBuf depthL steps nStart : ℕ}
    {initFn : InnerFastStage → InnerWaveState} {ckpt : InnerWaveState}
    (h : runInnerFastSliceCPS mBuf depthL steps nStart initFn (fun sEnd => sEnd == ckpt) = true) :
    let fst := mkInnerFastStageVal mBuf depthL innerSeedE1Twos321
    runInnerStageStepsFast fst innerSeedErrE1 steps nStart
      (allInnerEvenRows36.drop nStart) (allInnerOddRows36.drop nStart)
      (innerEtaHi64.drop (nStart - 1)) (outerGershColNormHi32.drop nStart) (initFn fst) = ckpt := by
  rw [runInnerFastSliceCPS_eq] at h
  exact beq_iff_eq.mp h

private lemma back_ok_steps {fst : InnerFastStage} :
    ∀ {s n : ℕ} {a b c d : List ℕ} {st0 : InnerWaveState},
      (runInnerStageStepsFast fst innerSeedErrE1 s n a b c d st0).okAll = true →
      st0.okAll = true
  | 0, _, _, _, _, _, _, hok => hok
  | s + 1, n, a, b, c, d, st0, hok => by
      simp (config := { dsimp := false }) only [runInnerStageStepsFast, withStrictInnerWaveState_eq,
        withStrictNat_eq, withStrictList_eq] at hok
      have h1 := back_ok_steps hok
      simp (config := { dsimp := false }) only [innerFastOneStep] at h1
      by_cases hp : (st0.okAll && fst.tilesOk) = true
      · exact (Bool.and_eq_true _ _ |>.mp hp).1
      · have hnp : (!(st0.okAll && fst.tilesOk)) = true := by
          cases hb : (st0.okAll && fst.tilesOk)
          · rfl
          · exfalso; exact hp hb
        simp (config := { dsimp := false }) only [hnp, ↓reduceIte, Bool.false_eq_true] at h1

lemma cat_innerPropTerm {acc a k : ℕ}
    (hacc : acc = ∑ i ∈ Finset.range a, innerPropTerm (1 + i)) :
    acc + (∑ j ∈ Finset.range k, innerPropTerm (a + 1 + j)) =
      ∑ i ∈ Finset.range (a + k), innerPropTerm (1 + i) := by
  rw [hacc, Finset.sum_range_add]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => ?_)
  exact congrArg innerPropTerm (by omega_safe)

private def endBoundPred (sEnd : InnerWaveState) : Bool :=
  Bool.and sEnd.okAll
    (@Decidable.decide (sEnd.propAcc96 * 100000000 ≤ 11 * (1 <<< 96))
      (Nat.decLe (sEnd.propAcc96 * 100000000) (11 * (1 <<< 96))))

private lemma extract_end_ok_and_bd {s : InnerWaveState}
    (h : endBoundPred s = true) :
    s.okAll = true ∧ s.propAcc96 * 100000000 ≤ 11 * 2 ^ 96 := by
  unfold endBoundPred at h
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨hok, hbd⟩
  refine ⟨hok, ?_⟩
  have hle : s.propAcc96 * 100000000 ≤ 11 * (1 <<< 96) :=
    @of_decide_eq_true _ (Nat.decLe _ _) hbd
  have hpow : (1 <<< 96 : ℕ) = 2 ^ 96 := by decide
  rwa [hpow] at hle

attribute [local irreducible] runInnerStageStepsFast in
lemma innerEndSlice_ok_and_bd :
    let sEnd := runInnerStageStepsFast (mkInnerFastStageVal 5344 14 innerSeedE1Twos321)
      innerSeedErrE1 38 595 (allInnerEvenRows36.drop 595) (allInnerOddRows36.drop 595)
      (innerEtaHi64.drop 594) (outerGershColNormHi32.drop 595) innerCheckpointHighMid
    sEnd.okAll = true ∧ sEnd.propAcc96 * 100000000 ≤ 11 * 2 ^ 96 := by
  have h : runInnerFastSliceCPS 5344 14 38 595 (fun _ => innerCheckpointHighMid) endBoundPred = true :=
    innerHighBandwidthUpper_ok
  rw [runInnerFastSliceCPS_eq] at h
  exact extract_end_ok_and_bd h

attribute [local irreducible] runInnerStageStepsFast in
lemma hok_ckpt13 : innerCheckpointHighMid.okAll = true := back_ok_steps innerEndSlice_ok_and_bd.1

attribute [local irreducible] runInnerStageStepsFast in
lemma hok_ckpt12 : innerCheckpointUpperMidTop.okAll = true :=
  back_ok_steps ((unpackInnerFastSlice innerHighBandwidthLower_ok).symm ▸ hok_ckpt13)

attribute [local irreducible] runInnerStageStepsFast in
lemma hok_ckpt11 : innerCheckpointUpperMidCore.okAll = true :=
  back_ok_steps ((unpackInnerFastSlice innerUpperMidUpper_ok).symm ▸ hok_ckpt12)

attribute [local irreducible] runInnerStageStepsFast in
lemma hok_ckpt10 : innerCheckpointMidTop.okAll = true :=
  (back_ok_steps ((unpackInnerFastSlice innerUpperMidLower_ok).symm ▸ hok_ckpt11) :
    ({ innerCheckpointMidTop with
       curMod := liftInnerStageMod innerCheckpointMidTop.curMod 4096
         (mkInnerFastStageVal 5344 14 innerSeedE1Twos321).base }).okAll = true)

attribute [local irreducible] runInnerStageStepsFast in
lemma hok_ckpt9 : innerCheckpointMidCore.okAll = true :=
  back_ok_steps ((unpackInnerFastSlice innerMidCarrierUpper_ok).symm ▸ hok_ckpt10)

attribute [local irreducible] runInnerStageStepsFast in
lemma hok_ckpt8 : innerCheckpointLowerMidTop.okAll = true :=
  back_ok_steps ((unpackInnerFastSlice innerMidCarrierLower_ok).symm ▸ hok_ckpt9)

attribute [local irreducible] runInnerStageStepsFast in
lemma hok_ckpt7 : innerCheckpointLowerMidMid.okAll = true :=
  back_ok_steps ((unpackInnerFastSlice innerLowerMidCrest_ok).symm ▸ hok_ckpt8)

attribute [local irreducible] runInnerStageStepsFast in
lemma hok_ckpt6 : innerCheckpointLowTop.okAll = true :=
  back_ok_steps ((unpackInnerFastSlice innerLowerMidBase_ok).symm ▸ hok_ckpt7)

attribute [local irreducible] runInnerStageStepsFast in
lemma hok_ckpt5 : innerCheckpointLowMid.okAll = true :=
  (back_ok_steps ((unpackInnerFastSlice innerLowCarrierUpper_ok).symm ▸ hok_ckpt6) :
    ({ innerCheckpointLowMid with
       curMod := liftInnerStageMod innerCheckpointLowMid.curMod 2048
         (mkInnerFastStageVal 4096 14 innerSeedE1Twos321).base }).okAll = true)

attribute [local irreducible] runInnerStageStepsFast in
lemma hok_ckpt4 : innerCheckpointSubharmonicTop.okAll = true :=
  back_ok_steps ((unpackInnerFastSlice innerLowCarrierLower_ok).symm ▸ hok_ckpt5)

attribute [local irreducible] runInnerStageStepsFast in
lemma hok_ckpt3 : innerCheckpointSubharmonicMid.okAll = true :=
  back_ok_steps ((unpackInnerFastSlice innerSubharmonicUpper_ok).symm ▸ hok_ckpt4)

attribute [local irreducible] runInnerStageStepsFast in
lemma hok_ckpt2 : innerCheckpointFundamentalTop.okAll = true :=
  (back_ok_steps ((unpackInnerFastSlice innerSubharmonicLower_ok).symm ▸ hok_ckpt3) :
    ({ innerCheckpointFundamentalTop with
       curMod := liftInnerStageMod innerCheckpointFundamentalTop.curMod 1024
         (mkInnerFastStageVal 2048 13 innerSeedE1Twos321).base }).okAll = true)

attribute [local irreducible] runInnerStageStepsFast in
lemma hok_ckpt1 : innerCheckpointFundamentalMid.okAll = true :=
  back_ok_steps ((unpackInnerFastSlice innerFundamentalUpper_ok).symm ▸ hok_ckpt2)

def InnerSliceCert (mBuf steps nStart prevProp : ℕ) (ckpt : InnerWaveState) : Prop :=
  ckpt.propAcc96 = prevProp + ∑ j ∈ Finset.range steps, innerPropTerm (nStart + j) ∧
  (∀ j < steps,
    (∑ k ∈ Finset.range 2944,
      ‖innerExactComplex (nStart + j) k - innerQuantComplex (nStart + j) k‖ ^ 2) ≤
    ((innerEtaHi64.getD (nStart + j - 1) 0 : ℝ) / (2 : ℝ) ^ 64) ^ 2) ∧
  (nStart + steps ≤ 632 →
    ∀ y : ℝ,
      ‖evalLaurentInnerC mBuf (unbiasTwosInner mBuf ckpt.curMod) y -
        Complex.exp ((((((nStart + steps : ℕ) : ℝ) / 4) * innerPeriodicWave y : ℝ) : ℂ) * Complex.I)‖ ≤
      (ckpt.errCur : ℝ) / (2 : ℝ) ^ 64)

attribute [local irreducible] runInnerStageStepsFast in
lemma certifyInnerSlice (mBuf depthL : ℕ)
    (hm_lo : 512 ≤ mBuf) (hm_hi : mBuf ≤ 5344)
    (hpow : 2 * mBuf + 1 ≤ 2 ^ depthL) (hdepth : depthL ≤ 14)
    (steps nStart : ℕ) (hn1 : 1 ≤ nStart) (hnhi : nStart + steps ≤ 633)
    (initFn : InnerFastStage → InnerWaveState) (ckpt : InnerWaveState)
    (hslice : runInnerFastSliceCPS mBuf depthL steps nStart initFn (fun sEnd => sEnd == ckpt) = true)
    (hok : ckpt.okAll = true)
    (hinit : ∀ y : ℝ,
      ‖evalLaurentInnerC mBuf
          (unbiasTwosInner mBuf (initFn (mkInnerFastStageVal mBuf depthL innerSeedE1Twos321)).curMod) y -
        Complex.exp ((((((nStart : ℕ) : ℝ) / 4) * innerPeriodicWave y : ℝ) : ℂ) * Complex.I)‖ ≤
      ((initFn (mkInnerFastStageVal mBuf depthL innerSeedE1Twos321)).errCur : ℝ) / (2 : ℝ) ^ 64) :
    ckpt.propAcc96 =
      (initFn (mkInnerFastStageVal mBuf depthL innerSeedE1Twos321)).propAcc96 +
        ∑ j ∈ Finset.range steps, innerPropTerm (nStart + j) ∧
    (∀ j < steps,
      (∑ k ∈ Finset.range 2944,
        ‖innerExactComplex (nStart + j) k - innerQuantComplex (nStart + j) k‖ ^ 2) ≤
      ((innerEtaHi64.getD (nStart + j - 1) 0 : ℝ) / (2 : ℝ) ^ 64) ^ 2) ∧
    (nStart + steps ≤ 632 →
      ∀ y : ℝ,
        ‖evalLaurentInnerC mBuf (unbiasTwosInner mBuf ckpt.curMod) y -
          Complex.exp ((((((nStart + steps : ℕ) : ℝ) / 4) * innerPeriodicWave y : ℝ) : ℂ) * Complex.I)‖ ≤
        (ckpt.errCur : ℝ) / (2 : ℝ) ^ 64) := by
  have heq := unpackInnerFastSlice hslice
  have hs := runInnerStageStepsFast_sound mBuf depthL hm_lo hm_hi hpow hdepth
    steps nStart (initFn (mkInnerFastStageVal mBuf depthL innerSeedE1Twos321))
    hn1 hnhi hinit (heq.symm ▸ hok)
  rw [heq] at hs
  exact ⟨hs.2.1, hs.2.2.1, hs.2.2.2⟩

lemma liftInnerCurBound (mOld mNew depthNew nStart : ℕ)
    (hm : mOld ≤ mNew) (hhi : mNew ≤ 5344)
    (curMod errCur : ℕ)
    (hcur : ∀ y : ℝ,
      ‖evalLaurentInnerC mOld (unbiasTwosInner mOld curMod) y -
        Complex.exp ((((((nStart : ℕ) : ℝ) / 4) * innerPeriodicWave y : ℝ) : ℂ) * Complex.I)‖ ≤
      (errCur : ℝ) / (2 : ℝ) ^ 64) :
    ∀ y : ℝ,
      ‖evalLaurentInnerC mNew
          (unbiasTwosInner mNew
            (liftInnerStageMod curMod mOld (mkInnerFastStageVal mNew depthNew innerSeedE1Twos321).base)) y -
        Complex.exp ((((((nStart : ℕ) : ℝ) / 4) * innerPeriodicWave y : ℝ) : ℂ) * Complex.I)‖ ≤
      (errCur : ℝ) / (2 : ℝ) ^ 64 := by
  intro y
  rw [(mkInnerFastStage_tiles_sound mNew depthNew innerSeedE1Twos321).1,
    liftInnerStageMod_sound curMod mOld mNew depthNew hm hhi y]
  exact hcur y

private lemma hinit_slice1 : ∀ y : ℝ,
    ‖evalLaurentInnerC 1024
        (unbiasTwosInner 1024
          (liftInnerStageMod innerSeedE1Twos321 160
            (mkInnerFastStageVal 1024 12 innerSeedE1Twos321).base)) y -
      Complex.exp ((((((1 : ℕ) : ℝ) / 4) * innerPeriodicWave y : ℝ) : ℂ) * Complex.I)‖ ≤
    (innerSeedErrE1 : ℝ) / (2 : ℝ) ^ 64 := by
  refine liftInnerCurBound 160 1024 12 1 (by decide) (by decide) innerSeedE1Twos321 innerSeedErrE1 ?_
  intro y
  have h0 := innerSeedFirst_certified y
  have hexp : (((innerPeriodicWave y / 4 : ℝ) : ℂ) * Complex.I) =
      ((((((1 : ℕ) : ℝ) / 4) * innerPeriodicWave y : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rwa [← hexp]

private lemma slice1_certified : InnerSliceCert 1024 48 1 0 innerCheckpointFundamentalMid :=
  certifyInnerSlice 1024 12 (by decide) (by decide) (by decide) (by decide)
    48 1 (by decide) (by decide)
    (fun fst => { curMod := liftInnerStageMod innerSeedE1Twos321 160 fst.base,
                  errCur := innerSeedErrE1, propAcc96 := 0, okAll := true })
    innerCheckpointFundamentalMid innerFundamentalLower_ok hok_ckpt1 hinit_slice1

private lemma slice2_certified : InnerSliceCert 1024 48 49 innerCheckpointFundamentalMid.propAcc96 innerCheckpointFundamentalTop :=
  certifyInnerSlice 1024 12 (by decide) (by decide) (by decide) (by decide)
    48 49 (by decide) (by decide)
    (fun _ => innerCheckpointFundamentalMid)
    innerCheckpointFundamentalTop innerFundamentalUpper_ok hok_ckpt2
    (slice1_certified.2.2 (by decide))

private lemma slice3_certified : InnerSliceCert 2048 43 97 innerCheckpointFundamentalTop.propAcc96 innerCheckpointSubharmonicMid :=
  certifyInnerSlice 2048 13 (by decide) (by decide) (by decide) (by decide)
    43 97 (by decide) (by decide)
    (fun fst => { innerCheckpointFundamentalTop with
                  curMod := liftInnerStageMod innerCheckpointFundamentalTop.curMod 1024 fst.base })
    innerCheckpointSubharmonicMid innerSubharmonicLower_ok hok_ckpt3
    (liftInnerCurBound 1024 2048 13 97 (by decide) (by decide) _ _ (slice2_certified.2.2 (by decide)))

private lemma slice4_certified : InnerSliceCert 2048 43 140 innerCheckpointSubharmonicMid.propAcc96 innerCheckpointSubharmonicTop :=
  certifyInnerSlice 2048 13 (by decide) (by decide) (by decide) (by decide)
    43 140 (by decide) (by decide)
    (fun _ => innerCheckpointSubharmonicMid)
    innerCheckpointSubharmonicTop innerSubharmonicUpper_ok hok_ckpt4
    (slice3_certified.2.2 (by decide))

private lemma slice5_certified : InnerSliceCert 2048 42 183 innerCheckpointSubharmonicTop.propAcc96 innerCheckpointLowMid :=
  certifyInnerSlice 2048 13 (by decide) (by decide) (by decide) (by decide)
    42 183 (by decide) (by decide)
    (fun _ => innerCheckpointSubharmonicTop)
    innerCheckpointLowMid innerLowCarrierLower_ok hok_ckpt5
    (slice4_certified.2.2 (by decide))

lemma innerStages_1_to_5_certified :
    (∀ n ∈ Finset.Icc 1 224,
      (∑ k ∈ Finset.range 2944, ‖innerExactComplex n k - innerQuantComplex n k‖ ^ 2) ≤
        ((innerEtaHi64.getD (n - 1) 0 : ℝ) / (2 : ℝ) ^ 64) ^ 2) ∧
    innerCheckpointLowMid.propAcc96 = ∑ i ∈ Finset.range 224, innerPropTerm (1 + i) ∧
    (∀ y : ℝ,
      ‖evalLaurentInnerC 2048 (unbiasTwosInner 2048 innerCheckpointLowMid.curMod) y -
        Complex.exp ((((((225 : ℕ) : ℝ) / 4) * innerPeriodicWave y : ℝ) : ℂ) * Complex.I)‖ ≤
      (innerCheckpointLowMid.errCur : ℝ) / (2 : ℝ) ^ 64) := by
  refine ⟨fun n hn => ?_, ?_, slice5_certified.2.2 (by decide)⟩
  · obtain ⟨hn1, hn224⟩ := Finset.mem_Icc.mp hn
    by_cases h48 : n < 49
    · have h := slice1_certified.2.1 (n - 1) (by omega_safe)
      rwa [show 1 + (n - 1) = n by omega_safe] at h
    · by_cases h96 : n < 97
      · have h := slice2_certified.2.1 (n - 49) (by omega_safe)
        rwa [show 49 + (n - 49) = n by omega_safe] at h
      · by_cases h139 : n < 140
        · have h := slice3_certified.2.1 (n - 97) (by omega_safe)
          rwa [show 97 + (n - 97) = n by omega_safe] at h
        · by_cases h182 : n < 183
          · have h := slice4_certified.2.1 (n - 140) (by omega_safe)
            rwa [show 140 + (n - 140) = n by omega_safe] at h
          · have h := slice5_certified.2.1 (n - 183) (by omega_safe)
            rwa [show 183 + (n - 183) = n by omega_safe] at h
  · have p0 : (0 : ℕ) = ∑ i ∈ Finset.range 0, innerPropTerm (1 + i) := by simp
    have p1 := slice1_certified.1.trans (cat_innerPropTerm (a := 0) (k := 48) p0)
    have p2 := slice2_certified.1.trans (cat_innerPropTerm (a := 48) (k := 48) p1)
    have p3 := slice3_certified.1.trans (cat_innerPropTerm (a := 96) (k := 43) p2)
    have p4 := slice4_certified.1.trans (cat_innerPropTerm (a := 139) (k := 43) p3)
    exact slice5_certified.1.trans (cat_innerPropTerm (a := 182) (k := 42) p4)

end

end TruthMines.RealGrothendieckConstant
