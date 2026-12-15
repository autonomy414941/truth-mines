import TruthMines.RealGrothendieckConstant.InnerWaveHermiteNextRound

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
  mkInnerPowerStageCPS mkInnerFastStageVal unbiasTwosInner

lemma innerFast_next_mod_extract (mBuf depthL e1Twos321 : ℕ)
    (hm_lo : 512 ≤ mBuf) (hm_hi : mBuf ≤ 5344)
    (hgE1 : swarGuardOk (mkSwarSumSpec 321 160 158 9) (unbiasTwosInner 160 e1Twos321) = true)
    (hw1E1_lt : swarSumAbs (mkSwarSumSpec 321 160 158 9) (unbiasTwosInner 160 e1Twos321) < 2 ^ 66)
    (curMod w1N : ℕ)
    (hw1_lt : w1N < 2 ^ 71)
    (huAll_lt : unbiasTwosInner mBuf curMod < 2 ^ ((2 * mBuf + 1) * 160))
    (hw1_eq : w1N = ∑ i ∈ Finset.range (2 * mBuf + 1),
      (biasedLimbInner (unbiasTwosInner mBuf curMod) i).natAbs) :
    let fst := mkInnerFastStageVal mBuf depthL e1Twos321
    let st := fst.base
    let uAll := unbiasTwosInner mBuf curMod
    let uE1 := unbiasTwosInner 160 e1Twos321
    let curNeg := uAll < st.biasL
    let curMag := if curNeg then st.biasL - uAll else uAll - st.biasL
    let magProd := (curMag * fst.e1Mag) &&& st.maskP
    let rawP := if curNeg != fst.e1Neg then (st.modP - magProd) &&& st.maskP else magProd
    let uP := (rawP + st.biasP) &&& st.maskP
    let uTLo := uP &&& st.maskTail
    let uTHi := uP >>> ((160 + st.lBuf) * 160)
    let gTLo := swarSumAbsCPS st.specTail uTLo (fun g _ => g)
    let tailLo := swarSumAbsCPS st.specTail uTLo (fun _ s => s)
    let gTHi := swarSumAbsCPS st.specTail uTHi (fun g _ => g)
    let tailHi := swarSumAbsCPS st.specTail uTHi (fun _ s => s)
    let centralU := (uP >>> (160 * 160)) &&& st.maskL
    let nxtSh := ((centralU + st.rHalfL) >>> 64) &&& st.kShiftL
    let nxtM := (nxtSh + st.modL - st.bAfterL) &&& st.maskL
    (gTLo && gTHi) = true →
      tailLo = ∑ k ∈ Finset.range 160, (nextPolyProdCoeff (2 * mBuf + 1) uAll uE1 k).natAbs ∧
      tailHi = ∑ k ∈ Finset.range 160, (nextPolyProdCoeff (2 * mBuf + 1) uAll uE1 (160 + (2 * mBuf + 1) + k)).natAbs ∧
      (∀ i < 2 * mBuf + 1,
        |nextPolyRoundCoeff (2 * mBuf + 1) uAll uE1 i * 2 ^ 64 -
          nextPolyProdCoeff (2 * mBuf + 1) uAll uE1 (160 + i)| ≤ 2 ^ 63 ∧
        |nextPolyRoundCoeff (2 * mBuf + 1) uAll uE1 i| < 2 ^ 80) ∧
      unbiasTwosInner mBuf nxtM =
        ∑ i ∈ Finset.range (2 * mBuf + 1),
          (nextPolyRoundCoeff (2 * mBuf + 1) uAll uE1 i + 2 ^ 158).toNat * (2 ^ 160) ^ i := by
  intro fst st uAll uE1 curNeg curMag magProd rawP uP uTLo uTHi gTLo tailLo gTHi tailHi
    centralU nxtSh nxtM hgTail
  have huP_pair :=
    innerFast_uP_limb mBuf depthL e1Twos321 hm_lo hm_hi hgE1 hw1E1_lt curMod w1N hw1_lt huAll_lt hw1_eq
  have hP_bd : ∀ k < (2 * mBuf + 1) + 320, |nextPolyProdCoeff (2 * mBuf + 1) uAll uE1 k| < 2 ^ 137 :=
    huP_pair.1
  have huP_limb : ∀ k < (2 * mBuf + 1) + 320,
      natLimb 160 uP k = (nextPolyProdCoeff (2 * mBuf + 1) uAll uE1 k + 2 ^ 158).toNat :=
    huP_pair.2
  clear huP_pair
  change (swarSumAbsCPS st.specTail (uP &&& st.maskTail) (fun g _ => g) &&
    swarSumAbsCPS st.specTail (uP >>> ((160 + st.lBuf) * 160)) (fun g _ => g)) = true at hgTail
  change swarSumAbsCPS st.specTail (uP &&& st.maskTail) (fun _ s => s) = _ ∧
    swarSumAbsCPS st.specTail (uP >>> ((160 + st.lBuf) * 160)) (fun _ s => s) = _ ∧
    _ ∧
    unbiasTwosInner mBuf
      (((((((uP >>> (160 * 160)) &&& st.maskL) + st.rHalfL) >>> 64) &&& st.kShiftL) + st.modL - st.bAfterL) &&& st.maskL) = _
  clear nxtM nxtSh centralU tailHi gTHi tailLo gTLo uTHi uTLo
  clear_value uP
  clear rawP magProd curMag curNeg
  have hst_eq : st = mkInnerPowerStageCPS mBuf depthL e1Twos321 id :=
    (mkInnerFastStage_tiles_sound mBuf depthL e1Twos321).1
  obtain ⟨_, hlBuf_eq, hmodL, hmaskL, _, hrHalfL, hkShiftL, hbAfterL, _, _, _, hspecTail, hmaskTail⟩ :=
    hst_eq ▸ mkInnerPowerStage_next_fields mBuf depthL e1Twos321
  have htail := swar_tail_extract mBuf hm_lo uAll uE1 uP st.specTail st.maskTail st.lBuf
    hlBuf_eq hspecTail hmaskTail hP_bd huP_limb hgTail
  have hQ_round := nextPolyRoundCoeff_bounds (2 * mBuf + 1) uAll uE1 hP_bd
  have hnxt := central_round_extract mBuf hm_lo hm_hi uAll uE1 uP st.modL st.maskL st.rHalfL st.kShiftL st.bAfterL
    hmodL hmaskL hrHalfL hkShiftL hbAfterL hP_bd huP_limb hQ_round
  exact ⟨htail.1, htail.2, hQ_round, hnxt⟩

end

end TruthMines.RealGrothendieckConstant
