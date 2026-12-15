import TruthMines.RealGrothendieckConstant.InnerWaveHermiteNextShr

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
  mkInnerPowerStageCPS mkInnerFastStageVal repLimbMaskStrict

lemma central_round_extract (mBuf : ℕ) (hm_lo : 512 ≤ mBuf) (hm_hi : mBuf ≤ 5344)
    (uAll uE1 uP modL maskL rHalfL kShiftL bAfterL : ℕ)
    (hmodL : modL = 2 ^ ((2 * mBuf + 1) * 160))
    (hmaskL : maskL = 2 ^ ((2 * mBuf + 1) * 160) - 1)
    (hrHalfL : rHalfL = repLimbMaskStrict (2 * mBuf + 1) 160 (1 <<< 63))
    (hkShiftL : kShiftL = repLimbMaskStrict (2 * mBuf + 1) 160 ((1 <<< 96) - 1))
    (hbAfterL : bAfterL = repLimbMaskStrict (2 * mBuf + 1) 160 (1 <<< 94))
    (hP_bd : ∀ k < (2 * mBuf + 1) + 320, |nextPolyProdCoeff (2 * mBuf + 1) uAll uE1 k| < 2 ^ 137)
    (huP_limb : ∀ k < (2 * mBuf + 1) + 320,
      natLimb 160 uP k = (nextPolyProdCoeff (2 * mBuf + 1) uAll uE1 k + 2 ^ 158).toNat)
    (hQ_round : ∀ i < 2 * mBuf + 1,
      |nextPolyRoundCoeff (2 * mBuf + 1) uAll uE1 i * 2 ^ 64 -
        nextPolyProdCoeff (2 * mBuf + 1) uAll uE1 (160 + i)| ≤ 2 ^ 63 ∧
      |nextPolyRoundCoeff (2 * mBuf + 1) uAll uE1 i| < 2 ^ 80) :
    unbiasTwosInner mBuf
      (((((((uP >>> (160 * 160)) &&& maskL) + rHalfL) >>> 64) &&& kShiftL) + modL - bAfterL) &&& maskL) =
    ∑ i ∈ Finset.range (2 * mBuf + 1),
      (nextPolyRoundCoeff (2 * mBuf + 1) uAll uE1 i + 2 ^ 158).toNat * (2 ^ 160) ^ i := by
  set lBuf := 2 * mBuf + 1
  have hnxtSh_eq := central_shr_extract mBuf hm_lo hm_hi uAll uE1 uP maskL rHalfL kShiftL
    hmaskL hrHalfL hkShiftL hP_bd huP_limb
  unfold unbiasTwosInner
  rw [hnxtSh_eq, hmodL, hmaskL, hbAfterL,
    show (1 <<< ((2 * mBuf + 1) * 160)) - 1 = 2 ^ (lBuf * 160) - 1 by
      dsimp only [lBuf]; simp [Nat.shiftLeft_eq],
    nat_and_two_pow_sub_one, nat_and_two_pow_sub_one]
  set target := ∑ i ∈ Finset.range lBuf, (nextPolyRoundCoeff lBuf uAll uE1 i + 2 ^ 158).toNat * (2 ^ 160) ^ i
  have htarget_lt : target < 2 ^ (lBuf * 160) := by
    refine sum_lt_pow_mul 160 lBuf _ fun i hi => ?_
    set Q := nextPolyRoundCoeff lBuf uAll uE1 i
    have hq : |Q| < 2 ^ 80 := (hQ_round i hi).2
    have h1 : -|Q| ≤ Q := neg_abs_le Q
    have h2 : Q ≤ |Q| := le_abs_self Q
    clear_value Q
    have hnn : 0 ≤ Q + 2 ^ 158 := by linarith only [hq, h1]
    have hlt_z : (((Q + 2 ^ 158).toNat : ℕ) : ℤ) < (2 ^ 160 : ℤ) := by
      rw [Int.toNat_of_nonneg hnn]; linarith only [hq, h2]
    exact_mod_cast hlt_z
  have hbAfter_sum : repLimbMaskStrict lBuf 160 (1 <<< 94) =
      ∑ i ∈ Finset.range lBuf, 2 ^ 94 * (2 ^ 160) ^ i := by
    rw [repLimbMaskStrict_eq, show (1 <<< 94 : ℕ) = 2 ^ 94 by simp [Nat.shiftLeft_eq],
      repLimbMask_eq_sum lBuf 160 (2 ^ 94) (by dsimp only [lBuf]; omega_safe) (by norm_num)]
  have hbiasL_sum : repLimbMaskStrict (2 * mBuf + 1) 160 (1 <<< 158) =
      ∑ i ∈ Finset.range lBuf, 2 ^ 158 * (2 ^ 160) ^ i := by
    dsimp only [lBuf]
    rw [repLimbMaskStrict_eq, show (1 <<< 158 : ℕ) = 2 ^ 158 by simp [Nat.shiftLeft_eq],
      repLimbMask_eq_sum (2 * mBuf + 1) 160 (2 ^ 158) (by omega_safe) (by norm_num)]
  have hbAfter_lt : repLimbMaskStrict lBuf 160 (1 <<< 94) < 2 ^ (lBuf * 160) := by
    rw [hbAfter_sum]; exact sum_lt_pow_mul 160 lBuf _ (fun _ _ => by norm_num)
  set sSh := ∑ i ∈ Finset.range lBuf,
    (((nextPolyProdCoeff lBuf uAll uE1 (160 + i) + 2 ^ 158).toNat + 2 ^ 63) / 2 ^ 64) * (2 ^ 160) ^ i
  rw [Nat.mod_add_mod]
  have hexact_eq :
      sSh + 2 ^ (lBuf * 160) - repLimbMaskStrict lBuf 160 (1 <<< 94) +
        repLimbMaskStrict (2 * mBuf + 1) 160 (1 <<< 158) =
      target + 2 ^ (lBuf * 160) := by
    have hz :
        (((sSh + 2 ^ (lBuf * 160) - repLimbMaskStrict lBuf 160 (1 <<< 94) +
          repLimbMaskStrict (2 * mBuf + 1) 160 (1 <<< 158) : ℕ) : ℤ)) =
        ((target + 2 ^ (lBuf * 160) : ℕ) : ℤ) := by
      rw [Nat.cast_add, Nat.cast_sub (le_trans (le_of_lt hbAfter_lt) (Nat.le_add_left _ _)),
        Nat.cast_add, Nat.cast_add]
      have hsum_eq :
          (sSh : ℤ) - (repLimbMaskStrict lBuf 160 (1 <<< 94) : ℤ) +
            (repLimbMaskStrict (2 * mBuf + 1) 160 (1 <<< 158) : ℤ) =
          (target : ℤ) := by
        dsimp only [sSh, target]
        rw [hbAfter_sum, hbiasL_sum]
        simp only [Nat.cast_sum, Nat.cast_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hq := (hQ_round i (Finset.mem_range.mp hi)).2
        have hneg_a := neg_abs_le (nextPolyRoundCoeff lBuf uAll uE1 i)
        rw [Int.toNat_of_nonneg (by linarith only [hq, hneg_a])]
        set D := (((nextPolyProdCoeff lBuf uAll uE1 (160 + i) + 2 ^ 158).toNat + 2 ^ 63) / 2 ^ 64 : ℕ)
        set B := (((2 ^ 160 : ℕ) : ℤ)) ^ i
        have hrc : nextPolyRoundCoeff lBuf uAll uE1 i = (D : ℤ) - 2 ^ 94 := rfl
        rw [hrc, show ((2 ^ 94 : ℕ) : ℤ) = 2 ^ 94 by rfl, show ((2 ^ 158 : ℕ) : ℤ) = 2 ^ 158 by rfl]
        clear_value D B
        ring
      clear_value sSh target
      linarith only [hsum_eq]
    exact_mod_cast hz
  rw [hexact_eq, Nat.add_mod_right, Nat.mod_eq_of_lt htarget_lt]

end

end TruthMines.RealGrothendieckConstant
