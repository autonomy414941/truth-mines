import TruthMines.RealGrothendieckConstant.InnerWaveHermiteNextRaw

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

lemma swar_tail_extract (mBuf : ℕ) (hm_lo : 512 ≤ mBuf)
    (uAll uE1 uP : ℕ) (specTail : SwarSumSpec) (maskTail lBuf_st : ℕ)
    (hlBuf_eq : lBuf_st = 2 * mBuf + 1)
    (hspecTail : specTail = mkSwarSumSpec 160 160 158 8)
    (hmaskTail : maskTail = 2 ^ (160 * 160) - 1)
    (hP_bd : ∀ k < (2 * mBuf + 1) + 320, |nextPolyProdCoeff (2 * mBuf + 1) uAll uE1 k| < 2 ^ 137)
    (huP_limb : ∀ k < (2 * mBuf + 1) + 320,
      natLimb 160 uP k = (nextPolyProdCoeff (2 * mBuf + 1) uAll uE1 k + 2 ^ 158).toNat)
    (hgTail : (swarSumAbsCPS specTail (uP &&& maskTail) (fun g _ => g) &&
      swarSumAbsCPS specTail (uP >>> ((160 + lBuf_st) * 160)) (fun g _ => g)) = true) :
    swarSumAbsCPS specTail (uP &&& maskTail) (fun _ s => s) =
      ∑ k ∈ Finset.range 160, (nextPolyProdCoeff (2 * mBuf + 1) uAll uE1 k).natAbs ∧
    swarSumAbsCPS specTail (uP >>> ((160 + lBuf_st) * 160)) (fun _ s => s) =
      ∑ k ∈ Finset.range 160, (nextPolyProdCoeff (2 * mBuf + 1) uAll uE1 (160 + (2 * mBuf + 1) + k)).natAbs := by
  simp only [swarSumAbsCPS_eq, hspecTail, Bool.and_eq_true] at hgTail ⊢
  set lBuf := 2 * mBuf + 1
  set lProd := lBuf + 320
  constructor
  · obtain ⟨_, hsum⟩ := swarSumAbs_sound 160 160 158 8 (uP &&& maskTail)
      (by decide) (by decide) (by decide) (by decide) (by decide) hgTail.1
    rw [hsum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_lt := Finset.mem_range.mp hk
    rw [hmaskTail, nat_and_two_pow_sub_one, natLimb_mod_pow 160 160 uP k (by decide) hk_lt,
      huP_limb k (by dsimp only [lProd, lBuf]; omega_safe)]
    have hp := hP_bd k (by dsimp only [lProd, lBuf]; omega_safe)
    have hneg_a := neg_abs_le (nextPolyProdCoeff lBuf uAll uE1 k)
    rw [Int.toNat_of_nonneg (by linarith only [hp, hneg_a]), show ((2 ^ 158 : ℕ) : ℤ) = 2 ^ 158 by rfl,
      add_sub_cancel_right]
  · obtain ⟨_, hsum⟩ := swarSumAbs_sound 160 160 158 8 (uP >>> ((160 + lBuf_st) * 160))
      (by decide) (by decide) (by decide) (by decide) (by decide) hgTail.2
    rw [hsum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_lt := Finset.mem_range.mp hk
    rw [hlBuf_eq, nat_shiftRight_eq_div_pow, mul_comm (160 + lBuf) 160, pow_mul,
      natLimb_div_pow_mul, huP_limb (160 + lBuf + k) (by dsimp only [lProd, lBuf]; omega_safe)]
    have hp := hP_bd (160 + lBuf + k) (by dsimp only [lProd, lBuf]; omega_safe)
    have hneg_a := neg_abs_le (nextPolyProdCoeff lBuf uAll uE1 (160 + lBuf + k))
    rw [Int.toNat_of_nonneg (by linarith only [hp, hneg_a]), show ((2 ^ 158 : ℕ) : ℤ) = 2 ^ 158 by rfl,
      add_sub_cancel_right]

end

end TruthMines.RealGrothendieckConstant
