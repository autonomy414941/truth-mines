import TruthMines.RealGrothendieckConstant.InnerWaveHermiteNextTail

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
  mkInnerPowerStageCPS mkInnerFastStageVal unbiasTwosInner repLimbMaskStrict

private lemma natLimb_shr_mul (w u k i : ℕ) :
    natLimb w (u >>> (k * w)) i = natLimb w u (k + i) := by
  rw [nat_shiftRight_eq_div_pow, mul_comm k w, pow_mul, natLimb_div_pow_mul]

lemma central_shr_extract (mBuf : ℕ) (hm_lo : 512 ≤ mBuf) (hm_hi : mBuf ≤ 5344)
    (uAll uE1 uP maskL rHalfL kShiftL : ℕ)
    (hmaskL : maskL = 2 ^ ((2 * mBuf + 1) * 160) - 1)
    (hrHalfL : rHalfL = repLimbMaskStrict (2 * mBuf + 1) 160 (1 <<< 63))
    (hkShiftL : kShiftL = repLimbMaskStrict (2 * mBuf + 1) 160 ((1 <<< 96) - 1))
    (hP_bd : ∀ k < (2 * mBuf + 1) + 320, |nextPolyProdCoeff (2 * mBuf + 1) uAll uE1 k| < 2 ^ 137)
    (huP_limb : ∀ k < (2 * mBuf + 1) + 320,
      natLimb 160 uP k = (nextPolyProdCoeff (2 * mBuf + 1) uAll uE1 k + 2 ^ 158).toNat) :
    (((((uP >>> (160 * 160)) &&& maskL) + rHalfL) >>> 64) &&& kShiftL) =
      ∑ i ∈ Finset.range (2 * mBuf + 1),
        (((nextPolyProdCoeff (2 * mBuf + 1) uAll uE1 (160 + i) + 2 ^ 158).toNat + 2 ^ 63) / 2 ^ 64) *
          (2 ^ 160) ^ i := by
  set lBuf := 2 * mBuf + 1
  set lProd := lBuf + 320
  have hcentralU_eq : ((uP >>> (160 * 160)) &&& maskL) =
      ∑ i ∈ Finset.range lBuf, (nextPolyProdCoeff lBuf uAll uE1 (160 + i) + 2 ^ 158).toNat * (2 ^ 160) ^ i := by
    have hlt_c : ((uP >>> (160 * 160)) &&& maskL) < 2 ^ (lBuf * 160) := by
      rw [hmaskL, nat_and_two_pow_sub_one]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
    rw [nat_eq_sum_natLimb 160 lBuf _ hlt_c]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_lt := Finset.mem_range.mp hi
    rw [hmaskL, nat_and_two_pow_sub_one, natLimb_mod_pow 160 lBuf _ i (by decide) hi_lt,
      natLimb_shr_mul 160 uP 160 i,
      huP_limb (160 + i) (by dsimp only [lProd, lBuf] at hi_lt ⊢; omega_safe)]
  rw [hcentralU_eq, hrHalfL, hkShiftL, repLimbMaskStrict_eq, repLimbMaskStrict_eq,
    show (1 <<< 63 : ℕ) = 2 ^ 63 by simp [Nat.shiftLeft_eq],
    show (1 <<< 96) - 1 = 2 ^ (160 - 64) - 1 by norm_num [Nat.shiftLeft_eq],
    repLimbMask_eq_sum lBuf 160 (2 ^ 63) (by dsimp only [lBuf]; omega_safe) (by norm_num),
    ← Finset.sum_add_distrib]
  have hadd_in :
      (∑ x ∈ Finset.range lBuf,
        ((nextPolyProdCoeff lBuf uAll uE1 (160 + x) + 2 ^ 158).toNat * (2 ^ 160) ^ x + 2 ^ 63 * (2 ^ 160) ^ x)) =
      ∑ x ∈ Finset.range lBuf,
        ((nextPolyProdCoeff lBuf uAll uE1 (160 + x) + 2 ^ 158).toNat + 2 ^ 63) * (2 ^ 160) ^ x :=
    Finset.sum_congr rfl fun x _ => (add_mul _ _ _).symm
  rw [hadd_in]
  exact swarParallelShr_eq_sum lBuf 160 64 (by dsimp only [lBuf]; omega_safe) (by decide) _
    (fun i hi => by
      set P := nextPolyProdCoeff lBuf uAll uE1 (160 + i)
      have hp : |P| < 2 ^ 137 := hP_bd (160 + i) (by dsimp only [lProd, lBuf] at hi ⊢; omega_safe)
      have h1 : -|P| ≤ P := neg_abs_le P
      have h2 : P ≤ |P| := le_abs_self P
      clear_value P
      have hnn : 0 ≤ P + 2 ^ 158 := by linarith only [hp, h1]
      have hlt_z : (((P + 2 ^ 158).toNat + 2 ^ 63 : ℕ) : ℤ) < (2 ^ 160 : ℤ) := by
        rw [Nat.cast_add, Int.toNat_of_nonneg hnn, show ((2 ^ 63 : ℕ) : ℤ) = 2 ^ 63 by rfl]
        linarith only [hp, h2]
      exact_mod_cast hlt_z)

end

end TruthMines.RealGrothendieckConstant
