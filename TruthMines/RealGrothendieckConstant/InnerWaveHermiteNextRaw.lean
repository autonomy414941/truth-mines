import TruthMines.RealGrothendieckConstant.InnerWaveHermiteNextStage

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

private lemma signed_mag_mod_mul_dvd (M curMag e1Mag rawP : ℕ) (curNegB e1Neg : Bool)
    (A B : ℤ)
    (hcur : (if curNegB then -(curMag : ℤ) else (curMag : ℤ)) = A)
    (he1 : (if e1Neg then -(e1Mag : ℤ) else (e1Mag : ℤ)) = B)
    (hM_pos : 0 < M)
    (hrawP : rawP = if curNegB != e1Neg then (M - ((curMag * e1Mag) % M)) % M else (curMag * e1Mag) % M) :
    (M : ℤ) ∣ ((rawP : ℤ) - A * B) := by
  rw [← hcur, ← he1, hrawP]
  set prodNat := curMag * e1Mag
  have hprodNat : (prodNat : ℤ) = (curMag : ℤ) * (e1Mag : ℤ) := Nat.cast_mul _ _
  have hrem_lt : prodNat % M < M := Nat.mod_lt _ hM_pos
  cases curNegB <;> cases e1Neg
  · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Int.natCast_mod]
    refine ⟨-((prodNat : ℤ) / (M : ℤ)), ?_⟩
    rw [Int.emod_def, hprodNat]; ring
  · rw [show (false != true) = true from rfl]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Int.natCast_mod, Nat.cast_sub (le_of_lt hrem_lt), Int.natCast_mod]
    have h1 := Int.emod_def ((M : ℤ) - (prodNat : ℤ) % (M : ℤ)) (M : ℤ)
    have h2 := Int.emod_def (prodNat : ℤ) (M : ℤ)
    refine ⟨1 + (prodNat : ℤ) / (M : ℤ) - ((M : ℤ) - (prodNat : ℤ) % (M : ℤ)) / (M : ℤ), ?_⟩
    rw [h1]
    nth_rw 1 [h2]
    rw [hprodNat]; ring
  · rw [show (true != false) = true from rfl]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Int.natCast_mod, Nat.cast_sub (le_of_lt hrem_lt), Int.natCast_mod]
    have h1 := Int.emod_def ((M : ℤ) - (prodNat : ℤ) % (M : ℤ)) (M : ℤ)
    have h2 := Int.emod_def (prodNat : ℤ) (M : ℤ)
    refine ⟨1 + (prodNat : ℤ) / (M : ℤ) - ((M : ℤ) - (prodNat : ℤ) % (M : ℤ)) / (M : ℤ), ?_⟩
    rw [h1]
    nth_rw 1 [h2]
    rw [hprodNat]; ring
  · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Int.natCast_mod]
    refine ⟨-((prodNat : ℤ) / (M : ℤ)), ?_⟩
    rw [Int.emod_def, hprodNat]; ring

lemma innerFast_uP_limb (mBuf depthL e1Twos321 : ℕ)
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
    (∀ k < (2 * mBuf + 1) + 320, |nextPolyProdCoeff (2 * mBuf + 1) uAll uE1 k| < 2 ^ 137) ∧
    (∀ k < (2 * mBuf + 1) + 320,
      natLimb 160 uP k = (nextPolyProdCoeff (2 * mBuf + 1) uAll uE1 k + 2 ^ 158).toNat) := by
  intro fst st uAll uE1 curNeg curMag magProd rawP uP
  have hcur_sign :
      (if decide curNeg then -(curMag : ℤ) else (curMag : ℤ)) = (uAll : ℤ) - (st.biasL : ℤ) := by
    dsimp (config := { iota := false }) only [curNeg, curMag]
    by_cases hlt : uAll < st.biasL
    · simp (config := { dsimp := false }) only [hlt, decide_true, ↓reduceIte,
        Nat.cast_sub (le_of_lt hlt)]; ring
    · simp (config := { dsimp := false }) only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte,
        Nat.cast_sub (Nat.le_of_not_lt hlt)]
  have hrawP_def : rawP =
      if decide curNeg != fst.e1Neg then (st.modP - ((curMag * fst.e1Mag) &&& st.maskP)) &&& st.maskP
      else (curMag * fst.e1Mag) &&& st.maskP := rfl
  have huP_def : uP = (rawP + st.biasP) &&& st.maskP := rfl
  clear_value uP rawP magProd curMag
  set lBuf := 2 * mBuf + 1
  set lProd := lBuf + 320
  set bias321 := repLimbMaskStrict 321 160 (1 <<< 158)
  have he1_sign :
      (if fst.e1Neg then -(fst.e1Mag : ℤ) else (fst.e1Mag : ℤ)) = (uE1 : ℤ) - (bias321 : ℤ) :=
    mkInnerFastStage_e1_sign mBuf depthL e1Twos321
  have hst_eq : st = mkInnerPowerStageCPS mBuf depthL e1Twos321 id :=
    (mkInnerFastStage_tiles_sound mBuf depthL e1Twos321).1
  have hst_fields := hst_eq ▸ mkInnerPowerStage_next_fields mBuf depthL e1Twos321
  rcases hst_fields with ⟨_, _, _, _, hbiasL, _, _, _, hmodP, hmaskP, hbiasP, _, _⟩
  obtain ⟨huE1_lt, hw1E1_eq⟩ := swarSumAbs_sound 321 160 158 9 uE1
    (by decide) (by decide) (by decide) (by decide) (by decide) hgE1
  have hP_bd : ∀ k < lProd, |nextPolyProdCoeff lBuf uAll uE1 k| < 2 ^ 137 := fun k _ =>
    nextPolyProdCoeff_abs_lt lBuf uAll uE1 w1N
      (swarSumAbs (mkSwarSumSpec 321 160 158 9) uE1) hw1_lt hw1E1_lt hw1_eq hw1E1_eq k
  have huAll_poly : (uAll : ℤ) - (st.biasL : ℤ) =
      ∑ i ∈ Finset.range lBuf, biasedLimbInner uAll i * ((2 ^ 160 : ℕ) : ℤ) ^ i := by
    rw [hbiasL, repLimbMaskStrict_eq, show (1 <<< 158 : ℕ) = 2 ^ 158 by simp [Nat.shiftLeft_eq],
      repLimbMask_eq_sum lBuf 160 (2 ^ 158) (by dsimp only [lBuf]; omega_safe) (by decide)]
    conv_lhs => rw [nat_eq_sum_natLimb 160 lBuf uAll huAll_lt]
    push_cast; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by dsimp only [biasedLimbInner]; ring
  have huE1_poly : (uE1 : ℤ) - (bias321 : ℤ) =
      ∑ j ∈ Finset.range 321, biasedLimbInner uE1 j * ((2 ^ 160 : ℕ) : ℤ) ^ j := by
    dsimp only [bias321]
    rw [repLimbMaskStrict_eq, show (1 <<< 158 : ℕ) = 2 ^ 158 by simp [Nat.shiftLeft_eq],
      repLimbMask_eq_sum 321 160 (2 ^ 158) (by decide) (by decide)]
    conv_lhs => rw [nat_eq_sum_natLimb 160 321 uE1 huE1_lt]
    push_cast; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by dsimp only [biasedLimbInner]; ring
  have hrawP_mod : (((2 ^ (lProd * 160) : ℕ) : ℤ)) ∣
      ((rawP : ℤ) - ∑ k ∈ Finset.range lProd, nextPolyProdCoeff lBuf uAll uE1 k * ((2 ^ 160 : ℕ) : ℤ) ^ k) := by
    have hcauchy := sum_radix_mul_eq_cauchy ((2 ^ 160 : ℕ) : ℤ) lBuf 321
      (biasedLimbInner uAll) (biasedLimbInner uE1) (by dsimp only [lBuf]; omega_safe) (by decide)
    rw [show lBuf + 321 - 1 = lProd by dsimp only [lProd]; omega_safe] at hcauchy
    unfold nextPolyProdCoeff
    rw [← hcauchy, ← huAll_poly, ← huE1_poly]
    refine signed_mag_mod_mul_dvd (2 ^ (lProd * 160)) curMag fst.e1Mag rawP
      (decide curNeg) fst.e1Neg _ _ hcur_sign he1_sign (Nat.two_pow_pos _) ?_
    rw [hrawP_def, hmodP, hmaskP, nat_and_two_pow_sub_one]
    split_ifs <;> simp only [nat_and_two_pow_sub_one] <;> rfl
  have huP_eq : uP = ∑ k ∈ Finset.range lProd,
      (nextPolyProdCoeff lBuf uAll uE1 k + 2 ^ 158).toNat * (2 ^ 160) ^ k := by
    rw [huP_def, hmaskP, hbiasP, nat_and_two_pow_sub_one]
    clear_value st uAll uE1 fst bias321
    have hbiasP_sum : repLimbMaskStrict lProd 160 (1 <<< 158) =
        ∑ k ∈ Finset.range lProd, 2 ^ 158 * (2 ^ 160) ^ k := by
      rw [repLimbMaskStrict_eq, show (1 <<< 158 : ℕ) = 2 ^ 158 by simp [Nat.shiftLeft_eq],
        repLimbMask_eq_sum lProd 160 (2 ^ 158) (by dsimp only [lProd, lBuf]; omega_safe) (by decide)]
    set target := ∑ k ∈ Finset.range lProd, (nextPolyProdCoeff lBuf uAll uE1 k + 2 ^ 158).toNat * (2 ^ 160) ^ k
    have htarget_lt : target < 2 ^ (lProd * 160) := by
      refine sum_lt_pow_mul 160 lProd _ fun k hk => ?_
      have hp := hP_bd k hk; have hle_a := le_abs_self (nextPolyProdCoeff lBuf uAll uE1 k)
      have hlt_z : nextPolyProdCoeff lBuf uAll uE1 k + 2 ^ 158 < (2 ^ 160 : ℤ) := by
        linarith only [hp, hle_a]
      omega_safe
    have htarget_z : (target : ℤ) =
        (∑ k ∈ Finset.range lProd, nextPolyProdCoeff lBuf uAll uE1 k * ((2 ^ 160 : ℕ) : ℤ) ^ k) +
          (repLimbMaskStrict lProd 160 (1 <<< 158) : ℤ) := by
      dsimp only [target]; rw [hbiasP_sum]; push_cast; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hp := hP_bd k (Finset.mem_range.mp hk)
      have hneg_a := neg_abs_le (nextPolyProdCoeff lBuf uAll uE1 k)
      rw [Int.toNat_of_nonneg (by linarith only [hp, hneg_a]), add_mul]
    obtain ⟨q, hq⟩ := hrawP_mod
    have heq_z : ((rawP + repLimbMaskStrict lProd 160 (1 <<< 158) : ℕ) : ℤ) =
        (target : ℤ) + ((2 ^ (lProd * 160) : ℕ) : ℤ) * q := by
      rw [Nat.cast_add, htarget_z]; linarith only [hq]
    have hmod_z : (((rawP + repLimbMaskStrict lProd 160 (1 <<< 158) : ℕ) : ℤ) %
        ((2 ^ (lProd * 160) : ℕ) : ℤ)) = (target : ℤ) := by
      rw [heq_z, Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast htarget_lt)]
    rw [← Int.natCast_mod] at hmod_z
    exact_mod_cast hmod_z
  refine ⟨hP_bd, ?_⟩
  rw [huP_eq]
  clear_value st uAll uE1 fst bias321
  refine natLimb_sum_pow_eq 160 lProd (by decide) _ fun k hk => ?_
  have hp := hP_bd k hk; have hle_a := le_abs_self (nextPolyProdCoeff lBuf uAll uE1 k)
  have hlt_z : nextPolyProdCoeff lBuf uAll uE1 k + 2 ^ 158 < (2 ^ 160 : ℤ) := by
    linarith only [hp, hle_a]
  omega_safe

end

end TruthMines.RealGrothendieckConstant
