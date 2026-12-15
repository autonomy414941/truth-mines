import TruthMines.RealGrothendieckConstant.InnerWaveHermiteModeExtract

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
  repLimbMaskStrict

lemma mkInnerPowerStageCPS_eq_mk (mBuf depthL e1Twos321 : ℕ) :
    mkInnerPowerStageCPS mBuf depthL e1Twos321 id =
      { mBuf := mBuf,
        lBuf := 2 * mBuf + 1,
        modL := 1 <<< ((2 * mBuf + 1) * 160),
        maskL := (1 <<< ((2 * mBuf + 1) * 160)) - 1,
        biasL := repLimbMaskStrict (2 * mBuf + 1) 160 (1 <<< 158),
        rHalfL := repLimbMaskStrict (2 * mBuf + 1) 160 (1 <<< 63),
        kShiftL := repLimbMaskStrict (2 * mBuf + 1) 160 ((1 <<< 96) - 1),
        bAfterL := repLimbMaskStrict (2 * mBuf + 1) 160 (1 <<< 94),
        modP := 1 <<< ((2 * mBuf + 1 + 320) * 160),
        maskP := (1 <<< ((2 * mBuf + 1 + 320) * 160)) - 1,
        biasP := repLimbMaskStrict (2 * mBuf + 1 + 320) 160 (1 <<< 158),
        e1P := (((e1Twos321 + repLimbMaskStrict 321 160 (1 <<< 158)) &&& ((1 <<< (321 * 160)) - 1)) +
          (1 <<< ((2 * mBuf + 1 + 320) * 160)) - repLimbMaskStrict 321 160 (1 <<< 158)) &&&
          ((1 <<< ((2 * mBuf + 1 + 320) * 160)) - 1),
        specL := mkSwarSumSpec (2 * mBuf + 1) 160 158 depthL,
        specTail := mkSwarSumSpec 160 160 158 8,
        maskTail := (1 <<< (160 * 160)) - 1,
        mod192Full := 1 <<< (1472 * 192),
        mask192Full := (1 <<< (1472 * 192)) - 1,
        bias192Full := repLimbMaskStrict 1472 192 (1 <<< 190),
        spec192 := mkSwarSumSpec 1472 192 190 11,
        exp36To192 := mkExpandStrideSteps 11 36 192,
        evenComb192 := repLimbMaskStrict 736 384 ((1 <<< 192) - 1),
        oddTwo36_192 := (repLimbMaskStrict 736 384 (1 <<< 36)) <<< 192,
        rep1472_192_131 := repLimbMaskStrict 1472 192 (1 <<< 131),
        rep1472_192_sfMinus1 := repLimbMaskStrict 1472 192 ((1 <<< 64) - 1),
        rep1472_192_mask120 := repLimbMaskStrict 1472 192 ((1 <<< 120) - 1),
        rep1472_192_1 := repLimbMaskStrict 1472 192 1 } := by
  simp (config := { dsimp := false }) only [mkInnerPowerStageCPS, id_eq,
    withStrictNat_eq, mkSwarSumSpecStrict_eq]

attribute [local irreducible] mkInnerPowerStageCPS mkInnerFastStageVal

lemma mkInnerPowerStage_next_fields (mBuf depthL e1Twos321 : ℕ) :
    let st := mkInnerPowerStageCPS mBuf depthL e1Twos321 id
    let lBuf := 2 * mBuf + 1
    let lProd := lBuf + 320
    st.mBuf = mBuf ∧ st.lBuf = lBuf ∧
    st.modL = 2 ^ (lBuf * 160) ∧ st.maskL = 2 ^ (lBuf * 160) - 1 ∧
    st.biasL = repLimbMaskStrict lBuf 160 (1 <<< 158) ∧
    st.rHalfL = repLimbMaskStrict lBuf 160 (1 <<< 63) ∧
    st.kShiftL = repLimbMaskStrict lBuf 160 ((1 <<< 96) - 1) ∧
    st.bAfterL = repLimbMaskStrict lBuf 160 (1 <<< 94) ∧
    st.modP = 2 ^ (lProd * 160) ∧ st.maskP = 2 ^ (lProd * 160) - 1 ∧
    st.biasP = repLimbMaskStrict lProd 160 (1 <<< 158) ∧
    st.specTail = mkSwarSumSpec 160 160 158 8 ∧
    st.maskTail = 2 ^ (160 * 160) - 1 := by
  intro st lBuf lProd
  have hmk := mkInnerPowerStageCPS_eq_mk mBuf depthL e1Twos321
  exact ⟨congrArg InnerPowerStage.mBuf hmk,
    congrArg InnerPowerStage.lBuf hmk,
    (congrArg InnerPowerStage.modL hmk).trans (by change 1 <<< (lBuf * 160) = _; rw [Nat.shiftLeft_eq, one_mul]),
    (congrArg InnerPowerStage.maskL hmk).trans (by change (1 <<< (lBuf * 160)) - 1 = _; rw [Nat.shiftLeft_eq, one_mul]),
    congrArg InnerPowerStage.biasL hmk,
    congrArg InnerPowerStage.rHalfL hmk,
    congrArg InnerPowerStage.kShiftL hmk,
    congrArg InnerPowerStage.bAfterL hmk,
    (congrArg InnerPowerStage.modP hmk).trans (by change 1 <<< (lProd * 160) = _; rw [Nat.shiftLeft_eq, one_mul]),
    (congrArg InnerPowerStage.maskP hmk).trans (by change (1 <<< (lProd * 160)) - 1 = _; rw [Nat.shiftLeft_eq, one_mul]),
    congrArg InnerPowerStage.biasP hmk,
    congrArg InnerPowerStage.specTail hmk,
    (congrArg InnerPowerStage.maskTail hmk).trans (by change (1 <<< (160 * 160)) - 1 = _; rw [Nat.shiftLeft_eq, one_mul])⟩

def nextPolyProdCoeff (lBuf : ℕ) (uAll uE1 : ℕ) (k : ℕ) : ℤ :=
  ∑ ij ∈ (Finset.range lBuf ×ˢ Finset.range 321).filter (fun ij => ij.1 + ij.2 = k),
    biasedLimbInner uAll ij.1 * biasedLimbInner uE1 ij.2

def nextPolyRoundCoeff (lBuf : ℕ) (uAll uE1 : ℕ) (i : ℕ) : ℤ :=
  ((((nextPolyProdCoeff lBuf uAll uE1 (160 + i) + 2 ^ 158).toNat + 2 ^ 63) / 2 ^ 64 : ℕ) : ℤ) - 2 ^ 94

lemma nextPolyProdCoeff_abs_lt (lBuf uAll uE1 w1N w1E1 : ℕ)
    (hw1_lt : w1N < 2 ^ 71) (hw1E1_lt : w1E1 < 2 ^ 66)
    (hw1_eq : w1N = ∑ i ∈ Finset.range lBuf, (biasedLimbInner uAll i).natAbs)
    (hw1E1_eq : w1E1 = ∑ j ∈ Finset.range 321, (biasedLimbInner uE1 j).natAbs)
    (k : ℕ) :
    |nextPolyProdCoeff lBuf uAll uE1 k| < 2 ^ 137 := by
  have hle : |nextPolyProdCoeff lBuf uAll uE1 k| ≤ (w1N : ℤ) * (w1E1 : ℤ) := by
    unfold nextPolyProdCoeff
    calc |∑ ij ∈ (Finset.range lBuf ×ˢ Finset.range 321).filter (fun ij => ij.1 + ij.2 = k),
            biasedLimbInner uAll ij.1 * biasedLimbInner uE1 ij.2|
        ≤ ∑ ij ∈ (Finset.range lBuf ×ˢ Finset.range 321).filter (fun ij => ij.1 + ij.2 = k),
            |biasedLimbInner uAll ij.1 * biasedLimbInner uE1 ij.2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ ij ∈ Finset.range lBuf ×ˢ Finset.range 321,
            |biasedLimbInner uAll ij.1| * |biasedLimbInner uE1 ij.2| := by
          refine le_trans (le_of_eq (Finset.sum_congr rfl fun ij _ => abs_mul _ _)) ?_
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = (∑ i ∈ Finset.range lBuf, |biasedLimbInner uAll i|) *
            (∑ j ∈ Finset.range 321, |biasedLimbInner uE1 j|) := by
          rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by dsimp only; exact (Finset.mul_sum _ _ _).symm
      _ = (w1N : ℤ) * (w1E1 : ℤ) := by
          have hA_eq : (∑ i ∈ Finset.range lBuf, |biasedLimbInner uAll i|) = (w1N : ℤ) := by
            rw [hw1_eq]; push_cast; rfl
          have hB_eq : (∑ j ∈ Finset.range 321, |biasedLimbInner uE1 j|) = (w1E1 : ℤ) := by
            rw [hw1E1_eq]; push_cast; rfl
          rw [hA_eq, hB_eq]
  calc |nextPolyProdCoeff lBuf uAll uE1 k| ≤ (w1N : ℤ) * (w1E1 : ℤ) := hle
    _ < (2 ^ 71 : ℤ) * (2 ^ 66 : ℤ) :=
        mul_lt_mul'' (by exact_mod_cast hw1_lt) (by exact_mod_cast hw1E1_lt)
          (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    _ = 2 ^ 137 := by norm_num

lemma nextPolyRoundCoeff_bounds (lBuf uAll uE1 : ℕ)
    (hP_bd : ∀ k < lBuf + 320, |nextPolyProdCoeff lBuf uAll uE1 k| < 2 ^ 137) :
    ∀ i < lBuf,
      |nextPolyRoundCoeff lBuf uAll uE1 i * 2 ^ 64 - nextPolyProdCoeff lBuf uAll uE1 (160 + i)| ≤ 2 ^ 63 ∧
      |nextPolyRoundCoeff lBuf uAll uE1 i| < 2 ^ 80 := by
  intro i hi
  set P := nextPolyProdCoeff lBuf uAll uE1 (160 + i)
  have hp : |P| < 2 ^ 137 := hP_bd (160 + i) (by omega_safe)
  have h1 : -|P| ≤ P := neg_abs_le P
  have h2 : P ≤ |P| := le_abs_self P
  set X := (P + 2 ^ 158).toNat + 2 ^ 63
  have hrc : nextPolyRoundCoeff lBuf uAll uE1 i = ((X / 2 ^ 64 : ℕ) : ℤ) - 2 ^ 94 := rfl
  have hX_z : (X : ℤ) = P + 2 ^ 158 + 2 ^ 63 := by
    dsimp only [X]; push_cast; rw [Int.toNat_of_nonneg (by linarith only [hp, h1])]
  clear_value X P
  set Q := ((X / 2 ^ 64 : ℕ) : ℤ)
  set R := ((X % 2 ^ 64 : ℕ) : ℤ)
  have hdm_z : 2 ^ 64 * Q + R = (X : ℤ) := by
    dsimp only [Q, R]; exact_mod_cast Nat.div_add_mod X (2 ^ 64)
  have hrem_lo : 0 ≤ R := Nat.cast_nonneg _
  have hrem_hi : R < 2 ^ 64 := by
    dsimp only [R]; exact_mod_cast Nat.mod_lt X (by positivity : 0 < 2 ^ 64)
  clear_value Q R
  rw [hrc]
  constructor
  · rw [abs_le]; constructor <;> linarith only [hX_z, hdm_z, hrem_lo, hrem_hi]
  · rw [abs_lt]; constructor <;> linarith only [hp, h1, h2, hX_z, hdm_z, hrem_lo, hrem_hi]

end

end TruthMines.RealGrothendieckConstant
