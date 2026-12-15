import TruthMines.RealGrothendieckConstant.InnerWaveHermiteNextPoly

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
  mkInnerPowerStageCPS mkInnerFastStageVal

def sumSqCeilPair (fst : InnerFastStage) (rad dm : ℕ) : Bool × ℕ :=
  sumSqCeilDiff192FastCPS fst rad dm (fun g s => (g, s))

lemma sumSqCeilDiff192FastCPS_eta {α : Type} (fst : InnerFastStage) (rad dm : ℕ)
    (k : Bool → ℕ → α) :
    sumSqCeilDiff192FastCPS fst rad dm k =
      k (sumSqCeilPair fst rad dm).1 (sumSqCeilPair fst rad dm).2 := by
  unfold sumSqCeilPair
  simp (config := { dsimp := false }) only [sumSqCeilDiff192FastCPS, withStrictNat_eq, withStrictBool_eq]

lemma sumSqCeilPair_sound (fst : InnerFastStage)
    (hbase : fst.base = mkInnerPowerStageCPS fst.base.mBuf 14 innerSeedE1Twos321 id ∨
      (fst.base.mod192Full = 2 ^ (1472 * 192) ∧
       fst.base.mask192Full = 2 ^ (1472 * 192) - 1 ∧
       fst.base.bias192Full = repLimbMaskStrict 1472 192 (1 <<< 190) ∧
       fst.base.spec192 = mkSwarSumSpec 1472 192 190 11 ∧
       fst.base.rep1472_192_sfMinus1 = repLimbMaskStrict 1472 192 ((1 <<< 64) - 1) ∧
       fst.base.rep1472_192_mask120 = repLimbMaskStrict 1472 192 ((1 <<< 120) - 1) ∧
       fst.base.rep1472_192_1 = repLimbMaskStrict 1472 192 1))
    (hrev : fst.rev2048_192 = mkRev2048Steps192)
    (hlm : fst.limbMask192 = 2 ^ 192 - 1)
    (hm40 : fst.rep1472_192_m40 = repLimbMaskStrict 1472 192 ((1 <<< 40) - 1))
    (radCoord64 diffMod : ℕ) (D : ℕ → ℤ)
    (hD_bd : ∀ r < 1472, |D r| < 2 ^ 180)
    (hD_mod : (((2 ^ (1472 * 192) : ℕ) : ℤ)) ∣
      ((diffMod : ℤ) - ∑ r ∈ Finset.range 1472, D r * ((2 ^ 192 : ℕ) : ℤ) ^ r)) :
    (sumSqCeilPair fst radCoord64 diffMod).1 = true →
      ∑ r ∈ Finset.range 1472,
        (|(D r : ℝ)| / (2 : ℝ) ^ 128 + (radCoord64 : ℝ) / (2 : ℝ) ^ 64) ^ 2 ≤
      ((sumSqCeilPair fst radCoord64 diffMod).2 : ℝ) / (2 : ℝ) ^ 128 :=
  sumSqCeilDiffFast_sound fst hbase hrev hlm hm40 radCoord64 diffMod D hD_bd hD_mod

attribute [local irreducible]
  contractSuperTiles16 merge4Streams272To192Mod sumSqCeilDiff192FastCPS sumSqCeilPair

def innerDiffEv (mBuf n uAll uHi512 uLoFwd512 : ℕ) (r : ℕ) : ℤ :=
  (if r = 0 then biasedLimbInner uAll mBuf * (2 ^ 64 : ℤ) else 0) +
  (∑ idx ∈ Finset.range 511,
    (biasedLimbInner uHi512 idx + biasedLimbInner uLoFwd512 idx) *
      (lookupGaussRowPacked (lookupCarrierEven idx) r : ℤ)) -
  ((-1 : ℤ) ^ r * packed36Coeff (allInnerEvenRows36.getD n 0) r * (2 ^ 96 : ℤ))

def innerDiffOd (n uHi512 uLoFwd512 : ℕ) (r : ℕ) : ℤ :=
  (∑ idx ∈ Finset.range 511,
    (biasedLimbInner uHi512 idx - biasedLimbInner uLoFwd512 idx) *
      (lookupGaussRowPacked (lookupCarrierOdd idx) r : ℤ)) -
  ((-1 : ℤ) ^ r * packed36Coeff (allInnerOddRows36.getD n 0) r * (2 ^ 96 : ℤ))

lemma lookupGaussRowPacked_ev_lt_65 (idx : ℕ) (_hidx : idx < 512) (k : ℕ) :
    lookupGaussRowPacked (lookupCarrierEven idx) k < 2 ^ 65 := by
  obtain ⟨h511_e, _, hgauss_all⟩ := lookupCarrier_certified
  by_cases h511 : idx < 511
  · have hv := hgauss_all idx h511
    unfold lookupGaussRowPacked
    split_ifs
    · positivity
    · exact hv.2.2.1 _
  · have : idx = 511 := by omega_safe
    subst this
    rw [h511_e, lookupGaussRow_zero_of_p_zero]
    positivity

lemma lookupGaussRowPacked_od_lt_65 (idx : ℕ) (_hidx : idx < 512) (k : ℕ) :
    lookupGaussRowPacked (lookupCarrierOdd idx) k < 2 ^ 65 := by
  obtain ⟨_, h511_o, hgauss_all⟩ := lookupCarrier_certified
  by_cases h511 : idx < 511
  · have hv := hgauss_all idx h511
    unfold lookupGaussRowPacked
    split_ifs
    · positivity
    · exact hv.2.2.2.1 _
  · have : idx = 511 := by omega_safe
    subst this
    rw [h511_o, lookupGaussRow_zero_of_p_zero]
    positivity

lemma innerFast_diffEvOd_sound (mBuf n : ℕ)
    (hm_lo : 512 ≤ mBuf) (hn_hi : n ≤ 632)
    (fst : InnerFastStage)
    (hmod192 : fst.base.mod192Full = 2 ^ (1472 * 192))
    (hmask192 : fst.base.mask192Full = 2 ^ (1472 * 192) - 1)
    (hbias192 : fst.base.bias192Full = repLimbMaskStrict 1472 192 (1 <<< 190))
    (hexp36 : fst.base.exp36To192 = mkExpandStrideSteps 11 36 192)
    (heven192 : fst.base.evenComb192 = repLimbMaskStrict 736 384 ((1 <<< 192) - 1))
    (hodd192 : fst.base.oddTwo36_192 = (repLimbMaskStrict 736 384 (1 <<< 36)) <<< 192)
    (hrep131 : fst.base.rep1472_192_131 = repLimbMaskStrict 1472 192 (1 <<< 131))
    (hrep272 : fst.rep368_272_b190 = repLimbMaskStrict 368 272 (1 <<< 190))
    (hexp272 : fst.exp272To768 = mkExpandStrideSteps 9 272 768)
    (hg0P : fst.g0P = 2 ^ 64)
    (hbiasE : ∀ c < 4,
      (match c with | 0 => fst.biasE0 | 1 => fst.biasE1 | 2 => fst.biasE2 | _ => fst.biasE3) =
        (2 ^ 72) * ∑ idx ∈ Finset.range 512,
          ∑ q ∈ Finset.range 368,
            lookupGaussRowPacked (lookupCarrierEven idx) (4 * q + c) * (2 ^ 272) ^ q)
    (hbiasO : ∀ c < 4,
      (match c with | 0 => fst.biasO0 | 1 => fst.biasO1 | 2 => fst.biasO2 | _ => fst.biasO3) =
        (2 ^ 72) * ∑ idx ∈ Finset.range 512,
          ∑ q ∈ Finset.range 368,
            lookupGaussRowPacked (lookupCarrierOdd idx) (4 * q + c) * (2 ^ 272) ^ q)
    (uAll c0U uHi512 uLoFwd512 : ℕ)
    (hc0_eq : c0U = natLimb 160 uAll mBuf)
    (hc0_bd : (biasedLimbInner uAll mBuf).natAbs < 2 ^ 71)
    (hmodes_bd : ∀ idx < 512,
      (biasedLimbInner uHi512 idx).natAbs < 2 ^ 71 ∧
      (biasedLimbInner uLoFwd512 idx).natAbs < 2 ^ 71)
    (ae0 ae1 ae2 ae3 ao0 ao1 ao2 ao3 : ℕ)
    (hae_eq : ∀ c < 4,
      (match c with | 0 => ae0 | 1 => ae1 | 2 => ae2 | _ => ae3) =
        ∑ q ∈ Finset.range 368,
          (∑ idx ∈ Finset.range 512,
            ((biasedLimbInner uHi512 idx + biasedLimbInner uLoFwd512 idx) + 2 ^ 72).toNat *
              lookupGaussRowPacked (lookupCarrierEven idx) (4 * q + c)) * (2 ^ 272) ^ q)
    (hao_eq : ∀ c < 4,
      (match c with | 0 => ao0 | 1 => ao1 | 2 => ao2 | _ => ao3) =
        ∑ q ∈ Finset.range 368,
          (∑ idx ∈ Finset.range 512,
            ((biasedLimbInner uHi512 idx - biasedLimbInner uLoFwd512 idx) + 2 ^ 72).toNat *
              lookupGaussRowPacked (lookupCarrierOdd idx) (4 * q + c)) * (2 ^ 272) ^ q) :
    let c0Mod :=
      if c0U > (1 <<< 158) then (c0U - (1 <<< 158)) * fst.g0P
      else if c0U < (1 <<< 158) then
        (fst.base.mod192Full - ((((1 <<< 158) - c0U) * fst.g0P) &&& fst.base.mask192Full)) &&& fst.base.mask192Full
      else 0
    let evModesMod := merge4Streams272To192Mod fst.base fst.rep368_272_b190 fst.exp272To768
      ae0 ae1 ae2 ae3 fst.biasE0 fst.biasE1 fst.biasE2 fst.biasE3
    let odModesMod := merge4Streams272To192Mod fst.base fst.rep368_272_b190 fst.exp272To768
      ao0 ao1 ao2 ao3 fst.biasO0 fst.biasO1 fst.biasO2 fst.biasO3
    let tEvP := expandAlt36To192 fst.base (allInnerEvenRows36.getD n 0)
    let tOdP := expandAlt36To192 fst.base (allInnerOddRows36.getD n 0)
    let diffEvMod := (c0Mod + evModesMod + (fst.base.mod192Full - tEvP)) &&& fst.base.mask192Full
    let diffOdMod := (odModesMod + (fst.base.mod192Full - tOdP)) &&& fst.base.mask192Full
    (∀ r < 1472, |innerDiffEv mBuf n uAll uHi512 uLoFwd512 r| < 2 ^ 180) ∧
    (∀ r < 1472, |innerDiffOd n uHi512 uLoFwd512 r| < 2 ^ 180) ∧
    (((2 ^ (1472 * 192) : ℕ) : ℤ)) ∣
      ((diffEvMod : ℤ) - ∑ r ∈ Finset.range 1472, innerDiffEv mBuf n uAll uHi512 uLoFwd512 r * ((2 ^ 192 : ℕ) : ℤ) ^ r) ∧
    (((2 ^ (1472 * 192) : ℕ) : ℤ)) ∣
      ((diffOdMod : ℤ) - ∑ r ∈ Finset.range 1472, innerDiffOd n uHi512 uLoFwd512 r * ((2 ^ 192 : ℕ) : ℤ) ^ r) := by
  intro c0Mod evModesMod odModesMod tEvP tOdP diffEvMod diffOdMod
  obtain ⟨h511_e, h511_o, _⟩ := lookupCarrier_certified
  let Wev : ℕ → ℤ := fun idx => biasedLimbInner uHi512 idx + biasedLimbInner uLoFwd512 idx
  let Wod : ℕ → ℤ := fun idx => biasedLimbInner uHi512 idx - biasedLimbInner uLoFwd512 idx
  have hWev_bd : ∀ idx < 512, |Wev idx| < 2 ^ 72 := by
    intro idx hidx
    obtain ⟨h1, h2⟩ := hmodes_bd idx hidx
    dsimp only [Wev]
    have htri := abs_add_le (biasedLimbInner uHi512 idx) (biasedLimbInner uLoFwd512 idx)
    have h1z : |biasedLimbInner uHi512 idx| < (2 ^ 71 : ℤ) := by
      rw [Int.abs_eq_natAbs]; exact_mod_cast h1
    have h2z : |biasedLimbInner uLoFwd512 idx| < (2 ^ 71 : ℤ) := by
      rw [Int.abs_eq_natAbs]; exact_mod_cast h2
    linarith
  have hWod_bd : ∀ idx < 512, |Wod idx| < 2 ^ 72 := by
    intro idx hidx
    obtain ⟨h1, h2⟩ := hmodes_bd idx hidx
    dsimp only [Wod]
    have htri : |biasedLimbInner uHi512 idx - biasedLimbInner uLoFwd512 idx| ≤
        |biasedLimbInner uHi512 idx| + |biasedLimbInner uLoFwd512 idx| := by
      simpa only [sub_eq_add_neg, abs_neg] using
        abs_add_le (biasedLimbInner uHi512 idx) (-biasedLimbInner uLoFwd512 idx)
    have h1z : |biasedLimbInner uHi512 idx| < (2 ^ 71 : ℤ) := by
      rw [Int.abs_eq_natAbs]; exact_mod_cast h1
    have h2z : |biasedLimbInner uLoFwd512 idx| < (2 ^ 71 : ℤ) := by
      rw [Int.abs_eq_natAbs]; exact_mod_cast h2
    linarith
  have hevModes_dvd :
      (((2 ^ (1472 * 192) : ℕ) : ℤ)) ∣
        ((evModesMod : ℤ) -
          ∑ r ∈ Finset.range 1472,
            (∑ idx ∈ Finset.range 511, Wev idx * (lookupGaussRowPacked (lookupCarrierEven idx) r : ℤ)) *
              ((2 ^ 192 : ℕ) : ℤ) ^ r) := by
    have hdvd := mergeStreams_sound fst.base hmod192 hmask192 hbias192 lookupCarrierEven
      (fun idx hidx k _ => lookupGaussRowPacked_ev_lt_65 idx hidx k)
      Wev hWev_bd ae0 ae1 ae2 ae3 fst.biasE0 fst.biasE1 fst.biasE2 fst.biasE3 hae_eq hbiasE
    dsimp only [evModesMod]
    rw [hrep272, hexp272]
    have h511_trim :
        (∑ r ∈ Finset.range 1472,
          (∑ idx ∈ Finset.range 512, Wev idx * (lookupGaussRowPacked (lookupCarrierEven idx) r : ℤ)) *
            ((2 ^ 192 : ℕ) : ℤ) ^ r) =
        ∑ r ∈ Finset.range 1472,
          (∑ idx ∈ Finset.range 511, Wev idx * (lookupGaussRowPacked (lookupCarrierEven idx) r : ℤ)) *
            ((2 ^ 192 : ℕ) : ℤ) ^ r := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_range_succ, h511_e, lookupGaussRow_zero_of_p_zero]
      simp only [Nat.cast_zero, mul_zero, add_zero]
    dsimp only at hdvd
    rwa [h511_trim] at hdvd
  have hodModes_dvd :
      (((2 ^ (1472 * 192) : ℕ) : ℤ)) ∣
        ((odModesMod : ℤ) -
          ∑ r ∈ Finset.range 1472,
            (∑ idx ∈ Finset.range 511, Wod idx * (lookupGaussRowPacked (lookupCarrierOdd idx) r : ℤ)) *
              ((2 ^ 192 : ℕ) : ℤ) ^ r) := by
    have hdvd := mergeStreams_sound fst.base hmod192 hmask192 hbias192 lookupCarrierOdd
      (fun idx hidx k _ => lookupGaussRowPacked_od_lt_65 idx hidx k)
      Wod hWod_bd ao0 ao1 ao2 ao3 fst.biasO0 fst.biasO1 fst.biasO2 fst.biasO3 hao_eq hbiasO
    dsimp only [odModesMod]
    rw [hrep272, hexp272]
    have h511_trim :
        (∑ r ∈ Finset.range 1472,
          (∑ idx ∈ Finset.range 512, Wod idx * (lookupGaussRowPacked (lookupCarrierOdd idx) r : ℤ)) *
            ((2 ^ 192 : ℕ) : ℤ) ^ r) =
        ∑ r ∈ Finset.range 1472,
          (∑ idx ∈ Finset.range 511, Wod idx * (lookupGaussRowPacked (lookupCarrierOdd idx) r : ℤ)) *
            ((2 ^ 192 : ℕ) : ℤ) ^ r := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_range_succ, h511_o, lookupGaussRow_zero_of_p_zero]
      simp only [Nat.cast_zero, mul_zero, add_zero]
    dsimp only at hdvd
    rwa [h511_trim] at hdvd
  obtain ⟨hrowEv_lt, hrowOd_lt⟩ := allInnerRows_lt_pow (by omega_safe : n < 633)
  have htEv_dvd := expandAlt_sound fst.base hexp36 heven192 hodd192 hrep131 hmod192 hmask192
    (allInnerEvenRows36.getD n 0) hrowEv_lt
  have htOd_dvd := expandAlt_sound fst.base hexp36 heven192 hodd192 hrep131 hmod192 hmask192
    (allInnerOddRows36.getD n 0) hrowOd_lt
  have hc0_dvd :
      (((2 ^ (1472 * 192) : ℕ) : ℤ)) ∣
        ((c0Mod : ℤ) -
          ∑ r ∈ Finset.range 1472,
            (if r = 0 then biasedLimbInner uAll mBuf * (2 ^ 64 : ℤ) else 0) *
              ((2 ^ 192 : ℕ) : ℤ) ^ r) := by
    have hsum_0 :
        (∑ r ∈ Finset.range 1472,
          (if r = 0 then biasedLimbInner uAll mBuf * (2 ^ 64 : ℤ) else 0) *
            ((2 ^ 192 : ℕ) : ℤ) ^ r) =
        biasedLimbInner uAll mBuf * (2 ^ 64 : ℤ) := by
      rw [Finset.sum_eq_single 0]
      · simp only [↓reduceIte, pow_zero, mul_one]
      · intro r _ hr; simp only [hr, ↓reduceIte, zero_mul]
      · intro h; exfalso; exact h (Finset.mem_range.mpr (by decide))
    rw [hsum_0]
    dsimp only [c0Mod, biasedLimbInner]
    rw [hc0_eq, hg0P, hmod192, hmask192, show (1 <<< 158 : ℕ) = 2 ^ 158 by simp [Nat.shiftLeft_eq]]
    set v0 := natLimb 160 uAll mBuf
    have hv0_bd : |(v0 : ℤ) - 2 ^ 158| < (2 ^ 71 : ℤ) := by
      rw [Int.abs_eq_natAbs]; exact_mod_cast hc0_bd
    by_cases hgt : v0 > 2 ^ 158
    · simp only [hgt, ↓reduceIte, Nat.cast_mul, Nat.cast_sub (le_of_lt hgt)]
      exact ⟨0, by push_cast; ring⟩
    · simp only [hgt, ↓reduceIte]
      by_cases hlt : v0 < 2 ^ 158
      · simp only [hlt, ↓reduceIte, nat_and_two_pow_sub_one]
        have hsub_lt : (2 ^ 158 - v0) * 2 ^ 64 < 2 ^ (1472 * 192) := by
          have hv0_sub_z : ((2 ^ 158 - v0 : ℕ) : ℤ) < (2 ^ 71 : ℤ) := by
            rw [Nat.cast_sub (le_of_lt hlt)]
            have := neg_abs_le ((v0 : ℤ) - 2 ^ 158)
            have hcast : ((2 ^ 158 : ℕ) : ℤ) = 2 ^ 158 := rfl
            linarith
          have hv0_sub : 2 ^ 158 - v0 < 2 ^ 71 := by exact_mod_cast hv0_sub_z
          calc (2 ^ 158 - v0) * 2 ^ 64 < 2 ^ 71 * 2 ^ 64 :=
                Nat.mul_lt_mul_of_pos_right hv0_sub (by positivity)
            _ < 2 ^ (1472 * 192) := by
                rw [← pow_add]; exact Nat.pow_lt_pow_right (by decide) (by decide)
        rw [Nat.mod_eq_of_lt hsub_lt,
          Nat.mod_eq_of_lt (Nat.sub_lt (Nat.two_pow_pos _) (Nat.mul_pos (Nat.sub_pos_of_lt hlt) (Nat.two_pow_pos _))),
          Nat.cast_sub (le_of_lt hsub_lt), Nat.cast_mul, Nat.cast_sub (le_of_lt hlt)]
        refine ⟨1, ?_⟩
        rw [show ((2 ^ 158 : ℕ) : ℤ) = 2 ^ 158 by rfl, show ((2 ^ 64 : ℕ) : ℤ) = 2 ^ 64 by rfl]
        ring
      · have heq0 : v0 = 2 ^ 158 := by omega
        simp only [hlt, ↓reduceIte, Nat.cast_zero]
        rw [heq0]
        exact ⟨0, by rw [show ((2 ^ 158 : ℕ) : ℤ) = 2 ^ 158 by rfl]; ring⟩
  have hDev_bd : ∀ r < 1472, |innerDiffEv mBuf n uAll uHi512 uLoFwd512 r| < 2 ^ 180 := by
    intro r hr
    unfold innerDiffEv
    have h1 : |(if r = 0 then biasedLimbInner uAll mBuf * (2 ^ 64 : ℤ) else 0)| < 2 ^ 136 := by
      split_ifs
      · rw [abs_mul, Int.abs_eq_natAbs]
        have hc0_lt : ((biasedLimbInner uAll mBuf).natAbs : ℤ) < 2 ^ 71 := by exact_mod_cast hc0_bd
        have : |(2 ^ 64 : ℤ)| = 2 ^ 64 := by norm_num
        rw [this]; linarith
      · norm_num
    have h2 : |∑ idx ∈ Finset.range 511, Wev idx * (lookupGaussRowPacked (lookupCarrierEven idx) r : ℤ)| < 2 ^ 147 := by
      calc |∑ idx ∈ Finset.range 511, Wev idx * (lookupGaussRowPacked (lookupCarrierEven idx) r : ℤ)|
          ≤ ∑ idx ∈ Finset.range 511, |Wev idx * (lookupGaussRowPacked (lookupCarrierEven idx) r : ℤ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ < ∑ _ ∈ Finset.range 511, (2 ^ 72 * 2 ^ 65 : ℤ) := by
            refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (by decide)⟩ fun idx hidx => ?_
            have hi := Finset.mem_range.mp hidx
            rw [abs_mul, Int.abs_natCast]
            exact mul_lt_mul'' (hWev_bd idx (by omega_safe))
              (by exact_mod_cast lookupGaussRowPacked_ev_lt_65 idx (by omega_safe) r)
              (abs_nonneg _) (Nat.cast_nonneg _)
        _ = 511 * 2 ^ 72 * 2 ^ 65 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        _ < 2 ^ 147 := by norm_num
    have h3 : |(-1 : ℤ) ^ r * packed36Coeff (allInnerEvenRows36.getD n 0) r * (2 ^ 96 : ℤ)| ≤ 2 ^ 131 := by
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        packedCoeff_eq_natLimb_inner]
      have hlt36 : (natLimb 36 (allInnerEvenRows36.getD n 0) r : ℤ) < 2 ^ 36 :=
        by exact_mod_cast natLimb_lt 36 (allInnerEvenRows36.getD n 0) r
      have hnn36 : 0 ≤ (natLimb 36 (allInnerEvenRows36.getD n 0) r : ℤ) := Nat.cast_nonneg _
      have habs35 : |(natLimb 36 (allInnerEvenRows36.getD n 0) r : ℤ) - 2 ^ 35| ≤ 2 ^ 35 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      have : |(2 ^ 96 : ℤ)| = 2 ^ 96 := by norm_num
      rw [this]; nlinarith
    have htri1 :
        |((if r = 0 then biasedLimbInner uAll mBuf * (2 ^ 64 : ℤ) else 0) +
          ∑ idx ∈ Finset.range 511, Wev idx * (lookupGaussRowPacked (lookupCarrierEven idx) r : ℤ)) -
          ((-1 : ℤ) ^ r * packed36Coeff (allInnerEvenRows36.getD n 0) r * (2 ^ 96 : ℤ))| ≤
        |(if r = 0 then biasedLimbInner uAll mBuf * (2 ^ 64 : ℤ) else 0) +
          ∑ idx ∈ Finset.range 511, Wev idx * (lookupGaussRowPacked (lookupCarrierEven idx) r : ℤ)| +
        |(-1 : ℤ) ^ r * packed36Coeff (allInnerEvenRows36.getD n 0) r * (2 ^ 96 : ℤ)| := by
      simpa only [sub_eq_add_neg, abs_neg] using
        abs_add_le
          ((if r = 0 then biasedLimbInner uAll mBuf * (2 ^ 64 : ℤ) else 0) +
            ∑ idx ∈ Finset.range 511, Wev idx * (lookupGaussRowPacked (lookupCarrierEven idx) r : ℤ))
          (-((-1 : ℤ) ^ r * packed36Coeff (allInnerEvenRows36.getD n 0) r * (2 ^ 96 : ℤ)))
    have htri2 := abs_add_le
      (if r = 0 then biasedLimbInner uAll mBuf * (2 ^ 64 : ℤ) else 0)
      (∑ idx ∈ Finset.range 511, Wev idx * (lookupGaussRowPacked (lookupCarrierEven idx) r : ℤ))
    dsimp only [Wev] at h2 htri1 htri2
    linarith
  have hDod_bd : ∀ r < 1472, |innerDiffOd n uHi512 uLoFwd512 r| < 2 ^ 180 := by
    intro r _hr
    unfold innerDiffOd
    have h2 : |∑ idx ∈ Finset.range 511, Wod idx * (lookupGaussRowPacked (lookupCarrierOdd idx) r : ℤ)| < 2 ^ 147 := by
      calc |∑ idx ∈ Finset.range 511, Wod idx * (lookupGaussRowPacked (lookupCarrierOdd idx) r : ℤ)|
          ≤ ∑ idx ∈ Finset.range 511, |Wod idx * (lookupGaussRowPacked (lookupCarrierOdd idx) r : ℤ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ < ∑ _ ∈ Finset.range 511, (2 ^ 72 * 2 ^ 65 : ℤ) := by
            refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (by decide)⟩ fun idx hidx => ?_
            have hi := Finset.mem_range.mp hidx
            rw [abs_mul, Int.abs_natCast]
            exact mul_lt_mul'' (hWod_bd idx (by omega_safe))
              (by exact_mod_cast lookupGaussRowPacked_od_lt_65 idx (by omega_safe) r)
              (abs_nonneg _) (Nat.cast_nonneg _)
        _ = 511 * 2 ^ 72 * 2 ^ 65 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        _ < 2 ^ 147 := by norm_num
    have h3 : |(-1 : ℤ) ^ r * packed36Coeff (allInnerOddRows36.getD n 0) r * (2 ^ 96 : ℤ)| ≤ 2 ^ 131 := by
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        packedCoeff_eq_natLimb_inner]
      have hlt36 : (natLimb 36 (allInnerOddRows36.getD n 0) r : ℤ) < 2 ^ 36 :=
        by exact_mod_cast natLimb_lt 36 (allInnerOddRows36.getD n 0) r
      have hnn36 : 0 ≤ (natLimb 36 (allInnerOddRows36.getD n 0) r : ℤ) := Nat.cast_nonneg _
      have habs35 : |(natLimb 36 (allInnerOddRows36.getD n 0) r : ℤ) - 2 ^ 35| ≤ 2 ^ 35 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      have : |(2 ^ 96 : ℤ)| = 2 ^ 96 := by norm_num
      rw [this]; nlinarith
    have htri1 :
        |(∑ idx ∈ Finset.range 511, Wod idx * (lookupGaussRowPacked (lookupCarrierOdd idx) r : ℤ)) -
          ((-1 : ℤ) ^ r * packed36Coeff (allInnerOddRows36.getD n 0) r * (2 ^ 96 : ℤ))| ≤
        |∑ idx ∈ Finset.range 511, Wod idx * (lookupGaussRowPacked (lookupCarrierOdd idx) r : ℤ)| +
        |(-1 : ℤ) ^ r * packed36Coeff (allInnerOddRows36.getD n 0) r * (2 ^ 96 : ℤ)| := by
      simpa only [sub_eq_add_neg, abs_neg] using
        abs_add_le
          (∑ idx ∈ Finset.range 511, Wod idx * (lookupGaussRowPacked (lookupCarrierOdd idx) r : ℤ))
          (-((-1 : ℤ) ^ r * packed36Coeff (allInnerOddRows36.getD n 0) r * (2 ^ 96 : ℤ)))
    dsimp only [Wod] at h2 htri1
    linarith
  have hdiffEv_dvd :
      (((2 ^ (1472 * 192) : ℕ) : ℤ)) ∣
        ((diffEvMod : ℤ) - ∑ r ∈ Finset.range 1472, innerDiffEv mBuf n uAll uHi512 uLoFwd512 r * ((2 ^ 192 : ℕ) : ℤ) ^ r) := by
    dsimp only [diffEvMod]
    rw [hmod192, hmask192, nat_and_two_pow_sub_one, Int.natCast_mod]
    have htEv_lt : tEvP < 2 ^ (1472 * 192) := by
      dsimp (config := { iota := false }) only [tEvP]
      simp (config := { dsimp := false }) only [expandAlt36To192, withStrictNat_eq, hmask192, nat_and_two_pow_sub_one]
      exact Nat.mod_lt _ (Nat.two_pow_pos _)
    set M := ((2 ^ (1472 * 192) : ℕ) : ℤ)
    set raw := c0Mod + evModesMod + (2 ^ (1472 * 192) - tEvP)
    have hmod_sub : M ∣ (((raw : ℤ) % M) - (raw : ℤ)) := by
      have := Int.emod_def (raw : ℤ) M
      exact ⟨-((raw : ℤ) / M), by linarith⟩
    have hraw_sub : M ∣ ((raw : ℤ) - ∑ r ∈ Finset.range 1472, innerDiffEv mBuf n uAll uHi512 uLoFwd512 r * ((2 ^ 192 : ℕ) : ℤ) ^ r) := by
      dsimp only [raw, innerDiffEv]
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub (le_of_lt htEv_lt)]
      have hdvd_comb := dvd_add (dvd_sub (dvd_add hc0_dvd hevModes_dvd) htEv_dvd) (dvd_refl M)
      dsimp only [Wev, tEvP] at hdvd_comb
      convert hdvd_comb using 1
      simp_rw [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      ring
    have hsum_dvd := dvd_add hmod_sub hraw_sub
    convert hsum_dvd using 1
    ring
  have hdiffOd_dvd :
      (((2 ^ (1472 * 192) : ℕ) : ℤ)) ∣
        ((diffOdMod : ℤ) - ∑ r ∈ Finset.range 1472, innerDiffOd n uHi512 uLoFwd512 r * ((2 ^ 192 : ℕ) : ℤ) ^ r) := by
    dsimp only [diffOdMod]
    rw [hmod192, hmask192, nat_and_two_pow_sub_one, Int.natCast_mod]
    have htOd_lt : tOdP < 2 ^ (1472 * 192) := by
      dsimp (config := { iota := false }) only [tOdP]
      simp (config := { dsimp := false }) only [expandAlt36To192, withStrictNat_eq, hmask192, nat_and_two_pow_sub_one]
      exact Nat.mod_lt _ (Nat.two_pow_pos _)
    set M := ((2 ^ (1472 * 192) : ℕ) : ℤ)
    set raw := odModesMod + (2 ^ (1472 * 192) - tOdP)
    have hmod_sub : M ∣ (((raw : ℤ) % M) - (raw : ℤ)) := by
      have := Int.emod_def (raw : ℤ) M
      exact ⟨-((raw : ℤ) / M), by linarith⟩
    have hraw_sub : M ∣ ((raw : ℤ) - ∑ r ∈ Finset.range 1472, innerDiffOd n uHi512 uLoFwd512 r * ((2 ^ 192 : ℕ) : ℤ) ^ r) := by
      dsimp only [raw, innerDiffOd]
      rw [Nat.cast_add, Nat.cast_sub (le_of_lt htOd_lt)]
      have hdvd_comb := dvd_add (dvd_sub hodModes_dvd htOd_dvd) (dvd_refl M)
      dsimp only [Wod, tOdP] at hdvd_comb
      convert hdvd_comb using 1
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      ring
    have hsum_dvd := dvd_add hmod_sub hraw_sub
    convert hsum_dvd using 1
    ring
  exact ⟨hDev_bd, hDod_bd, hdiffEv_dvd, hdiffOd_dvd⟩

end

end TruthMines.RealGrothendieckConstant
