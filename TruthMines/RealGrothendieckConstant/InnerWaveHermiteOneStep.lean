import TruthMines.RealGrothendieckConstant.InnerWaveHermiteL2Step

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

private lemma swarSumAbsCPS_eta_local {α : Type} (spec : SwarSumSpec) (u : ℕ) (k : Bool → ℕ → α) :
    swarSumAbsCPS spec u k =
      k (swarSumAbsCPS spec u (fun g _ => g)) (swarSumAbsCPS spec u (fun _ s => s)) := by
  simp only [swarSumAbsCPS_eq]

private lemma swarSumAbsCPS_eq_of_spec {α : Type} (spec spec' : SwarSumSpec)
    (hspec : spec = spec') (u : ℕ) (k : Bool → ℕ → α) :
    swarSumAbsCPS spec u k = k (swarGuardOk spec' u) (swarSumAbs spec' u) := by
  rw [hspec, swarSumAbsCPS_eq]

attribute [local irreducible]
  contractSuperTiles16 merge4Streams272To192Mod sumSqCeilDiff192FastCPS sumSqCeilPair
  swarSumAbsCPS unbiasTwosInner

lemma unbiasTwosInner_eq_raw (mBuf curMod biasL maskL : ℕ)
    (hbiasL : biasL = repLimbMaskStrict (2 * mBuf + 1) 160 (1 <<< 158))
    (hmaskL : maskL = 2 ^ ((2 * mBuf + 1) * 160) - 1) :
    ((curMod + biasL) &&& maskL) = unbiasTwosInner mBuf curMod := by
  unfold unbiasTwosInner
  rw [hbiasL, hmaskL, show (1 <<< ((2 * mBuf + 1) * 160)) - 1 = 2 ^ ((2 * mBuf + 1) * 160) - 1 by
    simp [Nat.shiftLeft_eq]]

private lemma innerFast_next_step_bound (mBuf depthL n : ℕ)
    (hm_lo : 512 ≤ mBuf) (hm_hi : mBuf ≤ 5344)
    (hpow : 2 * mBuf + 1 ≤ 2 ^ depthL) (hdepth : depthL ≤ 14)
    (curMod errCur w1N : ℕ)
    (hw1N_lt : w1N < 2 ^ 71)
    (huAll_lt : unbiasTwosInner mBuf curMod < 2 ^ ((2 * mBuf + 1) * 160))
    (hw1N_eq : w1N = ∑ i ∈ Finset.range (2 * mBuf + 1),
      (biasedLimbInner (unbiasTwosInner mBuf curMod) i).natAbs)
    (hcur : ∀ y : ℝ,
      ‖evalLaurentInnerC mBuf (unbiasTwosInner mBuf curMod) y -
        Complex.exp (((((n : ℝ) / 4) * innerPeriodicWave y : ℝ) : ℂ) * Complex.I)‖ ≤
      (errCur : ℝ) / (2 : ℝ) ^ 64) :
    let fst := mkInnerFastStageVal mBuf depthL innerSeedE1Twos321
    let st := fst.base
    let uAll := unbiasTwosInner mBuf curMod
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
    let eTail := (tailLo + tailHi + (1 <<< 64) - 1) >>> 64
    let centralU := (uP >>> (160 * 160)) &&& st.maskL
    let nxtSh := ((centralU + st.rHalfL) >>> 64) &&& st.kShiftL
    let nxtM := (nxtSh + st.modL - st.bAfterL) &&& st.maskL
    (gTLo && gTHi) = true →
      ∀ y : ℝ,
        ‖evalLaurentInnerC mBuf (unbiasTwosInner mBuf nxtM) y -
          Complex.exp ((((((n + 1 : ℕ) : ℝ) / 4) * innerPeriodicWave y : ℝ) : ℂ) * Complex.I)‖ ≤
        ((errCur + ((w1N * innerSeedErrE1 + (1 <<< 64) - 1) >>> 64) + (eTail + (mBuf + 1)) : ℕ) : ℝ) /
          (2 : ℝ) ^ 64 := by
  intro fst st uAll curNeg curMag magProd rawP uP uTLo uTHi gTLo tailLo gTHi tailHi
    eTail centralU nxtSh nxtM hgTail y
  have hnext_poly :
      ‖evalLaurentInnerC mBuf uAll y *
          evalLaurentInnerC 160 (unbiasTwosInner 160 innerSeedE1Twos321) y -
        evalLaurentInnerC mBuf (unbiasTwosInner mBuf nxtM) y‖ ≤
      ((eTail + (mBuf + 1) : ℕ) : ℝ) / (2 : ℝ) ^ 64 :=
    innerFast_next_poly_sound mBuf depthL hm_lo hm_hi hpow hdepth
      curMod w1N hw1N_lt huAll_lt hw1N_eq hgTail y
  clear hgTail
  clear_value nxtM eTail
  clear nxtSh centralU tailHi gTHi tailLo gTLo uTHi uTLo uP rawP magProd curMag curNeg st fst
  set En := evalLaurentInnerC mBuf uAll y
  set E1 := evalLaurentInnerC 160 (unbiasTwosInner 160 innerSeedE1Twos321) y
  set Fn := Complex.exp (((((n : ℝ) / 4) * innerPeriodicWave y : ℝ) : ℂ) * Complex.I)
  set F1 := Complex.exp ((((innerPeriodicWave y / 4 : ℝ)) : ℂ) * Complex.I)
  set Enext := evalLaurentInnerC mBuf (unbiasTwosInner mBuf nxtM) y
  have hFn1 : Complex.exp ((((((n + 1 : ℕ) : ℝ) / 4) * innerPeriodicWave y : ℝ) : ℂ) * Complex.I) =
      Fn * F1 := by
    dsimp only [Fn, F1]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hFn1]
  have hEn_norm : ‖En‖ ≤ (w1N : ℝ) / (2 : ℝ) ^ 64 := by
    refine (norm_evalLaurentInnerC_le mBuf uAll y).trans ?_
    rw [← Finset.sum_div, hw1N_eq, Nat.cast_sum]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine Finset.sum_le_sum fun idx _ => ?_
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hF1_norm : ‖F1‖ = 1 := by dsimp only [F1]; exact Complex.norm_exp_ofReal_mul_I _
  have hid : Enext - Fn * F1 = -(En * E1 - Enext) + En * (E1 - F1) + (En - Fn) * F1 := by ring
  rw [hid]
  have h1 : ‖-(En * E1 - Enext)‖ ≤ ((eTail + (mBuf + 1) : ℕ) : ℝ) / (2 : ℝ) ^ 64 := by
    rw [norm_neg]; exact hnext_poly
  have h2 : ‖En * (E1 - F1)‖ ≤
      ((((w1N * innerSeedErrE1 + (1 <<< 64) - 1) >>> 64 : ℕ) : ℝ)) / (2 : ℝ) ^ 64 := by
    rw [norm_mul]
    have hmul : ‖En‖ * ‖E1 - F1‖ ≤ ((w1N : ℝ) / (2 : ℝ) ^ 64) * ((innerSeedErrE1 : ℝ) / (2 : ℝ) ^ 64) :=
      mul_le_mul hEn_norm (innerSeedFirst_certified y) (norm_nonneg _) (by positivity)
    refine hmul.trans ?_
    rw [nat_shiftRight_eq_div_pow, show (1 <<< 64 : ℕ) = 2 ^ 64 by decide]
    have hceil_nat : w1N * innerSeedErrE1 ≤ ((w1N * innerSeedErrE1 + 2 ^ 64 - 1) / 2 ^ 64) * 2 ^ 64 := by
      have hdm := Nat.div_add_mod (w1N * innerSeedErrE1 + (2 ^ 64 - 1)) (2 ^ 64)
      have hrem := Nat.mod_lt (w1N * innerSeedErrE1 + (2 ^ 64 - 1)) (by positivity : 0 < 2 ^ 64)
      have heq_add : w1N * innerSeedErrE1 + 2 ^ 64 - 1 = w1N * innerSeedErrE1 + (2 ^ 64 - 1) := by omega_safe
      rw [heq_add]; omega_safe
    have hceil_r : (w1N : ℝ) * (innerSeedErrE1 : ℝ) ≤
        (((w1N * innerSeedErrE1 + 2 ^ 64 - 1) / 2 ^ 64 : ℕ) : ℝ) * (2 : ℝ) ^ 64 := by
      have hcast := Nat.cast_le (α := ℝ).mpr hceil_nat
      rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hcast
    calc ((w1N : ℝ) / (2 : ℝ) ^ 64) * ((innerSeedErrE1 : ℝ) / (2 : ℝ) ^ 64)
        = ((w1N : ℝ) * (innerSeedErrE1 : ℝ)) / ((2 : ℝ) ^ 64 * (2 : ℝ) ^ 64) := by ring
      _ ≤ ((((w1N * innerSeedErrE1 + 2 ^ 64 - 1) / 2 ^ 64 : ℕ) : ℝ) * (2 : ℝ) ^ 64) /
            ((2 : ℝ) ^ 64 * (2 : ℝ) ^ 64) := by gcongr
      _ = (((w1N * innerSeedErrE1 + 2 ^ 64 - 1) / 2 ^ 64 : ℕ) : ℝ) / (2 : ℝ) ^ 64 := by
            field_simp
  have h3 : ‖(En - Fn) * F1‖ ≤ (errCur : ℝ) / (2 : ℝ) ^ 64 := by
    rw [norm_mul, hF1_norm, mul_one]; exact hcur y
  refine (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (le_refl _) |>.trans ?_)
  rw [Nat.cast_add, Nat.cast_add, add_div, add_div]
  linarith [h1, h2, h3]

lemma innerFastOneStep_sound (mBuf depthL : ℕ)
    (hm_lo : 512 ≤ mBuf) (hm_hi : mBuf ≤ 5344)
    (hpow : 2 * mBuf + 1 ≤ 2 ^ depthL) (hdepth : depthL ≤ 14)
    (n : ℕ) (_hn_lo : 1 ≤ n) (hn_hi : n ≤ 632)
    (state : InnerWaveState)
    (hcur : ∀ y : ℝ,
      ‖evalLaurentInnerC mBuf (unbiasTwosInner mBuf state.curMod) y -
        Complex.exp (((((n : ℝ) / 4) * innerPeriodicWave y : ℝ) : ℂ) * Complex.I)‖ ≤
      (state.errCur : ℝ) / (2 : ℝ) ^ 64) :
    let fst := mkInnerFastStageVal mBuf depthL innerSeedE1Twos321
    let state' := innerFastOneStep fst innerSeedErrE1 n
      (allInnerEvenRows36.drop n) (allInnerOddRows36.drop n)
      (innerEtaHi64.drop (n - 1)) (outerGershColNormHi32.drop n) state
    state'.okAll = true →
      state.okAll = true ∧
      state'.propAcc96 =
        state.propAcc96 + 4 * (innerEtaHi64.getD (n - 1) 0) * (outerGershColNormHi32.getD n 0) ∧
      (∑ k ∈ Finset.range 2944, ‖innerExactComplex n k - innerQuantComplex n k‖ ^ 2) ≤
        ((innerEtaHi64.getD (n - 1) 0 : ℝ) / (2 : ℝ) ^ 64) ^ 2 ∧
      (n < 632 →
        ∀ y : ℝ,
          ‖evalLaurentInnerC mBuf (unbiasTwosInner mBuf state'.curMod) y -
            Complex.exp ((((((n + 1 : ℕ) : ℝ) / 4) * innerPeriodicWave y : ℝ) : ℂ) * Complex.I)‖ ≤
          (state'.errCur : ℝ) / (2 : ℝ) ^ 64) := by
  intro fst state' hok'
  obtain ⟨hst_eq, hrev512, hrev2048, hrep272, hexp272, hg0P, hlm192, hm40, htiles_fn⟩ :=
    mkInnerFastStage_tiles_sound mBuf depthL innerSeedE1Twos321
  set lBuf := 2 * mBuf + 1
  have hmk := hst_eq.trans (mkInnerPowerStageCPS_eq_mk mBuf depthL innerSeedE1Twos321)
  have hmBuf : fst.base.mBuf = mBuf := congrArg InnerPowerStage.mBuf hmk
  have hbiasL : fst.base.biasL = repLimbMaskStrict lBuf 160 (1 <<< 158) := congrArg InnerPowerStage.biasL hmk
  have hmaskL : fst.base.maskL = 2 ^ (lBuf * 160) - 1 :=
    (congrArg InnerPowerStage.maskL hmk).trans (by change (1 <<< (lBuf * 160)) - 1 = _; rw [Nat.shiftLeft_eq, one_mul])
  have hspecL : fst.base.specL = mkSwarSumSpec lBuf 160 158 depthL := congrArg InnerPowerStage.specL hmk
  have hmod192 : fst.base.mod192Full = 2 ^ (1472 * 192) :=
    (congrArg InnerPowerStage.mod192Full hmk).trans (by change 1 <<< (1472 * 192) = _; rw [Nat.shiftLeft_eq, one_mul])
  have hmask192 : fst.base.mask192Full = 2 ^ (1472 * 192) - 1 :=
    (congrArg InnerPowerStage.mask192Full hmk).trans (by change (1 <<< (1472 * 192)) - 1 = _; rw [Nat.shiftLeft_eq, one_mul])
  have hbias192 : fst.base.bias192Full = repLimbMaskStrict 1472 192 (1 <<< 190) := congrArg InnerPowerStage.bias192Full hmk
  have hspec192 : fst.base.spec192 = mkSwarSumSpec 1472 192 190 11 := congrArg InnerPowerStage.spec192 hmk
  have hexp36 : fst.base.exp36To192 = mkExpandStrideSteps 11 36 192 := congrArg InnerPowerStage.exp36To192 hmk
  have heven192 : fst.base.evenComb192 = repLimbMaskStrict 736 384 ((1 <<< 192) - 1) := congrArg InnerPowerStage.evenComb192 hmk
  have hodd192 : fst.base.oddTwo36_192 = (repLimbMaskStrict 736 384 (1 <<< 36)) <<< 192 := congrArg InnerPowerStage.oddTwo36_192 hmk
  have hrep131 : fst.base.rep1472_192_131 = repLimbMaskStrict 1472 192 (1 <<< 131) := congrArg InnerPowerStage.rep1472_192_131 hmk
  have hsfM1 : fst.base.rep1472_192_sfMinus1 = repLimbMaskStrict 1472 192 ((1 <<< 64) - 1) := congrArg InnerPowerStage.rep1472_192_sfMinus1 hmk
  have hmask120 : fst.base.rep1472_192_mask120 = repLimbMaskStrict 1472 192 ((1 <<< 120) - 1) := congrArg InnerPowerStage.rep1472_192_mask120 hmk
  have hrep1 : fst.base.rep1472_192_1 = repLimbMaskStrict 1472 192 1 := congrArg InnerPowerStage.rep1472_192_1 hmk
  clear hmk hst_eq
  dsimp (config := { iota := false }) only [state'] at hok' ⊢
  simp (config := { dsimp := false }) only [innerFastOneStep] at hok' ⊢
  by_cases hpre : (state.okAll && fst.tilesOk) = true
  · have hnot_pre : (!(state.okAll && fst.tilesOk)) = false := by simp [hpre]
    simp only [hnot_pre, Bool.false_eq_true, ↓reduceIte] at hok' ⊢
    obtain ⟨hok_prev, htilesOk⟩ := Bool.and_eq_true _ _ |>.mp hpre
    obtain ⟨htiles_len, htiles_valid, hbiasE, hbiasO⟩ := htiles_fn htilesOk
    have huAll_def : ((state.curMod + fst.base.biasL) &&& fst.base.maskL) = unbiasTwosInner mBuf state.curMod :=
      unbiasTwosInner_eq_raw mBuf state.curMod fst.base.biasL fst.base.maskL hbiasL hmaskL
    have hswarL_eta : ∀ {α : Type} (k : Bool → ℕ → α),
        swarSumAbsCPS fst.base.specL (unbiasTwosInner mBuf state.curMod) k =
          k (swarGuardOk (mkSwarSumSpec lBuf 160 158 depthL) (unbiasTwosInner mBuf state.curMod))
            (swarSumAbs (mkSwarSumSpec lBuf 160 158 depthL) (unbiasTwosInner mBuf state.curMod)) :=
      fun k => swarSumAbsCPS_eq_of_spec _ _ hspecL _ k
    simp (config := { dsimp := false }) only [withStrictNat_eq, headD_drop_eq_getD] at hok' ⊢
    rw [huAll_def, hswarL_eta, hmBuf, hrev512] at hok' ⊢
    set uAll := unbiasTwosInner mBuf state.curMod
    set gOkL := swarGuardOk (mkSwarSumSpec lBuf 160 158 depthL) uAll
    set w1N := swarSumAbs (mkSwarSumSpec lBuf 160 158 depthL) uAll
    set uFromM511 := uAll >>> ((mBuf - 511) * 160)
    set uLo511 := uFromM511 &&& ((1 <<< (511 * 160)) - 1)
    set c0U := (uFromM511 >>> (511 * 160)) &&& ((1 <<< 160) - 1)
    set uHi511 := (uFromM511 >>> (512 * 160)) &&& ((1 <<< (511 * 160)) - 1)
    set uHi512 := uHi511 + ((1 <<< 158) <<< (511 * 160))
    set uLoFwd512 := applyRev512_160 mkRev512Steps160 ((1 <<< 158) + (uLo511 <<< 160))
    set c0Abs := if c0U ≥ (1 <<< 158) then c0U - (1 <<< 158) else (1 <<< 158) - c0U
    set c0Mod :=
      if c0U > (1 <<< 158) then (c0U - (1 <<< 158)) * fst.g0P
      else if c0U < (1 <<< 158) then
        (fst.base.mod192Full - ((((1 <<< 158) - c0U) * fst.g0P) &&& fst.base.mask192Full)) &&& fst.base.mask192Full
      else 0
    have hcon_sound := contractSuperTiles_sound 16 0 fst.tiles16 uHi512 uLoFwd512
      0 0 0 0 0 0 0 0 0 uHi512 uLoFwd512 rfl htiles_len
      (fun i hi => by simpa using htiles_valid i hi)
      (by simp) (by simp)
    generalize contractSuperTiles16 ((1 <<< 160) - 1) (1 <<< 159) (1 <<< 72)
        fst.tiles16 uHi512 uLoFwd512 0 0 0 0 0 0 0 0 0 = cRes at hcon_sound hok' ⊢
    rcases cRes with ⟨ae0, ae1, ae2, ae3, ao0, ao1, ao2, ao3, treeCS⟩
    simp (config := { dsimp := false }) only [withStrictNat_eq, sumSqCeilDiff192FastCPS_eta] at hok' ⊢
    set evModesMod := merge4Streams272To192Mod fst.base fst.rep368_272_b190 fst.exp272To768
      ae0 ae1 ae2 ae3 fst.biasE0 fst.biasE1 fst.biasE2 fst.biasE3
    set odModesMod := merge4Streams272To192Mod fst.base fst.rep368_272_b190 fst.exp272To768
      ao0 ao1 ao2 ao3 fst.biasO0 fst.biasO1 fst.biasO2 fst.biasO3
    set sumAbsCS := c0Abs + treeCS
    set tEvP := expandAlt36To192 fst.base (allInnerEvenRows36.getD n 0)
    set tOdP := expandAlt36To192 fst.base (allInnerOddRows36.getD n 0)
    set diffEvMod := (c0Mod + evModesMod + (fst.base.mod192Full - tEvP)) &&& fst.base.mask192Full
    set diffOdMod := (odModesMod + (fst.base.mod192Full - tOdP)) &&& fst.base.mask192Full
    set radCoord64 := (sumAbsCS * 65536 + (1 <<< 64) - 1) >>> 64
    set pEv := sumSqCeilPair fst radCoord64 diffEvMod
    set pOd := sumSqCeilPair fst radCoord64 diffOdMod
    set etaWit := innerEtaHi64.getD (n - 1) 0
    set curNeg := uAll < fst.base.biasL
    set curMag := if curNeg then fst.base.biasL - uAll else uAll - fst.base.biasL
    set magProd := (curMag * fst.e1Mag) &&& fst.base.maskP
    set rawP := if curNeg != fst.e1Neg then (fst.base.modP - magProd) &&& fst.base.maskP else magProd
    set uP := (rawP + fst.base.biasP) &&& fst.base.maskP
    set uTLo := uP &&& fst.base.maskTail
    set uTHi := uP >>> ((160 + fst.base.lBuf) * 160)
    have hflags :
        gOkL = true ∧ pEv.1 = true ∧ pOd.1 = true ∧
        w1N < 2 ^ 71 ∧ state.errCur + 1 ≤ etaWit ∧
        pEv.2 + pOd.2 ≤ (etaWit - state.errCur - 1) ^ 2 ∧
        (if n < 632 then
          (swarSumAbsCPS fst.base.specTail uTLo (fun g _ => g) &&
            swarSumAbsCPS fst.base.specTail uTHi (fun g _ => g))
         else true) = true := by
      have h71 : (1 <<< 71 : ℕ) = 2 ^ 71 := by decide
      by_cases hlt632 : n < 632
      · simp (config := { dsimp := false }) only [hlt632, ↓reduceIte, withStrictNat_eq] at hok' ⊢
        rw [swarSumAbsCPS_eta_local fst.base.specTail uTLo] at hok'
        conv at hok' => arg 1; rw [swarSumAbsCPS_eta_local fst.base.specTail uTHi]
        simp (config := { dsimp := false }) only [withStrictNat_eq, Bool.and_eq_true, decide_eq_true_eq] at hok'
        rcases hok' with ⟨⟨⟨⟨⟨⟨_, _⟩, hgL⟩, hgEv⟩, hgOd⟩, hgTail⟩, ⟨⟨hw71, heta_ge⟩, hsq_le⟩⟩
        exact ⟨hgL, hgEv, hgOd, h71 ▸ hw71, heta_ge, by simpa only [sq] using hsq_le,
          Bool.and_eq_true _ _ |>.mpr hgTail⟩
      · simp (config := { dsimp := false }) only [hlt632, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hok' ⊢
        rcases hok' with ⟨⟨⟨⟨⟨⟨_, _⟩, hgL⟩, hgEv⟩, hgOd⟩, _⟩, ⟨⟨hw71, heta_ge⟩, hsq_le⟩⟩
        exact ⟨hgL, hgEv, hgOd, h71 ▸ hw71, heta_ge, by simpa only [sq] using hsq_le, trivial⟩
    rcases hflags with ⟨hgOkL, hpEv_ok, hpOd_ok, hw1N_lt, heta_ge, hsqDisc_le, hgTail_branch⟩
    obtain ⟨huAll_lt, hw1N_eq_raw⟩ := swarSumAbs_sound lBuf 160 158 depthL uAll
      (by decide) (by dsimp only [lBuf]; omega_safe) hpow (by decide) (by omega_safe) hgOkL
    have hw1N_eq : w1N = ∑ i ∈ Finset.range (2 * mBuf + 1), (biasedLimbInner uAll i).natAbs :=
      hw1N_eq_raw
    have hlimb_le_w1N : ∀ idx < lBuf, (biasedLimbInner uAll idx).natAbs ≤ w1N := by
      intro idx hidx
      rw [hw1N_eq]
      exact Finset.single_le_sum (f := fun i => (biasedLimbInner uAll i).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hidx)
    obtain ⟨hc0_eq, hHi511, hLo511, hmodes511⟩ :=
      innerFast_extract_modes mBuf uAll (by omega_safe)
    have hmodes_bd : ∀ idx < 512,
        (biasedLimbInner uHi512 idx).natAbs < 2 ^ 71 ∧
        (biasedLimbInner uLoFwd512 idx).natAbs < 2 ^ 71 := by
      intro idx hidx
      by_cases h511 : idx < 511
      · rw [(hmodes511 idx h511).1, (hmodes511 idx h511).2]
        exact ⟨lt_of_le_of_lt (hlimb_le_w1N _ (by dsimp only [lBuf]; omega_safe)) hw1N_lt,
          lt_of_le_of_lt (hlimb_le_w1N _ (by dsimp only [lBuf]; omega_safe)) hw1N_lt⟩
      · have h511_eq : idx = 511 := by omega_safe
        subst h511_eq; rw [hHi511, hLo511]; exact ⟨by decide, by decide⟩
    have hcon_applied := hcon_sound hmodes_bd
      (fun c _ => by cases c with | zero => simp | succ c => cases c with | zero => simp | succ c => cases c <;> simp)
      (fun c _ => by cases c with | zero => simp | succ c => cases c with | zero => simp | succ c => cases c <;> simp)
      (by simp)
    dsimp only at hcon_applied
    rcases hcon_applied with ⟨htreeCS_eq, hae_eq, hao_eq⟩
    have hc0_bd : (biasedLimbInner uAll mBuf).natAbs < 2 ^ 71 :=
      lt_of_le_of_lt (hlimb_le_w1N mBuf (by dsimp only [lBuf]; omega_safe)) hw1N_lt
    obtain ⟨hDev_bd, hDod_bd, hdiffEv_dvd, hdiffOd_dvd⟩ :=
      innerFast_diffEvOd_sound mBuf n hm_lo hn_hi fst
        hmod192 hmask192 hbias192 hexp36 heven192 hodd192 hrep131 hrep272 hexp272 hg0P
        hbiasE hbiasO uAll c0U uHi512 uLoFwd512 hc0_eq hc0_bd hmodes_bd
        ae0 ae1 ae2 ae3 ao0 ao1 ao2 ao3 hae_eq hao_eq
    have hsqEv_sound := sumSqCeilPair_sound fst
      (Or.inr ⟨hmod192, hmask192, hbias192, hspec192, hsfM1, hmask120, hrep1⟩)
      hrev2048 hlm192 hm40 radCoord64 diffEvMod
      (innerDiffEv mBuf n uAll uHi512 uLoFwd512) hDev_bd hdiffEv_dvd hpEv_ok
    have hsqOd_sound := sumSqCeilPair_sound fst
      (Or.inr ⟨hmod192, hmask192, hbias192, hspec192, hsfM1, hmask120, hrep1⟩)
      hrev2048 hlm192 hm40 radCoord64 diffOdMod
      (innerDiffOd n uHi512 uLoFwd512) hDod_bd hdiffOd_dvd hpOd_ok
    have hl2_n :
        (∑ k ∈ Finset.range 2944, ‖innerExactComplex n k - innerQuantComplex n k‖ ^ 2) ≤
          ((etaWit : ℝ) / (2 : ℝ) ^ 64) ^ 2 :=
      innerFast_l2_step_bound mBuf n state.errCur etaWit w1N c0Abs treeCS radCoord64 pEv.2 pOd.2
        uAll uHi512 uLoFwd512 hm_lo heta_ge hw1N_lt hw1N_eq hcur hmodes511 htreeCS_eq rfl
        hsqEv_sound hsqOd_sound hsqDisc_le
    refine ⟨hok_prev, ?_, hl2_n, fun hlt632 y => ?_⟩
    · by_cases hlt632 : n < 632
      · simp (config := { dsimp := false }) only [hlt632, ↓reduceIte]
        try rw [swarSumAbsCPS_eta_local fst.base.specTail uTLo]
        try rw [swarSumAbsCPS_eta_local fst.base.specTail uTHi]
      · simp (config := { dsimp := false }) only [hlt632, ↓reduceIte]
    · simp (config := { dsimp := false }) only [hlt632, ↓reduceIte] at hgTail_branch ⊢
      rw [swarSumAbsCPS_eta_local fst.base.specTail uTLo]
      rw [swarSumAbsCPS_eta_local fst.base.specTail uTHi]
      exact innerFast_next_step_bound mBuf depthL n hm_lo hm_hi hpow hdepth
        state.curMod state.errCur w1N hw1N_lt huAll_lt hw1N_eq hcur hgTail_branch y
  · have hnot_pre : (!(state.okAll && fst.tilesOk)) = true := by
      cases hb : (state.okAll && fst.tilesOk)
      · rfl
      · exfalso; exact hpre hb
    simp only [hnot_pre, ↓reduceIte, Bool.false_eq_true] at hok'

end

end TruthMines.RealGrothendieckConstant
