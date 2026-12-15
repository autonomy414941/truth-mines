import TruthMines.RealGrothendieckConstant.InnerWaveHermiteOneStep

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

lemma runInnerStageStepsFast_sound (mBuf depthL : ℕ)
    (hm_lo : 512 ≤ mBuf) (hm_hi : mBuf ≤ 5344)
    (hpow : 2 * mBuf + 1 ≤ 2 ^ depthL) (hdepth : depthL ≤ 14) :
    ∀ (steps nStart : ℕ) (state : InnerWaveState),
      1 ≤ nStart →
      nStart + steps ≤ 633 →
      (∀ y : ℝ,
        ‖evalLaurentInnerC mBuf (unbiasTwosInner mBuf state.curMod) y -
          Complex.exp (((((nStart : ℝ) / 4) * innerPeriodicWave y : ℝ) : ℂ) * Complex.I)‖ ≤
        (state.errCur : ℝ) / (2 : ℝ) ^ 64) →
      let fst := mkInnerFastStageVal mBuf depthL innerSeedE1Twos321
      let sEnd := runInnerStageStepsFast fst innerSeedErrE1 steps nStart
        (allInnerEvenRows36.drop nStart) (allInnerOddRows36.drop nStart)
        (innerEtaHi64.drop (nStart - 1)) (outerGershColNormHi32.drop nStart) state
      sEnd.okAll = true →
        state.okAll = true ∧
        sEnd.propAcc96 = state.propAcc96 +
          ∑ j ∈ Finset.range steps,
            4 * (innerEtaHi64.getD (nStart + j - 1) 0) *
              (outerGershColNormHi32.getD (nStart + j) 0) ∧
        (∀ j < steps,
          (∑ k ∈ Finset.range 2944,
            ‖innerExactComplex (nStart + j) k - innerQuantComplex (nStart + j) k‖ ^ 2) ≤
          ((innerEtaHi64.getD (nStart + j - 1) 0 : ℝ) / (2 : ℝ) ^ 64) ^ 2) ∧
        (nStart + steps ≤ 632 →
          ∀ y : ℝ,
            ‖evalLaurentInnerC mBuf (unbiasTwosInner mBuf sEnd.curMod) y -
              Complex.exp ((((((nStart + steps : ℕ) : ℝ) / 4) * innerPeriodicWave y : ℝ) : ℂ) * Complex.I)‖ ≤
            (sEnd.errCur : ℝ) / (2 : ℝ) ^ 64) := by
  intro steps
  induction steps with
  | zero =>
      intro nStart state _ _ hcur fst sEnd hok
      refine ⟨hok, by simp [sEnd, runInnerStageStepsFast], fun _ h => by omega_safe,
        fun _ y => by simpa [sEnd, runInnerStageStepsFast] using hcur y⟩
  | succ steps ih =>
      intro nStart state hn_lo hn_hi hcur fst sEnd hok
      dsimp (config := { iota := false }) only [sEnd] at hok ⊢; simp (config := { dsimp := false }) only [runInnerStageStepsFast] at hok ⊢
      simp (config := { dsimp := false }) only [withStrictInnerWaveState_eq, withStrictNat_eq, withStrictList_eq,
        dropStrict_eq_drop, List.drop_drop, show nStart - 1 + 1 = nStart + 1 - 1 by omega_safe,
        Nat.add_comm 1 nStart] at hok ⊢
      set st1 := innerFastOneStep fst innerSeedErrE1 nStart
        (allInnerEvenRows36.drop nStart) (allInnerOddRows36.drop nStart)
        (innerEtaHi64.drop (nStart - 1)) (outerGershColNormHi32.drop nStart) state
      -- First notice `runInnerStageStepsFast ... st1` requires `st1.okAll = true`:
      have hst1_ok : st1.okAll = true := by
        by_contra hfalse
        have hst1_f : st1.okAll = false := Bool.eq_false_iff.mpr hfalse
        have hprop_false : ∀ (s : ℕ) (n : ℕ) (a b c d : List ℕ) (st0 : InnerWaveState),
            st0.okAll = false →
            (runInnerStageStepsFast fst innerSeedErrE1 s n a b c d st0).okAll = false := by
          intro s; induction s with
          | zero => intros _ _ _ _ _ st0 hf; exact hf
          | succ s ihs =>
              intro n a b c d st0 hf
              simp only [runInnerStageStepsFast, withStrictInnerWaveState_eq,
                withStrictNat_eq, withStrictList_eq]
              refine ihs _ _ _ _ _ _ ?_
              simp (config := { dsimp := false }) only [innerFastOneStep]; simp (config := { dsimp := false }) [hf]
        rw [hprop_false _ _ _ _ _ _ _ hst1_f] at hok; cases hok
      obtain ⟨hok0, hprop1, hl2_0, hnext1⟩ :=
        innerFastOneStep_sound mBuf depthL hm_lo hm_hi hpow hdepth nStart hn_lo (by omega_safe)
          state hcur hst1_ok
      -- If `steps = 0`, we don't even need `nStart < 632`! Handle `steps = 0` vs `steps > 0`:
      rcases steps with _ | steps'
      · simp only [runInnerStageStepsFast, Finset.range_one, Finset.sum_singleton,
          Nat.add_zero] at hok ⊢
        refine ⟨hok0, hprop1, fun j hj => ?_, fun hle632 => hnext1 (by omega_safe)⟩
        rcases Nat.lt_one_iff.mp hj with rfl
        simpa using hl2_0
      · have hlt632 : nStart < 632 := by omega_safe
        obtain ⟨_, hprop_rest, hl2_rest, hnext_rest⟩ :=
          ih (nStart + 1) st1 (by omega_safe) (by omega_safe) (hnext1 hlt632) hok
        refine ⟨hok0, ?_, fun j hj => ?_, fun hle632 => ?_⟩
        · rw [hprop_rest, hprop1]
          conv_rhs => rw [Finset.sum_range_succ', Nat.add_zero]
          have hshift :
              (∑ k ∈ Finset.range (steps' + 1),
                4 * innerEtaHi64.getD (nStart + 1 + k - 1) 0 *
                  outerGershColNormHi32.getD (nStart + 1 + k) 0) =
              ∑ k ∈ Finset.range (steps' + 1),
                4 * innerEtaHi64.getD (nStart + (k + 1) - 1) 0 *
                  outerGershColNormHi32.getD (nStart + (k + 1)) 0 :=
            Finset.sum_congr rfl fun k _ => by
              have : nStart + 1 + k = nStart + (k + 1) := by omega_safe
              rw [this]
          rw [hshift]; ring
        · rcases j with _ | j
          · simpa using hl2_0
          · have h := hl2_rest j (by omega_safe)
            have : nStart + 1 + j = nStart + (j + 1) := by omega_safe
            rwa [this] at h
        · have h := hnext_rest (by omega_safe)
          have : nStart + 1 + (steps' + 1) = nStart + (steps' + 1 + 1) := by omega_safe
          rwa [this] at h


end

end TruthMines.RealGrothendieckConstant
