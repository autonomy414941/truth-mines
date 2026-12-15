import TruthMines.RealGrothendieckConstant.InnerWaveHermiteSeedBase

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

open scoped BigOperators Real
open MeasureTheory ProbabilityTheory

namespace TruthMines.RealGrothendieckConstant

noncomputable section

private lemma evalLaurentInnerC_0_sfNat (y : ℝ) :
    evalLaurentInnerC 0 (unbiasTwosInner 0 (1 <<< 64)) y = 1 := by
  unfold evalLaurentInnerC
  simp only [Nat.mul_zero, zero_add, Finset.range_one, Finset.sum_singleton, CharP.cast_eq_zero,
    sub_self, Int.cast_zero, zero_div, zero_mul, Complex.exp_zero, mul_one]
  rw [biasedLimbInner_unbiasTwosInner_zero_sf]
  norm_num

private lemma evalLaurentInnerC_160_accZero (y : ℝ) :
    evalLaurentInnerC 160
      (unbiasTwosInner 160 (addCenteredTwos160CPS 160 0 0 (1 <<< 64) (fun g r => (g, r))).2) y = 1 := by
  have h0_limb := unbiasTwosInner_160_zero_facts.1
  have h0_limbs := unbiasTwosInner_160_zero_facts.2
  have h0_eval : evalLaurentInnerC 160 (unbiasTwosInner 160 0) y = 0 := by
    unfold evalLaurentInnerC
    refine Finset.sum_eq_zero fun idx hidx => ?_
    rw [Finset.mem_range] at hidx
    rw [h0_limb idx hidx]; simp
  rw [addCenteredTwosInner_eval 160 0 0 (1 <<< 64) (by decide) (by decide) (by decide) _ rfl
    (fun i hi => by
      rcases Nat.lt_one_iff.mp hi with rfl
      have h1 : biasedLimbInner (unbiasTwosInner 160 0) 160 = 0 := h0_limb 160 (by decide)
      have h2 := biasedLimbInner_unbiasTwosInner_zero_sf
      rw [Nat.sub_zero, Nat.add_zero, h1, h2]; norm_num)
    h0_limbs y, h0_eval, evalLaurentInnerC_0_sfNat y, zero_add]

attribute [local irreducible]
  innerSeedE1Twos321 innerZTwos
  sumAbsTwos160CPS convInnerSeedCPS addCenteredTwos160CPS unbiasTwosInner
  runInnerSqPure runInnerTayPure
  mkSwarSumSpec swarGuardOk swarSumAbs evalLaurentInnerC

private lemma sq_unpack (rem eCur errCur : ℕ) (gAcc gE : Bool) (w1Ec : ℕ)
    (he : sumAbsTwos160CPS 160 eCur (fun g w => (g, w)) = (gE, w1Ec))
    (gSq : Bool) (eNext mSq eSq : ℕ)
    (hsq : convInnerSeedCPS eCur 160 eCur 160 160 1 (fun g o mO e => (g, o, mO, e)) = (gSq, eNext, mSq, eSq)) :
    runInnerSqPure (rem + 1) eCur errCur gAcc =
      runInnerSqPure rem eNext ((errCur * ((1 <<< 64) + w1Ec) + (1 <<< 64) - 1) / (1 <<< 64) + eSq)
        (gAcc && gE && gSq && (w1Ec < (1 <<< 70))) := by
  rw [runInnerSqPure_succ]
  change sumAbsTwos160CPS 160 eCur (fun gE' w1Ec' =>
    convInnerSeedCPS eCur 160 eCur 160 160 1 (fun gSq' eNext' _ eSq' =>
      runInnerSqPure rem eNext' ((errCur * ((1 <<< 64) + w1Ec') + (1 <<< 64) - 1) / (1 <<< 64) + eSq')
        (gAcc && gE' && gSq' && (w1Ec' < (1 <<< 70))))) = _
  rw [sumAbsTwos160CPS_eta, he]
  change convInnerSeedCPS eCur 160 eCur 160 160 1 (fun gSq' eNext' _ eSq' =>
    runInnerSqPure rem eNext' ((errCur * ((1 <<< 64) + w1Ec) + (1 <<< 64) - 1) / (1 <<< 64) + eSq')
      (gAcc && gE && gSq' && (w1Ec < (1 <<< 70)))) = _
  rw [convInnerSeedCPS_eta, hsq]

private lemma tay_unpack (rem m term mTerm acc errT sumErrT : ℕ) (gAcc : Bool)
    (gTW : Bool) (termW1 : ℕ)
    (ht : sumAbsTwos160CPS mTerm term (fun g w => (g, w)) = (gTW, termW1))
    (gC : Bool) (nt mNt eS : ℕ)
    (hc : convInnerSeedCPS term mTerm innerZTwos 36 160 m (fun g o mO e => (g, o, mO, e)) = (gC, nt, mNt, eS))
    (gA : Bool) (w1A : ℕ)
    (ha : sumAbsTwos160CPS 160 acc (fun g w => (g, w)) = (gA, w1A))
    (gN : Bool) (w1N : ℕ)
    (hn : sumAbsTwos160CPS mNt nt (fun g w => (g, w)) = (gN, w1N))
    (gAdd : Bool) (acc' : ℕ)
    (hadd : addCenteredTwos160CPS 160 mNt acc nt (fun g r => (g, r)) = (gAdd, acc')) :
    let errT' := (errT * innerZWOne + innerZSpec.2 * termW1 + innerZSpec.2 * errT + m * (1 <<< 64) - 1) /
      (m * (1 <<< 64)) + eS
    let okStep := gTW && decide (termW1 * innerZWOne < 2 ^ 158) && gC &&
      gA && decide (w1A < 2 ^ 157) && gN && decide (w1N < 2 ^ 157) && gAdd
    runInnerTayPure (rem + 1) m term mTerm acc errT sumErrT gAcc =
      runInnerTayPure rem (m + 1) nt mNt acc' errT' (sumErrT + errT') (gAcc && okStep) := by
  intro errT' okStep
  rw [runInnerTayPure_succ]
  change sumAbsTwos160CPS mTerm term (fun gTW' termW1' =>
    convInnerSeedCPS term mTerm innerZTwos 36 160 m (fun gC' nt' mNt' eS' =>
      let errT'' := (errT * innerZWOne + innerZSpec.2 * termW1' + innerZSpec.2 * errT + m * (1 <<< 64) - 1) /
        (m * (1 <<< 64)) + eS'
      sumAbsTwos160CPS 160 acc (fun gA' w1A' =>
        sumAbsTwos160CPS mNt' nt' (fun gN' w1N' =>
          addCenteredTwos160CPS 160 mNt' acc nt' (fun gAdd' acc'' =>
            let okStep' := gTW' && decide (termW1' * innerZWOne < 2 ^ 158) && gC' &&
              gA' && decide (w1A' < 2 ^ 157) && gN' && decide (w1N' < 2 ^ 157) && gAdd'
            runInnerTayPure rem (m + 1) nt' mNt' acc'' errT'' (sumErrT + errT'') (gAcc && okStep')))))) = _
  rw [sumAbsTwos160CPS_eta, ht]
  change convInnerSeedCPS term mTerm innerZTwos 36 160 m (fun gC' nt' mNt' eS' =>
    let errT'' := (errT * innerZWOne + innerZSpec.2 * termW1 + innerZSpec.2 * errT + m * (1 <<< 64) - 1) /
      (m * (1 <<< 64)) + eS'
    sumAbsTwos160CPS 160 acc (fun gA' w1A' =>
      sumAbsTwos160CPS mNt' nt' (fun gN' w1N' =>
        addCenteredTwos160CPS 160 mNt' acc nt' (fun gAdd' acc'' =>
          let okStep' := gTW && decide (termW1 * innerZWOne < 2 ^ 158) && gC' &&
            gA' && decide (w1A' < 2 ^ 157) && gN' && decide (w1N' < 2 ^ 157) && gAdd'
          runInnerTayPure rem (m + 1) nt' mNt' acc'' errT'' (sumErrT + errT'') (gAcc && okStep'))))) = _
  rw [convInnerSeedCPS_eta, hc]
  change sumAbsTwos160CPS 160 acc (fun gA' w1A' =>
    sumAbsTwos160CPS mNt nt (fun gN' w1N' =>
      addCenteredTwos160CPS 160 mNt acc nt (fun gAdd' acc'' =>
        let okStep' := gTW && decide (termW1 * innerZWOne < 2 ^ 158) && gC &&
          gA' && decide (w1A' < 2 ^ 157) && gN' && decide (w1N' < 2 ^ 157) && gAdd'
        runInnerTayPure rem (m + 1) nt mNt acc'' errT' (sumErrT + errT') (gAcc && okStep')))) = _
  rw [sumAbsTwos160CPS_eta, ha]
  change sumAbsTwos160CPS mNt nt (fun gN' w1N' =>
    addCenteredTwos160CPS 160 mNt acc nt (fun gAdd' acc'' =>
      let okStep' := gTW && decide (termW1 * innerZWOne < 2 ^ 158) && gC &&
        gA && decide (w1A < 2 ^ 157) && gN' && decide (w1N' < 2 ^ 157) && gAdd'
      runInnerTayPure rem (m + 1) nt mNt acc'' errT' (sumErrT + errT') (gAcc && okStep'))) = _
  rw [sumAbsTwos160CPS_eta, hn]
  change addCenteredTwos160CPS 160 mNt acc nt (fun gAdd' acc'' =>
    let okStep' := gTW && decide (termW1 * innerZWOne < 2 ^ 158) && gC &&
      gA && decide (w1A < 2 ^ 157) && gN && decide (w1N < 2 ^ 157) && gAdd'
    runInnerTayPure rem (m + 1) nt mNt acc'' errT' (sumErrT + errT') (gAcc && okStep')) = _
  rw [addCenteredTwos160CPS_eta, hadd]

private lemma runInnerSqPure_sound (y : ℝ) :
    ∀ (r eC errC : ℕ) (gS : Bool) (θ : ℝ),
      (runInnerSqPure r eC errC gS).1 = true →
      ‖evalLaurentInnerC 160 (unbiasTwosInner 160 eC) y -
        Complex.exp ((θ : ℂ) * Complex.I)‖ ≤ (errC : ℝ) / (2 : ℝ) ^ 64 →
      ‖evalLaurentInnerC 160 (unbiasTwosInner 160 (runInnerSqPure r eC errC gS).2.1) y -
        Complex.exp ((((2 : ℝ) ^ r * θ : ℝ) : ℂ) * Complex.I)‖ ≤
        ((runInnerSqPure r eC errC gS).2.2 : ℝ) / (2 : ℝ) ^ 64 := by
  have hsf_eq : ((1 <<< 64 : ℕ) : ℝ) = (2 : ℝ) ^ 64 := by norm_num [Nat.shiftLeft_eq]
  intro r
  induction r with
  | zero =>
      intro eC errC gS θ _ heC
      simpa [runInnerSqPure_zero] using heC
  | succ r ih =>
      intro eC errC gS θ hsq_ok heC
      rcases heSum : sumAbsTwos160CPS 160 eC (fun g w => (g, w)) with ⟨gE, w1Ec⟩
      rcases hsqRes : convInnerSeedCPS eC 160 eC 160 160 1 (fun g o mO e => (g, o, mO, e)) with ⟨gSq, eNext, mSq, eSq⟩
      rw [sq_unpack r eC errC gS gE w1Ec heSum gSq eNext mSq eSq hsqRes] at hsq_ok ⊢
      set sfNat : ℕ := 1 <<< 64
      set errNext := (errC * (sfNat + w1Ec) + sfNat - 1) / sfNat + eSq
      have hflags := runInnerSqPure_flag r eNext errNext _ hsq_ok
      simp (config := { dsimp := false }) only [Bool.and_eq_true, decide_eq_true_eq] at hflags
      rcases hflags with ⟨⟨⟨_, hgE⟩, hgSq⟩, hw1_lt⟩
      have hgE_guard : swarGuardOk (mkSwarSumSpec (2 * 160 + 1) 160 158 10) (unbiasTwosInner 160 eC) = true ∧
          swarSumAbs (mkSwarSumSpec (2 * 160 + 1) 160 158 10) (unbiasTwosInner 160 eC) = w1Ec := by
        have hs : sumAbsTwos160CPS 160 eC (fun g w => (g, w)) = (true, w1Ec) := by
          rw [heSum, hgE]
        rw [sumAbsTwosInner_sound 160 eC] at hs
        exact Prod.mk.injEq _ _ _ _ |>.mp hs
      have he_norm : ‖evalLaurentInnerC 160 (unbiasTwosInner 160 eC) y‖ ≤ (w1Ec : ℝ) / (2 : ℝ) ^ 64 := by
        rw [← hgE_guard.2]
        exact sumAbsTwosInner_norm_le (m := 160) (polyTwos := eC) (by decide) (by decide) hgE_guard.1 y
      have hconv0 := convInnerSeed_eval_bound eC 160 eC 160 160 1
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (cauchyBound_of_lOne eC 160 eC 160 (by decide) (by decide) hgE_guard.1 hgE_guard.1
          (by
            rw [hgE_guard.2]
            rw [Nat.shiftLeft_eq, one_mul] at hw1_lt
            exact lt_of_lt_of_le (Nat.mul_lt_mul'' hw1_lt hw1_lt) (by norm_num)))
        (by rw [convInnerSeedCPS_eta, hsqRes]; exact hgSq) y
      rw [convInnerSeedCPS_eta, hsqRes] at hconv0
      have hconv : ‖evalLaurentInnerC 160 (unbiasTwosInner 160 eNext) y -
          (evalLaurentInnerC 160 (unbiasTwosInner 160 eC) y *
            evalLaurentInnerC 160 (unbiasTwosInner 160 eC) y) / (1 : ℂ)‖ ≤
          (eSq : ℝ) / (2 : ℝ) ^ 64 := by
        simpa only [show (if 160 + 160 ≤ 160 then 160 + 160 else 160) = 160 by decide, Nat.cast_one] using hconv0
      have heNext_err :
          ‖evalLaurentInnerC 160 (unbiasTwosInner 160 eNext) y -
            Complex.exp ((((2 : ℝ) * θ : ℝ) : ℂ) * Complex.I)‖ ≤
            (errNext : ℝ) / (2 : ℝ) ^ 64 := by
        set F : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
        set E : ℂ := evalLaurentInnerC 160 (unbiasTwosInner 160 eC) y
        have hF_sq : F * F = Complex.exp ((((2 : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        have hF_norm : ‖F‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
        have hid : evalLaurentInnerC 160 (unbiasTwosInner 160 eNext) y - F * F =
            (evalLaurentInnerC 160 (unbiasTwosInner 160 eNext) y - (E * E) / (1 : ℂ)) +
            (E - F) * (E + F) := by ring
        rw [← hF_sq, hid]
        refine (norm_add_le _ _).trans ?_
        have hprod : ‖(E - F) * (E + F)‖ ≤
            (((errC * (sfNat + w1Ec) + sfNat - 1) / sfNat : ℕ) : ℝ) / (2 : ℝ) ^ 64 := by
          rw [norm_mul]
          have hsum_ef : ‖E + F‖ ≤ ((sfNat + w1Ec : ℕ) : ℝ) / (2 : ℝ) ^ 64 := by
            refine (norm_add_le E F).trans ?_
            rw [hF_norm]
            push_cast [hsf_eq]
            rw [add_div, div_self (by positivity)]
            linarith [he_norm]
          calc ‖E - F‖ * ‖E + F‖
              ≤ ((errC : ℝ) / (2 : ℝ) ^ 64) * (((sfNat + w1Ec : ℕ) : ℝ) / (2 : ℝ) ^ 64) :=
                mul_le_mul heC hsum_ef (norm_nonneg _) (by positivity)
            _ = ((errC * (sfNat + w1Ec) : ℕ) : ℝ) / (2 : ℝ) ^ 64 / (2 : ℝ) ^ 64 := by
                push_cast; ring
            _ ≤ (((errC * (sfNat + w1Ec) + sfNat - 1) / sfNat : ℕ) : ℝ) / (2 : ℝ) ^ 64 := by
                refine div_le_div_of_nonneg_right ?_ (by positivity)
                rw [div_le_iff₀ (by positivity)]
                have hle : errC * (sfNat + w1Ec) ≤
                    ((errC * (sfNat + w1Ec) + sfNat - 1) / sfNat) * sfNat :=
                  le_ceil_div_mul (errC * (sfNat + w1Ec)) sfNat (by decide)
                have : ((errC * (sfNat + w1Ec) : ℕ) : ℝ) ≤
                    (((errC * (sfNat + w1Ec) + sfNat - 1) / sfNat : ℕ) : ℝ) * (sfNat : ℝ) := by
                  exact_mod_cast hle
                rwa [hsf_eq] at this
        refine (add_le_add hconv hprod).trans ?_
        change _ ≤ (((errC * (sfNat + w1Ec) + sfNat - 1) / sfNat + eSq : ℕ) : ℝ) / (2 : ℝ) ^ 64
        push_cast; rw [add_div, add_comm]
      have hstep := ih eNext errNext _ (2 * θ) hsq_ok heNext_err
      have hpow_θ : (2 : ℝ) ^ r * (2 * θ) = (2 : ℝ) ^ (r + 1) * θ := by rw [pow_succ]; ring
      simpa [hpow_θ] using hstep

private lemma runInnerTayPure_sound (y : ℝ)
    (hgZ_pair : swarGuardOk (mkSwarSumSpec (2 * 36 + 1) 160 158 10) (unbiasTwosInner 36 innerZTwos) = true ∧
      swarSumAbs (mkSwarSumSpec (2 * 36 + 1) 160 158 10) (unbiasTwosInner 36 innerZTwos) = innerZWOne) :
    let z0 : ℂ := Complex.I * ((innerPeriodicWave y / 256 : ℝ) : ℂ)
    ∀ (rem m term mTerm acc errT sumErrT : ℕ) (gAcc : Bool),
      rem + m = 9 → 1 ≤ m → mTerm ≤ 160 →
      (runInnerTayPure rem m term mTerm acc errT sumErrT gAcc).1 = true →
      ‖evalLaurentInnerC mTerm (unbiasTwosInner mTerm term) y -
        z0 ^ (m - 1) / ((m - 1).factorial : ℂ)‖ ≤ (errT : ℝ) / (2 : ℝ) ^ 64 →
      ‖evalLaurentInnerC 160 (unbiasTwosInner 160 acc) y -
        ∑ j ∈ Finset.range m, z0 ^ j / (j.factorial : ℂ)‖ ≤ (sumErrT : ℝ) / (2 : ℝ) ^ 64 →
      ‖evalLaurentInnerC 160 (unbiasTwosInner 160
          (runInnerTayPure rem m term mTerm acc errT sumErrT gAcc).2.1) y -
        Complex.exp ((((innerPeriodicWave y / 4 : ℝ)) : ℂ) * Complex.I)‖ ≤
        ((runInnerTayPure rem m term mTerm acc errT sumErrT gAcc).2.2 : ℝ) / (2 : ℝ) ^ 64 := by
  intro z0
  have hsf_eq : ((1 <<< 64 : ℕ) : ℝ) = (2 : ℝ) ^ 64 := by norm_num [Nat.shiftLeft_eq]
  obtain ⟨hz_err, hz_norm⟩ := innerSeedWave_eval y
  set Z0 : ℂ := evalLaurentInnerC 36 (unbiasTwosInner 36 innerZTwos) y
  intro rem
  induction rem with
  | zero =>
      intro m term mTerm acc errTe sumErrT gAcc hsum _ _ hok _ hacc
      have hm9 : m = 9 := by omega_safe
      subst hm9
      rw [runInnerTayPure_zero] at hok ⊢
      have hf := runInnerSqPure_flag 6 acc (errTe + 1000) _ hok
      simp (config := { dsimp := false }) only [Bool.and_eq_true, decide_eq_true_eq] at hf
      have hsum_le : sumErrT + 185 ≤ errTe + 1000 := hf.2
      have hz0_norm : ‖z0‖ ≤ 1 / 20 := by
        change ‖Complex.I * ((innerPeriodicWave y / 256 : ℝ) : ℂ)‖ ≤ 1 / 20
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 256)]
        have hb := abs_innerPeriodicWave_le y
        linarith
      have htay_rem := norm_cexp_sub_taylor_nine_le hz0_norm
      have h185 : (1 : ℝ) / 10 ^ 17 ≤ (185 : ℝ) / (2 : ℝ) ^ 64 := by norm_num
      have hz0_exp : Complex.exp z0 =
          Complex.exp (((innerPeriodicWave y / 256 : ℝ) : ℂ) * Complex.I) := by
        change Complex.exp (Complex.I * ((innerPeriodicWave y / 256 : ℝ) : ℂ)) = _
        rw [mul_comm]
      have hacc_cexp :
          ‖evalLaurentInnerC 160 (unbiasTwosInner 160 acc) y -
            Complex.exp (((innerPeriodicWave y / 256 : ℝ) : ℂ) * Complex.I)‖ ≤
            ((errTe + 1000 : ℕ) : ℝ) / (2 : ℝ) ^ 64 := by
        rw [← hz0_exp]
        have hid : evalLaurentInnerC 160 (unbiasTwosInner 160 acc) y - Complex.exp z0 =
            (evalLaurentInnerC 160 (unbiasTwosInner 160 acc) y -
              ∑ j ∈ Finset.range 9, z0 ^ j / (j.factorial : ℂ)) -
            (Complex.exp z0 - ∑ j ∈ Finset.range 9, z0 ^ j / (j.factorial : ℂ)) := by ring
        rw [hid]
        refine (norm_sub_le _ _).trans ?_
        have hle_nat : ((sumErrT + 185 : ℕ) : ℝ) ≤ ((errTe + 1000 : ℕ) : ℝ) := by
          exact_mod_cast hsum_le
        push_cast at hle_nat ⊢
        linarith [hacc, htay_rem, h185]
      have hsq6 := runInnerSqPure_sound y 6 acc (errTe + 1000) _ (innerPeriodicWave y / 256) hok hacc_cexp
      have h64 : (2 : ℝ) ^ 6 * (innerPeriodicWave y / 256) = innerPeriodicWave y / 4 := by ring
      simpa [h64] using hsq6
  | succ rem ih =>
      intro m term mTerm acc errT sumErrT gAcc hsum hm1 hmTerm hok hterm hacc
      rcases htSum : sumAbsTwos160CPS mTerm term (fun g w => (g, w)) with ⟨gTW, termW1⟩
      rcases hcRes : convInnerSeedCPS term mTerm innerZTwos 36 160 m (fun g o mO e => (g, o, mO, e)) with ⟨gC, nt, mNt, eS⟩
      rcases haSum : sumAbsTwos160CPS 160 acc (fun g w => (g, w)) with ⟨gA, w1A⟩
      rcases hnSum : sumAbsTwos160CPS mNt nt (fun g w => (g, w)) with ⟨gN, w1N⟩
      rcases haddRes : addCenteredTwos160CPS 160 mNt acc nt (fun g r => (g, r)) with ⟨gAdd, acc'⟩
      have hunp := tay_unpack rem m term mTerm acc errT sumErrT gAcc
        gTW termW1 htSum gC nt mNt eS hcRes gA w1A haSum gN w1N hnSum gAdd acc' haddRes
      rw [hunp] at hok ⊢
      clear hunp
      set sfNat : ℕ := 1 <<< 64
      set errT' := (errT * innerZWOne + innerZSpec.2 * termW1 + innerZSpec.2 * errT + m * sfNat - 1) /
        (m * sfNat) + eS
      have hflags := runInnerTayPure_flag rem (m + 1) nt mNt acc' errT' (sumErrT + errT') _ hok
      simp (config := { dsimp := false }) only [Bool.and_eq_true, decide_eq_true_eq] at hflags
      rcases hflags with ⟨_, ⟨⟨⟨⟨⟨⟨⟨hgTW, hw1_mul⟩, hgC⟩, hgA⟩, hw1A_lt⟩, hgN⟩, hw1N_lt⟩, hgAdd⟩⟩
      have hmNt_eq : mNt = if mTerm + 36 ≤ 160 then mTerm + 36 else 160 := by
        have h := convInnerSeedCPS_mout term mTerm innerZTwos 36 160 m
        rw [hcRes] at h; exact h
      have hmNt_le : mNt ≤ 160 := by
        rw [hmNt_eq]; split_ifs <;> omega_safe
      have hgTW_pair : swarGuardOk (mkSwarSumSpec (2 * mTerm + 1) 160 158 10)
          (unbiasTwosInner mTerm term) = true ∧
          swarSumAbs (mkSwarSumSpec (2 * mTerm + 1) 160 158 10)
            (unbiasTwosInner mTerm term) = termW1 := by
        have hs : sumAbsTwos160CPS mTerm term (fun g w => (g, w)) = (true, termW1) := by
          rw [htSum, hgTW]
        rw [sumAbsTwosInner_sound mTerm term] at hs
        exact Prod.mk.injEq _ _ _ _ |>.mp hs
      have hterm_norm : ‖evalLaurentInnerC mTerm (unbiasTwosInner mTerm term) y‖ ≤
          (termW1 : ℝ) / (2 : ℝ) ^ 64 := by
        rw [← hgTW_pair.2]
        exact sumAbsTwosInner_norm_le (m := mTerm) (polyTwos := term) (by omega_safe) (by omega_safe) hgTW_pair.1 y
      have hconv := convInnerSeed_eval_bound term mTerm innerZTwos 36 160 m
        (by omega_safe) (by decide) (by omega_safe) (by split_ifs <;> omega_safe)
        (by split_ifs <;> omega_safe)
        (cauchyBound_of_lOne term mTerm innerZTwos 36 (by omega_safe) (by decide) hgTW_pair.1 hgZ_pair.1
          (by rw [hgTW_pair.2, hgZ_pair.2]; exact hw1_mul))
        (by rw [convInnerSeedCPS_eta, hcRes]; exact hgC) y
      rw [convInnerSeedCPS_eta, hcRes] at hconv
      have hnt_err :
          ‖evalLaurentInnerC mNt (unbiasTwosInner mNt nt) y -
            z0 ^ m / (m.factorial : ℂ)‖ ≤ (errT' : ℝ) / (2 : ℝ) ^ 64 := by
        set T : ℂ := z0 ^ (m - 1) / ((m - 1).factorial : ℂ)
        set Eterm : ℂ := evalLaurentInnerC mTerm (unbiasTwosInner mTerm term) y
        have hpow_m : z0 ^ m / (m.factorial : ℂ) = (T * z0) / (m : ℂ) := by
          have hm_eq : m = (m - 1) + 1 := by omega_safe
          conv_lhs => rw [hm_eq, pow_succ, Nat.factorial_succ, ← hm_eq]
          have hne1 : (((m - 1).factorial : ℂ)) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hne2 : ((m : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega_safe)
          dsimp only [T]; push_cast; field_simp [hne1, hne2]
        rw [hpow_m]
        have hid : evalLaurentInnerC mNt (unbiasTwosInner mNt nt) y - (T * z0) / (m : ℂ) =
            (evalLaurentInnerC mNt (unbiasTwosInner mNt nt) y - (Eterm * Z0) / (m : ℂ)) +
            ((Eterm - T) * Z0 + Eterm * (Z0 - z0) - (Eterm - T) * (Z0 - z0)) / (m : ℂ) := by
          have hne2 : ((m : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega_safe)
          field_simp [hne2]; ring
        rw [hid]
        refine (norm_add_le _ _).trans ?_
        have hrem_bd :
            ‖((Eterm - T) * Z0 + Eterm * (Z0 - z0) - (Eterm - T) * (Z0 - z0)) / (m : ℂ)‖ ≤
            (((errT * innerZWOne + innerZSpec.2 * termW1 + innerZSpec.2 * errT + m * sfNat - 1) /
              (m * sfNat) : ℕ) : ℝ) / (2 : ℝ) ^ 64 := by
          rw [norm_div, Complex.norm_natCast]
          have htri3 : ‖(Eterm - T) * Z0 + Eterm * (Z0 - z0) - (Eterm - T) * (Z0 - z0)‖ ≤
              ‖Eterm - T‖ * ‖Z0‖ + ‖Eterm‖ * ‖Z0 - z0‖ + ‖Eterm - T‖ * ‖Z0 - z0‖ := by
            have h1 := norm_sub_le ((Eterm - T) * Z0 + Eterm * (Z0 - z0)) ((Eterm - T) * (Z0 - z0))
            have h2 := norm_add_le ((Eterm - T) * Z0) (Eterm * (Z0 - z0))
            simp only [norm_mul] at h1 h2
            linarith
          have hnum3 : ‖Eterm - T‖ * ‖Z0‖ + ‖Eterm‖ * ‖Z0 - z0‖ + ‖Eterm - T‖ * ‖Z0 - z0‖ ≤
              ((errT * innerZWOne + innerZSpec.2 * termW1 + innerZSpec.2 * errT : ℕ) : ℝ) /
                ((2 : ℝ) ^ 64 * (2 : ℝ) ^ 64) := by
            have p1 : ‖Eterm - T‖ * ‖Z0‖ ≤ ((errT : ℝ) / (2 : ℝ) ^ 64) * ((innerZWOne : ℝ) / (2 : ℝ) ^ 64) :=
              mul_le_mul hterm hz_norm (norm_nonneg _) (by positivity)
            have p2 : ‖Eterm‖ * ‖Z0 - z0‖ ≤ ((termW1 : ℝ) / (2 : ℝ) ^ 64) * ((innerZSpec.2 : ℝ) / (2 : ℝ) ^ 64) :=
              mul_le_mul hterm_norm hz_err (norm_nonneg _) (by positivity)
            have p3 : ‖Eterm - T‖ * ‖Z0 - z0‖ ≤ ((errT : ℝ) / (2 : ℝ) ^ 64) * ((innerZSpec.2 : ℝ) / (2 : ℝ) ^ 64) :=
              mul_le_mul hterm hz_err (norm_nonneg _) (by positivity)
            push_cast
            calc ‖Eterm - T‖ * ‖Z0‖ + ‖Eterm‖ * ‖Z0 - z0‖ + ‖Eterm - T‖ * ‖Z0 - z0‖
                ≤ ((errT : ℝ) / (2 : ℝ) ^ 64) * ((innerZWOne : ℝ) / (2 : ℝ) ^ 64) +
                  ((termW1 : ℝ) / (2 : ℝ) ^ 64) * ((innerZSpec.2 : ℝ) / (2 : ℝ) ^ 64) +
                  ((errT : ℝ) / (2 : ℝ) ^ 64) * ((innerZSpec.2 : ℝ) / (2 : ℝ) ^ 64) := by linarith
              _ = _ := by ring
          have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega_safe : 0 < m)
          calc ‖(Eterm - T) * Z0 + Eterm * (Z0 - z0) - (Eterm - T) * (Z0 - z0)‖ / (m : ℝ)
              ≤ (((errT * innerZWOne + innerZSpec.2 * termW1 + innerZSpec.2 * errT : ℕ) : ℝ) /
                  ((2 : ℝ) ^ 64 * (2 : ℝ) ^ 64)) / (m : ℝ) :=
                div_le_div_of_nonneg_right (htri3.trans hnum3) hm_pos.le
            _ = (((errT * innerZWOne + innerZSpec.2 * termW1 + innerZSpec.2 * errT : ℕ) : ℝ) /
                  ((m * sfNat : ℕ) : ℝ)) / (2 : ℝ) ^ 64 := by
                push_cast [hsf_eq]; ring
            _ ≤ (((errT * innerZWOne + innerZSpec.2 * termW1 + innerZSpec.2 * errT + m * sfNat - 1) /
                  (m * sfNat) : ℕ) : ℝ) / (2 : ℝ) ^ 64 := by
                refine div_le_div_of_nonneg_right ?_ (by positivity)
                have hmsf_pos : 0 < m * sfNat := Nat.mul_pos (by omega_safe) (by decide)
                rw [div_le_iff₀ (by exact_mod_cast hmsf_pos)]
                have hle : errT * innerZWOne + innerZSpec.2 * termW1 + innerZSpec.2 * errT ≤
                    ((errT * innerZWOne + innerZSpec.2 * termW1 + innerZSpec.2 * errT + m * sfNat - 1) /
                      (m * sfNat)) * (m * sfNat) :=
                  le_ceil_div_mul _ (m * sfNat) hmsf_pos
                exact_mod_cast hle
        have hconv' :
            ‖evalLaurentInnerC mNt (unbiasTwosInner mNt nt) y - (Eterm * Z0) / (m : ℂ)‖ ≤
            (eS : ℝ) / (2 : ℝ) ^ 64 := by
          change ‖evalLaurentInnerC (if mTerm + 36 ≤ 160 then mTerm + 36 else 160) (unbiasTwosInner (if mTerm + 36 ≤ 160 then mTerm + 36 else 160) nt) y - (Eterm * Z0) / (m : ℂ)‖ ≤ (eS : ℝ) / (2 : ℝ) ^ 64 at hconv
          rwa [← hmNt_eq] at hconv
        refine (add_le_add hconv' hrem_bd).trans ?_
        change _ ≤ (((errT * innerZWOne + innerZSpec.2 * termW1 + innerZSpec.2 * errT + m * sfNat - 1) / (m * sfNat) + eS : ℕ) : ℝ) / (2 : ℝ) ^ 64
        push_cast; rw [add_div, add_comm]
      have hgA_pair : swarGuardOk (mkSwarSumSpec (2 * 160 + 1) 160 158 10) (unbiasTwosInner 160 acc) = true ∧
          swarSumAbs (mkSwarSumSpec (2 * 160 + 1) 160 158 10) (unbiasTwosInner 160 acc) = w1A := by
        have hs : sumAbsTwos160CPS 160 acc (fun g w => (g, w)) = (true, w1A) := by
          rw [haSum, hgA]
        rw [sumAbsTwosInner_sound 160 acc] at hs
        exact Prod.mk.injEq _ _ _ _ |>.mp hs
      have hgN_pair : swarGuardOk (mkSwarSumSpec (2 * mNt + 1) 160 158 10) (unbiasTwosInner mNt nt) = true ∧
          swarSumAbs (mkSwarSumSpec (2 * mNt + 1) 160 158 10) (unbiasTwosInner mNt nt) = w1N := by
        have hs : sumAbsTwos160CPS mNt nt (fun g w => (g, w)) = (true, w1N) := by
          rw [hnSum, hgN]
        rw [sumAbsTwosInner_sound mNt nt] at hs
        exact Prod.mk.injEq _ _ _ _ |>.mp hs
      obtain ⟨_, hacc_abs⟩ := swarSumAbs_sound (2 * 160 + 1) 160 158 10 (unbiasTwosInner 160 acc)
        (by decide) (by decide) (by decide) (by decide) (by decide) hgA_pair.1
      obtain ⟨_, hnt_abs⟩ := swarSumAbs_sound (2 * mNt + 1) 160 158 10 (unbiasTwosInner mNt nt)
        (by decide) (by omega_safe) (by omega_safe) (by decide) (by decide) hgN_pair.1
      have hcast158 : ((2 ^ 158 : ℕ) : ℤ) = (2 : ℤ) ^ 158 := by
        rw [Nat.cast_pow, Nat.cast_ofNat]
      simp_rw [hcast158] at hacc_abs hnt_abs
      clear hcast158
      have hacc_limbs : ∀ idx < 2 * 160 + 1, natLimb 160 (unbiasTwosInner 160 acc) idx < 2 ^ 159 := by
        intro idx hidx
        have hidx' : idx < 2 * 160 + 1 := hidx
        have h1 : (biasedLimbInner (unbiasTwosInner 160 acc) idx).natAbs ≤ w1A := by
          rw [← hgA_pair.2, hacc_abs]
          unfold biasedLimbInner
          exact Finset.single_le_sum
            (f := fun j => ((natLimb 160 (unbiasTwosInner 160 acc) j : ℤ) - (2 ^ 158 : ℤ)).natAbs)
            (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hidx')
        have h1z : (biasedLimbInner (unbiasTwosInner 160 acc) idx) ≤ (w1A : ℤ) :=
          (le_abs_self _).trans ((Int.abs_eq_natAbs _).trans_le (Nat.cast_le.mpr h1))
        unfold biasedLimbInner at h1z
        have hwz : (w1A : ℤ) < (2 : ℤ) ^ 157 := by
          have hltz := Nat.cast_lt (α := ℤ).mpr hw1A_lt
          rwa [Nat.cast_pow, Nat.cast_ofNat] at hltz
        exact Int.ofNat_lt.mp (by
          have hp : ((2 ^ 159 : ℕ) : ℤ) = (2 : ℤ) ^ 158 + 2 * (2 : ℤ) ^ 157 := by
            rw [Nat.cast_pow, Nat.cast_ofNat]; ring
          have hwnn : (0 : ℤ) ≤ (w1A : ℤ) := Nat.cast_nonneg _
          rw [hp]; linarith only [h1z, hwz, hwnn])
      have hadd_eval := addCenteredTwosInner_eval 160 mNt acc nt hmNt_le (by decide) (by omega_safe)
        (gAdd, acc') haddRes
        (fun i hi => by
          have h1 : (biasedLimbInner (unbiasTwosInner 160 acc) (160 - mNt + i)).natAbs ≤ w1A := by
            rw [← hgA_pair.2, hacc_abs]
            unfold biasedLimbInner
            have hmem : 160 - mNt + i ∈ Finset.range (2 * 160 + 1) := Finset.mem_range.mpr (by omega_safe)
            exact Finset.single_le_sum
              (f := fun j => ((natLimb 160 (unbiasTwosInner 160 acc) j : ℤ) - (2 ^ 158 : ℤ)).natAbs)
              (fun _ _ => Nat.zero_le _) hmem
          have h2 : (biasedLimbInner (unbiasTwosInner mNt nt) i).natAbs ≤ w1N := by
            rw [← hgN_pair.2, hnt_abs]
            unfold biasedLimbInner
            have hmem : i ∈ Finset.range (2 * mNt + 1) := Finset.mem_range.mpr hi
            exact Finset.single_le_sum
              (f := fun j => ((natLimb 160 (unbiasTwosInner mNt nt) j : ℤ) - (2 ^ 158 : ℤ)).natAbs)
              (fun _ _ => Nat.zero_le _) hmem
          have htri_z := abs_add_le
            (biasedLimbInner (unbiasTwosInner 160 acc) (160 - mNt + i))
            (biasedLimbInner (unbiasTwosInner mNt nt) i)
          have h1z : |biasedLimbInner (unbiasTwosInner 160 acc) (160 - mNt + i)| ≤ (w1A : ℤ) :=
            (Int.abs_eq_natAbs _).trans_le (Nat.cast_le.mpr h1)
          have h2z : |biasedLimbInner (unbiasTwosInner mNt nt) i| ≤ (w1N : ℤ) :=
            (Int.abs_eq_natAbs _).trans_le (Nat.cast_le.mpr h2)
          refine (htri_z.trans (add_le_add h1z h2z)).trans_lt ?_
          have hlt : w1A + w1N < 2 ^ 158 := by
            have hp : (2 : ℕ) ^ 158 = 2 ^ 157 + 2 ^ 157 := by norm_num
            linarith only [hw1A_lt, hw1N_lt, hp]
          have hlt_z : (w1A : ℤ) + (w1N : ℤ) < ((2 ^ 158 : ℕ) : ℤ) := by
            rw [← Nat.cast_add]
            exact Nat.cast_lt.mpr hlt
          exact hlt_z.trans_eq (by norm_num))
        hacc_limbs y
      have hacc'_err :
          ‖evalLaurentInnerC 160 (unbiasTwosInner 160 acc') y -
            ∑ j ∈ Finset.range (m + 1), z0 ^ j / (j.factorial : ℂ)‖ ≤
            ((sumErrT + errT' : ℕ) : ℝ) / (2 : ℝ) ^ 64 := by
        dsimp only at hadd_eval
        rw [hadd_eval, Finset.sum_range_succ]
        have hid : (evalLaurentInnerC 160 (unbiasTwosInner 160 acc) y +
            evalLaurentInnerC mNt (unbiasTwosInner mNt nt) y) -
            ((∑ j ∈ Finset.range m, z0 ^ j / (j.factorial : ℂ)) + z0 ^ m / (m.factorial : ℂ)) =
            (evalLaurentInnerC 160 (unbiasTwosInner 160 acc) y -
              ∑ j ∈ Finset.range m, z0 ^ j / (j.factorial : ℂ)) +
            (evalLaurentInnerC mNt (unbiasTwosInner mNt nt) y - z0 ^ m / (m.factorial : ℂ)) := by ring
        rw [hid]
        refine (norm_add_le _ _).trans ((add_le_add hacc hnt_err).trans ?_)
        push_cast; rw [add_div]
      exact ih (m + 1) nt mNt acc' errT' (sumErrT + errT') _
        (by omega_safe) (by omega_safe) hmNt_le hok
        (by simpa [Nat.add_sub_cancel] using hnt_err) hacc'_err

/-- **Certified Uniform `L^∞(ℝ)` Accuracy of the Degree-`160` Seed `E₁(y)`**:
`‖evalLaurentInnerC 160 (unbiasTwosInner 160 innerSeedE1Twos321) y - exp(i (B(y) / 4))‖ ≤ innerSeedErrE1 / 2^64`. -/
theorem innerSeedFirst_certified (y : ℝ) :
    ‖evalLaurentInnerC 160 (unbiasTwosInner 160 innerSeedE1Twos321) y -
      Complex.exp ((((innerPeriodicWave y / 4 : ℝ)) : ℂ) * Complex.I)‖ ≤
      (innerSeedErrE1 : ℝ) / (2 : ℝ) ^ 64 := by
  have hpure := innerSeedPure_ok
  unfold checkInnerSeedPure at hpure
  rcases hzSum : sumAbsTwos160CPS 36 innerZTwos (fun g w => (g, w)) with ⟨gZ, wZ⟩
  rcases hzeroAdd : addCenteredTwos160CPS 160 0 0 (1 <<< 64) (fun g r => (g, r)) with ⟨gZero, accZero⟩
  rcases hres0 : runInnerTayPure 8 1 (1 <<< 64) 0 accZero 0 0 (gZero && gZ && (wZ == innerZWOne)) with ⟨okOut, polyOut, errOut⟩
  have hcheck_eq :
      checkInnerSeedPure = (okOut && (polyOut == innerSeedE1Twos321) && (errOut == innerSeedErrE1)) := by
    unfold checkInnerSeedPure
    change sumAbsTwos160CPS 36 innerZTwos (fun gZ' wZ' =>
      addCenteredTwos160CPS 160 0 0 (1 <<< 64) (fun gZero' accZero' =>
        let res := runInnerTayPure 8 1 (1 <<< 64) 0 accZero' 0 0 (gZero' && gZ' && (wZ' == innerZWOne))
        res.1 && (res.2.1 == innerSeedE1Twos321) && (res.2.2 == innerSeedErrE1))) = _
    rw [sumAbsTwos160CPS_eta, hzSum]
    change addCenteredTwos160CPS 160 0 0 (1 <<< 64) (fun gZero' accZero' =>
      let res := runInnerTayPure 8 1 (1 <<< 64) 0 accZero' 0 0 (gZero' && gZ && (wZ == innerZWOne))
      res.1 && (res.2.1 == innerSeedE1Twos321) && (res.2.2 == innerSeedErrE1)) = _
    rw [addCenteredTwos160CPS_eta, hzeroAdd]
    change (let res := runInnerTayPure 8 1 (1 <<< 64) 0 accZero 0 0 (gZero && gZ && (wZ == innerZWOne))
      res.1 && (res.2.1 == innerSeedE1Twos321) && (res.2.2 == innerSeedErrE1)) = _
    rw [hres0]
  have hpure' : (okOut && (polyOut == innerSeedE1Twos321) && (errOut == innerSeedErrE1)) = true := by
    rw [← hcheck_eq]; exact innerSeedPure_ok
  clear hpure hcheck_eq
  rcases Bool.and_eq_true_iff.mp hpure' with ⟨hpure1, herr_b⟩
  rcases Bool.and_eq_true_iff.mp hpure1 with ⟨hokOut, he1_b⟩
  have he1_eq : polyOut = innerSeedE1Twos321 := beq_iff_eq.mp he1_b
  have herr_eq : errOut = innerSeedErrE1 := beq_iff_eq.mp herr_b
  rw [← he1_eq, ← herr_eq]
  have hrun_ok :
      (runInnerTayPure 8 1 (1 <<< 64) 0 accZero 0 0 (gZero && gZ && (wZ == innerZWOne))).1 = true := by
    rw [hres0]; exact hokOut
  have hgZ_pair : swarGuardOk (mkSwarSumSpec (2 * 36 + 1) 160 158 10) (unbiasTwosInner 36 innerZTwos) = true ∧
      swarSumAbs (mkSwarSumSpec (2 * 36 + 1) 160 158 10) (unbiasTwosInner 36 innerZTwos) = innerZWOne := by
    have hf0 := runInnerTayPure_flag 8 1 (1 <<< 64) 0 accZero 0 0 _ hrun_ok
    simp (config := { dsimp := false }) only [Bool.and_eq_true, beq_iff_eq] at hf0
    have hs : sumAbsTwos160CPS 36 innerZTwos (fun g w => (g, w)) = (true, innerZWOne) := by
      rw [hzSum, hf0.1.2, hf0.2]
    rw [sumAbsTwosInner_sound 36 innerZTwos] at hs
    exact Prod.mk.injEq _ _ _ _ |>.mp hs
  have hacc0 : evalLaurentInnerC 160 (unbiasTwosInner 160 accZero) y = 1 := by
    have h := evalLaurentInnerC_160_accZero y
    rw [hzeroAdd] at h
    exact h
  have hout := runInnerTayPure_sound y hgZ_pair 8 1 (1 <<< 64) 0 accZero 0 0
    (gZero && gZ && (wZ == innerZWOne))
    rfl le_rfl (Nat.zero_le _) hrun_ok
    (by rw [evalLaurentInnerC_0_sfNat y]; simp)
    (by rw [hacc0]; simp)
  rw [hres0] at hout
  exact hout

end

end TruthMines.RealGrothendieckConstant
