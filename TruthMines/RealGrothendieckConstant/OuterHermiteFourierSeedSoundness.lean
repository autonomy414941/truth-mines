import TruthMines.RealGrothendieckConstant.OuterHermiteFourierPhiSoundness

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

open scoped BigOperators Real
open MeasureTheory ProbabilityTheory

namespace TruthMines.RealGrothendieckConstant

noncomputable section

/-! ## 5b. Kummer Horner Loop and Seed Finalization Soundness -/

/-- Exact Horner Kummer polynomial `H_k(u)` satisfying `H_{60}(u) = 1` and
`H_k(u) = 1 + (u^2 / (2k + 3)) * H_{k+1}(u)`, so `u * H_0(u) = kummerErfPoly 60 u`. -/
def kummerHornerTail (u : ℝ) : ℕ → ℝ
  | 0 => 1
  | rem + 1 => 1 + (u ^ 2 / (2 * (60 - (rem + 1)) + 3 : ℝ)) * kummerHornerTail u rem

lemma kummerHornerTail_60_eq (u : ℝ) :
    u * kummerHornerTail u 60 = kummerErfPoly 60 u := by
  have hsum : ∀ (r : ℕ), r ≤ 60 →
      kummerHornerTail u r =
        ∑ m ∈ Finset.range (r + 1),
          u ^ (2 * m) * ((oddDoubleFac (60 - r) : ℝ) / (oddDoubleFac (60 - r + m) : ℝ)) := by
    intro r
    induction r with
    | zero =>
        intro _
        have hne : (oddDoubleFac 60 : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.ne_of_gt (oddDoubleFac_pos 60))
        simp [kummerHornerTail, Finset.range_one, div_self hne]
    | succ r ih =>
        intro hr
        rw [kummerHornerTail, ih (by omega)]
        conv_rhs => rw [Finset.sum_range_succ']
        have h60 : 60 - (r + 1) + 1 = 60 - r := by omega
        have hfac0 : (oddDoubleFac (60 - (r + 1)) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.ne_of_gt (oddDoubleFac_pos _))
        simp only [pow_zero, mul_zero, add_zero, one_mul, div_self hfac0]
        rw [add_comm]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        have hsub_r : ((60 - (r + 1) : ℕ) : ℝ) = 60 - ((r : ℝ) + 1) := by
          rw [Nat.cast_sub hr]; push_cast; ring
        have hidx2 : 60 - r + m = 60 - (r + 1) + (m + 1) := by omega
        rw [hidx2]
        have hfac_rec : (oddDoubleFac (60 - r) : ℝ) =
            (2 * (60 - ((r : ℝ) + 1)) + 3) * (oddDoubleFac (60 - (r + 1)) : ℝ) := by
          have hstep : oddDoubleFac (60 - r) = (2 * (60 - (r + 1)) + 3) * oddDoubleFac (60 - (r + 1)) := by
            conv_lhs => rw [← h60]; unfold oddDoubleFac
          rw [hstep, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, hsub_r]
          norm_num
        rw [hfac_rec]
        have hdiv0 : (2 * (60 - ((r : ℝ) + 1)) + 3 : ℝ) ≠ 0 := by
          have hpos : (0 : ℝ) < 2 * ((60 - (r + 1) : ℕ) : ℝ) + 3 := by positivity
          rw [hsub_r] at hpos; exact hpos.ne'
        rw [show 2 * (m + 1) = 2 + 2 * m by ring, pow_add]
        field_simp [hdiv0, hfac0]
  rw [hsum 60 (le_refl 60), Nat.sub_self, Finset.mul_sum]
  unfold kummerErfPoly
  refine Finset.sum_congr rfl fun m _ => ?_
  have hfac0 : (oddDoubleFac 0 : ℝ) = 1 := by simp [oddDoubleFac]
  rw [zero_add, hfac0, one_div, pow_add, pow_one]
  ring

attribute [local irreducible]
  convOuterSeedCPS sumAbsTwos256CPS swarSumAbsCPS swarSumAbs swarGuardOk mkSwarSumSpec
  addCenteredTwos256CPS dotRow80ToScaled721CPS runOuterKummerChunk outerSeedKummerCheck
  mkOuterRecContext buildOuterDUSpec

private lemma outerSeedKummerCheck_true (sf : ℕ) (ps : OuterSeedPhiState) :
    ∀ (r kO : ℕ) (s0 : OuterSeedKummerState) (g : Bool),
      outerSeedKummerCheck sf ps r kO s0 g = true → g = true := by
  intro r; induction r with
  | zero => intro _ _ g h; simp only [outerSeedKummerCheck] at h; exact h
  | succ r ihr =>
      intro kO s0 g h
      simp only [outerSeedKummerCheck] at h
      rw [sumAbsTwosOuterCPS_step, convOuterSeedCPS_step,
          sumAbsTwosOuterCPS_step, addCenteredTwosOuterCPS_step] at h
      have h2 := ihr kO _ _ h
      simp only [Bool.and_eq_true] at h2
      exact h2.1

private lemma runOuterKummerChunk_succ_step (u2 mu2 eU2 wU2 kOffset kRem : ℕ) (st : OuterSeedKummerState) :
    let sf := 1 <<< 112
    let divD := 2 * (kRem + kOffset) + 3
    let hhSum := sumAbsTwos256CPS st.mHh st.hhTwos (fun g w => (g, w))
    let nhRes := convOuterSeedCPS st.hhTwos st.mHh u2 mu2 720 false divD (fun g o m e => (g, o, m, e))
    let addRes := addCenteredTwos256CPS nhRes.2.2.1 0 nhRes.2.1 sf (fun g r => (g, r))
    let errHh' := ((eU2 * hhSum.2 + (wU2 + eU2) * st.errHh + sf - 1) / sf + divD - 1) / divD + nhRes.2.2.2
    runOuterKummerChunk u2 mu2 eU2 wU2 kOffset (kRem + 1) st =
      runOuterKummerChunk u2 mu2 eU2 wU2 kOffset kRem
        { hhTwos := addRes.2, mHh := nhRes.2.2.1, errHh := errHh',
          guardOk := st.guardOk && hhSum.1 && nhRes.1 && addRes.1 } := by
  dsimp (config := { proj := false, iota := false }) only
  simp only [runOuterKummerChunk]
  rw [sumAbsTwosOuterCPS_step, convOuterSeedCPS_step, addCenteredTwosOuterCPS_step]
  simp (config := { proj := false }) only [withStrictNat_eq, withStrictBool_eq]

private lemma runOuterKummerChunk_add (u2 mu2 eU2 wU2 kOffset a b : ℕ) (st : OuterSeedKummerState) :
    runOuterKummerChunk u2 mu2 eU2 wU2 kOffset (a + b) st =
      runOuterKummerChunk u2 mu2 eU2 wU2 kOffset b
        (runOuterKummerChunk u2 mu2 eU2 wU2 (kOffset + b) a st) := by
  induction a generalizing st with
  | zero => simp [runOuterKummerChunk]
  | succ a ih =>
      rw [Nat.succ_add, runOuterKummerChunk_succ_step, runOuterKummerChunk_succ_step]
      try dsimp (config := { proj := false, iota := false }) only
      rw [show a + b + kOffset = a + (kOffset + b) by omega]
      exact ih _

private lemma outerSeedKummerCheck_succ_step (ps : OuterSeedPhiState)
    (kRem kOffset : ℕ) (st : OuterSeedKummerState) (gAcc : Bool) :
    let sf := 1 <<< 112
    let divD := 2 * (kRem + kOffset) + 3
    let hhSum := sumAbsTwos256CPS st.mHh st.hhTwos (fun g w => (g, w))
    let nhRes := convOuterSeedCPS st.hhTwos st.mHh ps.u2Twos ps.mu2 720 false divD (fun g o m e => (g, o, m, e))
    let nhSum := sumAbsTwos256CPS nhRes.2.2.1 nhRes.2.1 (fun g w => (g, w))
    let addRes := addCenteredTwos256CPS nhRes.2.2.1 0 nhRes.2.1 sf (fun g r => (g, r))
    let errHh' := ((ps.errU2 * hhSum.2 + (ps.w1U2 + ps.errU2) * st.errHh + sf - 1) / sf + divD - 1) / divD + nhRes.2.2.2
    outerSeedKummerCheck sf ps (kRem + 1) kOffset st gAcc =
      outerSeedKummerCheck sf ps kRem kOffset
        { hhTwos := addRes.2, mHh := nhRes.2.2.1, errHh := errHh',
          guardOk := st.guardOk && hhSum.1 && nhRes.1 && addRes.1 }
        (gAcc && (hhSum.1 && decide (hhSum.2 * ps.w1U2 < (1 <<< 254)) &&
                  nhRes.1 && nhSum.1 && decide (nhSum.2 < (1 <<< 253)) && addRes.1)) := by
  dsimp (config := { proj := false, iota := false }) only
  simp only [outerSeedKummerCheck]
  rw [sumAbsTwosOuterCPS_step, convOuterSeedCPS_step,
      sumAbsTwosOuterCPS_step, addCenteredTwosOuterCPS_step]

private lemma outerSeedKummerCheck_add (ps : OuterSeedPhiState)
    (a b kOffset : ℕ) (st : OuterSeedKummerState) (gAcc : Bool) :
    outerSeedKummerCheck (1 <<< 112) ps (a + b) kOffset st gAcc =
      outerSeedKummerCheck (1 <<< 112) ps b kOffset
        (runOuterKummerChunk ps.u2Twos ps.mu2 ps.errU2 ps.w1U2 (kOffset + b) a st)
        (outerSeedKummerCheck (1 <<< 112) ps a (kOffset + b) st gAcc) := by
  induction a generalizing st gAcc with
  | zero => simp [outerSeedKummerCheck, runOuterKummerChunk]
  | succ a ih =>
      rw [Nat.succ_add, outerSeedKummerCheck_succ_step,
          runOuterKummerChunk_succ_step, outerSeedKummerCheck_succ_step]
      rw [show a + b + kOffset = a + (kOffset + b) by omega]
      exact ih _ _

private theorem outerKummerEnd_eq :
    runOuterKummerChunk outerSeedPhiCheckpoint.u2Twos outerSeedPhiCheckpoint.mu2
      outerSeedPhiCheckpoint.errU2 outerSeedPhiCheckpoint.w1U2 0 30
      outerSeedKummerMidCheckpoint = outerSeedKummerEnd := by
  rw [show (30 : ℕ) = 15 + 15 from rfl, runOuterKummerChunk_add]
  simp only [Nat.zero_add, beq_iff_eq.mp outerKummerQ3_eq, beq_iff_eq.mp outerKummerQ4_eq]

lemma runOuterKummerChunk_sound (ps : OuterSeedPhiState)
    (hmu2 : ps.mu2 = 64)
    (hsum_u2_in : sumAbsTwos256CPS 64 ps.u2Twos (fun g w => (g, w)) = (true, ps.w1U2))
    (kOffset kRem : ℕ) (hk_le : kRem + kOffset ≤ 60)
    (st : OuterSeedKummerState) (hm_le : st.mHh ≤ 720)
    (hchk : outerSeedKummerCheck (1 <<< 112) ps kRem kOffset st true = true)
    (s : ℝ)
    (hu2_err_ps : ‖evalLaurentOuterC 64 (unbiasTwosOuter 64 ps.u2Twos) s -
        ((outerPeriodicShift s) ^ 2 : ℂ)‖ ≤ (ps.errU2 : ℝ) / (2 : ℝ) ^ 112)
    (hu2_norm_ps : ‖evalLaurentOuterC 64 (unbiasTwosOuter 64 ps.u2Twos) s‖ ≤
        (ps.w1U2 : ℝ) / (2 : ℝ) ^ 112)
    (hst : ‖evalLaurentOuterC st.mHh (unbiasTwosOuter st.mHh st.hhTwos) s -
        (kummerHornerTail (outerPeriodicShift s) (60 - (kRem + kOffset)) : ℂ)‖ ≤
      (st.errHh : ℝ) / (2 : ℝ) ^ 112)
    (stEnd : OuterSeedKummerState)
    (hstEnd : runOuterKummerChunk ps.u2Twos ps.mu2 ps.errU2 ps.w1U2 kOffset kRem st = stEnd) :
    ‖evalLaurentOuterC stEnd.mHh (unbiasTwosOuter stEnd.mHh stEnd.hhTwos) s -
        (kummerHornerTail (outerPeriodicShift s) (60 - kOffset) : ℂ)‖ ≤
      (stEnd.errHh : ℝ) / (2 : ℝ) ^ 112 := by
  have hsum_u2 : sumAbsTwos256CPS ps.mu2 ps.u2Twos (fun g w => (g, w)) = (true, ps.w1U2) := by
    rwa [hmu2]
  rw [sumAbsTwosOuter_sound ps.mu2 _ (by rw [hmu2]; decide) (by rw [hmu2]; decide)] at hsum_u2
  obtain ⟨hgU2_guard, hw1U2_sum⟩ := Prod.mk.injEq _ _ _ _ |>.mp hsum_u2
  induction kRem generalizing st with
  | zero =>
      simp only [runOuterKummerChunk] at hstEnd
      subst hstEnd
      simpa only [Nat.zero_add] using hst
  | succ kRem ih =>
      set sf : ℕ := 1 <<< 112
      set divD := 2 * (kRem + kOffset) + 3
      have hchunk_step := runOuterKummerChunk_succ_step ps.u2Twos ps.mu2 ps.errU2 ps.w1U2 kOffset kRem st
      dsimp (config := { proj := false, iota := false }) only at hchunk_step
      rw [hchunk_step] at hstEnd
      clear hchunk_step
      simp only [outerSeedKummerCheck] at hchk
      rw [sumAbsTwosOuterCPS_step, convOuterSeedCPS_step,
          sumAbsTwosOuterCPS_step, addCenteredTwosOuterCPS_step] at hchk
      have hmNh_le_pre := convOuterSeedCPS_mout_le st.hhTwos st.mHh ps.u2Twos ps.mu2 720 false divD
      have hmNh_eq_pre := convOuterSeedCPS_mout_eq st.hhTwos st.mHh ps.u2Twos ps.mu2 720 false divD
      have hgNh3_pre := convOuterSeedCPS_proj1 st.hhTwos st.mHh ps.u2Twos ps.mu2 720 false divD
      have ho_pre := convOuterSeedCPS_proj21 st.hhTwos st.mHh ps.u2Twos ps.mu2 720 false divD
      have he_pre := convOuterSeedCPS_proj222 st.hhTwos st.mHh ps.u2Twos ps.mu2 720 false divD
      generalize hhhSum : sumAbsTwos256CPS st.mHh st.hhTwos (fun g w => (g, w)) = hhSum at hchk hstEnd
      rcases hhSum with ⟨gHhA, w1Hh⟩
      generalize hnhRes : convOuterSeedCPS st.hhTwos st.mHh ps.u2Twos ps.mu2 720 false divD
        (fun g o m e => (g, o, m, e)) = nhRes at hchk hstEnd hmNh_le_pre hmNh_eq_pre hgNh3_pre ho_pre he_pre
      rcases nhRes with ⟨gNh, nh, mNh, eS⟩
      dsimp only at hchk hstEnd hmNh_le_pre hmNh_eq_pre hgNh3_pre ho_pre he_pre
      generalize hnhSum : sumAbsTwos256CPS mNh nh (fun g w => (g, w)) = nhSum at hchk
      rcases nhSum with ⟨gNhA, w1Nh⟩
      generalize haddRes : addCenteredTwos256CPS mNh 0 nh sf (fun g r => (g, r)) = addRes at hchk hstEnd
      rcases addRes with ⟨gAdd, nhPlus⟩
      dsimp only at hchk hstEnd
      set errHh' := ((ps.errU2 * w1Hh + (ps.w1U2 + ps.errU2) * st.errHh + sf - 1) / sf + divD - 1) / divD + eS
      have hflags_raw := outerSeedKummerCheck_true sf ps kRem kOffset
        { hhTwos := nhPlus, mHh := mNh, errHh := errHh',
          guardOk := st.guardOk && gHhA && gNh && gAdd } _ hchk
      have hnext_chk : outerSeedKummerCheck sf ps kRem kOffset
          { hhTwos := nhPlus, mHh := mNh, errHh := errHh',
            guardOk := st.guardOk && gHhA && gNh && gAdd } true = true := by
        simpa only [hflags_raw] using hchk
      have hflags := hflags_raw
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hflags
      rcases hflags with ⟨_, ⟨⟨⟨⟨⟨hgHhA, hw1_lt⟩, hgNh⟩, hgNhA⟩, hw1Nh_lt⟩, hgAdd⟩⟩
      subst hgHhA hgNh hgNhA hgAdd
      rw [sumAbsTwosOuter_sound st.mHh _ (by omega_safe) (by omega_safe)] at hhhSum
      obtain ⟨hgHh_guard, hw1Hh_sum⟩ := Prod.mk.injEq _ _ _ _ |>.mp hhhSum
      have hh_norm : ‖evalLaurentOuterC st.mHh (unbiasTwosOuter st.mHh st.hhTwos) s‖ ≤ (w1Hh : ℝ) / (2 : ℝ) ^ 112 := by
        simpa [hw1Hh_sum] using sumAbsTwosOuter_norm_le (m := st.mHh) (polyTwos := st.hhTwos)
          (by omega_safe) (by omega_safe) hgHh_guard s
      have hconv := convOuterSeed_eval_bound st.hhTwos st.mHh ps.u2Twos ps.mu2 720 false divD
        (by omega_safe) (by rw [hmu2]; decide) (by dsimp only [divD]; omega_safe)
        (by split_ifs <;> omega_safe) (by rw [hmu2]; split_ifs <;> omega_safe)
        (ca_bd_of_swar_sum st.hhTwos st.mHh ps.u2Twos ps.mu2 false (by omega_safe) (by rw [hmu2]; decide)
          hgHh_guard hgU2_guard (by rw [hw1Hh_sum, hw1U2_sum]; rw [Nat.shiftLeft_eq, one_mul] at hw1_lt; exact hw1_lt))
        hgNh3_pre.symm s
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_one] at hconv
      rw [← hmNh_eq_pre, ← ho_pre, ← he_pre] at hconv
      have hnh_err : ‖evalLaurentOuterC mNh (unbiasTwosOuter mNh nh) s -
          (((outerPeriodicShift s) ^ 2 / (divD : ℝ)) *
            kummerHornerTail (outerPeriodicShift s) (60 - (kRem + 1 + kOffset)) : ℂ)‖ ≤
          (errHh' : ℝ) / (2 : ℝ) ^ 112 := by
        set Hh := evalLaurentOuterC st.mHh (unbiasTwosOuter st.mHh st.hhTwos) s
        set U2 := evalLaurentOuterC ps.mu2 (unbiasTwosOuter ps.mu2 ps.u2Twos) s
        set Htail : ℂ := (kummerHornerTail (outerPeriodicShift s) (60 - (kRem + 1 + kOffset)) : ℂ)
        set u2C : ℂ := ((outerPeriodicShift s) ^ 2 : ℂ)
        have hmul_id : ((1 : ℂ) * Hh * U2) / (divD : ℂ) - (u2C / (divD : ℂ)) * Htail =
            (Hh * (U2 - u2C) + (Hh - Htail) * u2C) / (divD : ℂ) := by ring
        have hu2_norm : ‖u2C‖ ≤ ((ps.w1U2 + ps.errU2 : ℕ) : ℝ) / (2 : ℝ) ^ 112 := by
          have h1 : ‖U2 - u2C‖ ≤ (ps.errU2 : ℝ) / (2 : ℝ) ^ 112 := by
            simpa [U2, hmu2, u2C] using hu2_err_ps
          have h2 : ‖U2‖ ≤ (ps.w1U2 : ℝ) / (2 : ℝ) ^ 112 := by
            simpa [U2, hmu2] using hu2_norm_ps
          have hsub : u2C = U2 - (U2 - u2C) := by ring
          rw [hsub]
          refine (norm_sub_le _ _).trans ?_
          push_cast; rw [add_div]; exact add_le_add h2 h1
        have hprod_bd : ‖(Hh * (U2 - u2C) + (Hh - Htail) * u2C) / (divD : ℂ)‖ ≤
            ((((ps.errU2 * w1Hh + (ps.w1U2 + ps.errU2) * st.errHh + sf - 1) / sf + divD - 1) / divD : ℕ) : ℝ) /
              (2 : ℝ) ^ 112 := by
          rw [norm_div, Complex.norm_natCast]
          have hnum1 : ‖Hh * (U2 - u2C)‖ ≤ ((ps.errU2 * w1Hh : ℕ) : ℝ) / (2 : ℝ) ^ 112 / (2 : ℝ) ^ 112 := by
            rw [norm_mul]
            calc ‖Hh‖ * ‖U2 - u2C‖
                ≤ ((w1Hh : ℝ) / (2 : ℝ) ^ 112) * ((ps.errU2 : ℝ) / (2 : ℝ) ^ 112) :=
                  mul_le_mul hh_norm (by simpa [U2, hmu2, u2C] using hu2_err_ps) (norm_nonneg _) (by positivity)
              _ = _ := by push_cast; ring
          have hnum2 : ‖(Hh - Htail) * u2C‖ ≤ (((ps.w1U2 + ps.errU2) * st.errHh : ℕ) : ℝ) / (2 : ℝ) ^ 112 / (2 : ℝ) ^ 112 := by
            rw [norm_mul]
            calc ‖Hh - Htail‖ * ‖u2C‖
                ≤ ((st.errHh : ℝ) / (2 : ℝ) ^ 112) * (((ps.w1U2 + ps.errU2 : ℕ) : ℝ) / (2 : ℝ) ^ 112) :=
                  mul_le_mul hst hu2_norm (norm_nonneg _) (by positivity)
              _ = _ := by push_cast; ring
          have hnum_tot : ‖Hh * (U2 - u2C) + (Hh - Htail) * u2C‖ ≤
              (((ps.errU2 * w1Hh + (ps.w1U2 + ps.errU2) * st.errHh + sf - 1) / sf : ℕ) : ℝ) / (2 : ℝ) ^ 112 := by
            refine (norm_add_le _ _).trans ((add_le_add hnum1 hnum2).trans ?_)
            have hsf_eq : (sf : ℝ) = (2 : ℝ) ^ 112 := by norm_num [sf, Nat.shiftLeft_eq]
            rw [← add_div, ← add_div]
            gcongr
            rw [div_le_iff₀ (by positivity)]
            have hle := le_div_ceil_mul (ps.errU2 * w1Hh + (ps.w1U2 + ps.errU2) * st.errHh) sf
              (by dsimp only [sf]; decide : 0 < sf)
            rw [← hsf_eq]
            exact_mod_cast hle
          calc ‖Hh * (U2 - u2C) + (Hh - Htail) * u2C‖ / (divD : ℝ)
              ≤ ((((ps.errU2 * w1Hh + (ps.w1U2 + ps.errU2) * st.errHh + sf - 1) / sf : ℕ) : ℝ) / (2 : ℝ) ^ 112) / (divD : ℝ) := by
                gcongr
            _ = ((((ps.errU2 * w1Hh + (ps.w1U2 + ps.errU2) * st.errHh + sf - 1) / sf : ℕ) : ℝ) / (divD : ℝ)) /
                  (2 : ℝ) ^ 112 := by ring
            _ ≤ ((((ps.errU2 * w1Hh + (ps.w1U2 + ps.errU2) * st.errHh + sf - 1) / sf + divD - 1) / divD : ℕ) : ℝ) /
                  (2 : ℝ) ^ 112 := by
                gcongr
                rw [div_le_iff₀ (by dsimp only [divD]; positivity)]
                set A := (ps.errU2 * w1Hh + (ps.w1U2 + ps.errU2) * st.errHh + sf - 1) / sf
                exact_mod_cast le_div_ceil_mul A divD (by dsimp only [divD]; omega_safe : 0 < divD)
        have hprod_bd' : ‖((1 : ℂ) * Hh * U2) / (divD : ℂ) - (u2C / (divD : ℂ)) * Htail‖ ≤
            ((((ps.errU2 * w1Hh + (ps.w1U2 + ps.errU2) * st.errHh + sf - 1) / sf + divD - 1) / divD : ℕ) : ℝ) /
              (2 : ℝ) ^ 112 := by
          rw [hmul_id]; exact hprod_bd
        have htri := (norm_add_le
          (evalLaurentOuterC mNh (unbiasTwosOuter mNh nh) s - ((1 : ℂ) * Hh * U2) / (divD : ℂ))
          (((1 : ℂ) * Hh * U2) / (divD : ℂ) - (u2C / (divD : ℂ)) * Htail)).trans
          (add_le_add hconv hprod_bd')
        have hsub : evalLaurentOuterC mNh (unbiasTwosOuter mNh nh) s -
            (((outerPeriodicShift s) ^ 2 / (divD : ℝ)) *
              kummerHornerTail (outerPeriodicShift s) (60 - (kRem + 1 + kOffset)) : ℂ) =
            (evalLaurentOuterC mNh (unbiasTwosOuter mNh nh) s - ((1 : ℂ) * Hh * U2) / (divD : ℂ)) +
            (((1 : ℂ) * Hh * U2) / (divD : ℂ) - (u2C / (divD : ℂ)) * Htail) := by
          dsimp only [u2C, Htail]; push_cast; ring
        rw [← hsub] at htri
        refine htri.trans ?_
        dsimp only [errHh']
        push_cast
        rw [add_div, add_comm]
      have hnh_limbs : ∀ idx < 2 * mNh + 1,
          |biasedLimbOuter (unbiasTwosOuter mNh nh) idx| < (2 ^ 253 : ℤ) :=
        limbs_lt_of_sumAbsTwosOuter mNh nh (by omega_safe) (by omega_safe) w1Nh hnhSum hw1Nh_lt
      have hadd_eval := addCenteredTwosOuter_eval mNh 0 nh sf (by omega_safe) (by omega_safe) (by decide)
        (true, nhPlus) haddRes rfl
        (fun i hi => by
          have hi0 : i = 0 := by omega_safe
          subst hi0
          have hsf : biasedLimbOuter (unbiasTwosOuter 0 sf) 0 = (sf : ℤ) := by decide
          rw [hsf]
          have hsf_bd : |(sf : ℤ)| < (2 ^ 253 : ℤ) := by dsimp only [sf]; decide
          calc |biasedLimbOuter (unbiasTwosOuter mNh nh) (mNh - 0 + 0) + (sf : ℤ)|
              ≤ |biasedLimbOuter (unbiasTwosOuter mNh nh) (mNh - 0 + 0)| + |(sf : ℤ)| := abs_add_le _ _
            _ < (2 ^ 253 : ℤ) + (2 ^ 253 : ℤ) := add_lt_add (hnh_limbs (mNh - 0 + 0) (by omega_safe)) hsf_bd
            _ = (2 ^ 254 : ℤ) := by norm_num)
        (fun idx hidx => by
          have h1 := (abs_lt.mp (hnh_limbs idx hidx)).2
          unfold biasedLimbOuter at h1
          push_cast at h1
          have h3 : (natLimb 256 (unbiasTwosOuter mNh nh) idx : ℤ) < ((2 ^ 255 : ℕ) : ℤ) := by
            push_cast
            calc (natLimb 256 (unbiasTwosOuter mNh nh) idx : ℤ)
                = ((natLimb 256 (unbiasTwosOuter mNh nh) idx : ℤ) - (2 ^ 254 : ℤ)) + (2 ^ 254 : ℤ) := by ring
              _ < (2 ^ 253 : ℤ) + (2 ^ 254 : ℤ) := Int.add_lt_add_right h1 (2 ^ 254 : ℤ)
              _ < (2 ^ 255 : ℤ) := by norm_num
          exact_mod_cast h3)
        s
      have h1_eval : evalLaurentOuterC 0 (unbiasTwosOuter 0 sf) s = 1 := by
        unfold evalLaurentOuterC unbiasTwosOuter biasedLimbOuter
        simp only [Nat.mul_zero, zero_add, Finset.range_one, Finset.sum_singleton,
          Nat.cast_zero, sub_self, zero_div, zero_mul, Complex.exp_zero, mul_one]
        have hmask : repLimbMaskStrict 1 256 (1 <<< 254) = 2 ^ 254 := by decide
        have hm1 : (1 <<< (1 * 256)) - 1 = 2 ^ 256 - 1 := by decide
        rw [hmask, hm1, nat_and_two_pow_sub_one]; dsimp only [natLimb]; simp only [Nat.zero_mul, pow_zero, Nat.div_one]
        have hlt256 : sf + 2 ^ 254 < 2 ^ 256 := by dsimp only [sf]; decide
        rw [Nat.mod_eq_of_lt hlt256, Nat.mod_eq_of_lt hlt256]
        push_cast; rw [show (sf : ℂ) = (2 : ℂ) ^ 112 by dsimp only [sf]; norm_num [Nat.shiftLeft_eq]]
        simp
      have hnhPlus_err : ‖evalLaurentOuterC mNh (unbiasTwosOuter mNh nhPlus) s -
          (kummerHornerTail (outerPeriodicShift s) (60 - (kRem + kOffset)) : ℂ)‖ ≤
          (errHh' : ℝ) / (2 : ℝ) ^ 112 := by
        have hidx_eq : 60 - (kRem + kOffset) = (60 - (kRem + 1 + kOffset)) + 1 := by omega_safe
        have htail_eq : kummerHornerTail (outerPeriodicShift s) (60 - (kRem + kOffset)) =
            1 + ((outerPeriodicShift s) ^ 2 / (divD : ℝ)) *
              kummerHornerTail (outerPeriodicShift s) (60 - (kRem + 1 + kOffset)) := by
          rw [hidx_eq, kummerHornerTail]
          congr 2
          congr 1
          rw [Nat.cast_sub (by omega_safe : kRem + 1 + kOffset ≤ 60)]
          dsimp only [divD]; push_cast; ring
        rw [show nhPlus = (true, nhPlus).2 from rfl, hadd_eval, h1_eval, htail_eq]
        push_cast
        simpa [add_sub_add_left_eq_sub, add_comm (1 : ℂ)] using hnh_err
      exact ih (by omega_safe)
        { hhTwos := nhPlus, mHh := mNh, errHh := errHh',
          guardOk := st.guardOk && true && true && true }
        hmNh_le_pre hnext_chk hnhPlus_err hstEnd

private lemma swarSumAbsCPS_step {α : Type} (sp : SwarSumSpec) (u : ℕ) (k : Bool → ℕ → α) :
    swarSumAbsCPS sp u k =
      k (swarSumAbsCPS sp u (fun g s => (g, s))).1
        (swarSumAbsCPS sp u (fun g s => (g, s))).2 :=
  swarSumAbsCPS_pair_eta sp u k

private lemma dotRowOuterCPS_step {α : Type}
    (mod721 mask721 rep80 rep256 : ℕ) (expSteps : List (ℕ × ℕ × ℕ)) (uRow : ℕ) (vRows : List ℕ)
    (k : Bool → ℕ → α) :
    dotRow80ToScaled721CPS mod721 mask721 rep80 rep256 expSteps uRow vRows k =
      k (dotRow80ToScaled721CPS mod721 mask721 rep80 rep256 expSteps uRow vRows (fun g r => (g, r))).1
        (dotRow80ToScaled721CPS mod721 mask721 rep80 rep256 expSteps uRow vRows (fun g r => (g, r))).2 :=
  dotRowOuterCPS_eta mod721 mask721 rep80 rep256 expSteps uRow vRows k

private lemma sumAbsTwosOuterCPS_fst (m u : ℕ) :
    (sumAbsTwos256CPS m u (fun g w => (g, w))).1 = sumAbsTwos256CPS m u (fun g _ => g) := by
  conv_rhs => rw [sumAbsTwosOuterCPS_pair_eta]

private lemma sumAbsTwosOuterCPS_snd (m u : ℕ) :
    (sumAbsTwos256CPS m u (fun g w => (g, w))).2 = sumAbsTwos256CPS m u (fun _ w => w) := by
  conv_rhs => rw [sumAbsTwosOuterCPS_pair_eta]

private lemma sumAbsTwosOuterCPS_pair_split (m u : ℕ) :
    sumAbsTwos256CPS m u (fun g w => (g, w)) =
      (sumAbsTwos256CPS m u (fun g _ => g), sumAbsTwos256CPS m u (fun _ w => w)) := by
  conv_lhs => rw [sumAbsTwosOuterCPS_eta]

private lemma swarSumAbsCPS_fst (sp : SwarSumSpec) (u : ℕ) :
    (swarSumAbsCPS sp u (fun g s => (g, s))).1 = swarSumAbsCPS sp u (fun g _ => g) := by
  conv_rhs => rw [swarSumAbsCPS_pair_eta]

private lemma swarSumAbsCPS_snd (sp : SwarSumSpec) (u : ℕ) :
    (swarSumAbsCPS sp u (fun g s => (g, s))).2 = swarSumAbsCPS sp u (fun _ s => s) := by
  conv_rhs => rw [swarSumAbsCPS_pair_eta]

private lemma dotRowOuterCPS_snd
    (mod721 mask721 rep80 rep256 : ℕ) (expSteps : List (ℕ × ℕ × ℕ)) (uRow : ℕ) (vRows : List ℕ) :
    (dotRow80ToScaled721CPS mod721 mask721 rep80 rep256 expSteps uRow vRows (fun g r => (g, r))).2 =
      dotRow80ToScaled721CPS mod721 mask721 rep80 rep256 expSteps uRow vRows (fun _ r => r) := by
  conv_rhs => rw [dotRowOuterCPS_eta]

private def checkOuterSeedTailFastGen (mMax : ℕ) : Bool :=
  let ctx := mkOuterRecContext
  let ps := outerSeedPhiCheckpoint
  sumAbsTwos256CPS mMax outerSeedKummerEnd.hhTwos fun gHhTot w1HhFinal =>
  sumAbsTwos256CPS mMax ps.phi0Twos fun gPhiTot w1Phi0 =>
  sumAbsTwos256CPS outerSeedMPHPair.1 outerSeedPHTwos fun gPHTot w1PH =>
  let uQ0All := (outerSeedQ0Twos + ctx.biasL) &&& ctx.maskL
  let low255L := repLimbMaskStrict 1441 256 ((1 <<< 255) - 1)
  let twoBiasL := repLimbMaskStrict 1441 256 (1 <<< 255)
  let uQ0Rev := applyRevSteps256 mkRev2048Steps256 uQ0All
  let okQ0Sym := ((uQ0All &&& low255L) == uQ0All) && ((uQ0All + uQ0Rev) == twoBiasL)
  let uQ0From1 := uQ0All >>> ((mMax + 1) * 256)
  let uQ0Pos := (1 <<< 254) + (uQ0From1 <<< 256)
  swarSumAbsCPS ctx.spec721 uQ0Pos fun gQ0Pos sumQ0Pos =>
  gHhTot && gPhiTot && gPHTot && (w1Phi0 * w1HhFinal < (1 <<< 254)) &&
    (ctx.w1DU * w1PH < (1 <<< 254)) && okQ0Sym && gQ0Pos && (sumQ0Pos < (1 <<< 120)) &&
    checkRows36MatchCols vePackedRows36 vePackedCols36 &&
    checkRows36MatchCols voPackedRows36 voPackedCols36

private lemma checkOuterSeedTailFast_eq_gen :
    checkOuterSeedTailFast = checkOuterSeedTailFastGen 720 := by
  unfold checkOuterSeedTailFast checkOuterSeedTailFastGen
  dsimp (config := { zeta := false, zetaDelta := false, proj := false, iota := false }) only

private lemma checkOuterSeedTailFastGen_prods (mMax : ℕ)
    (h : checkOuterSeedTailFastGen mMax = true) :
    (sumAbsTwos256CPS mMax outerSeedPhiCheckpoint.phi0Twos (fun _ w => w)) *
      (sumAbsTwos256CPS mMax outerSeedKummerEnd.hhTwos (fun _ w => w)) < (1 <<< 254) ∧
    mkOuterRecContext.w1DU *
      (sumAbsTwos256CPS outerSeedMPHPair.1 outerSeedPHTwos (fun _ w => w)) < (1 <<< 254) := by
  unfold checkOuterSeedTailFastGen at h
  dsimp (config := { proj := false, iota := false }) only at h
  generalize repLimbMaskStrict 1441 256 ((1 <<< 255) - 1) = l255 at h
  generalize repLimbMaskStrict 1441 256 (1 <<< 255) = tBias at h
  generalize mkRev2048Steps256 = rSteps at h
  rw [sumAbsTwosOuterCPS_step, sumAbsTwosOuterCPS_step,
      sumAbsTwosOuterCPS_step, swarSumAbsCPS_step] at h
  rw [sumAbsTwosOuterCPS_snd, sumAbsTwosOuterCPS_snd, sumAbsTwosOuterCPS_snd] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1.1.2, h.1.1.1.1.1.2⟩

private def finalizeOuterSeedFromKummerGen (mMax ma : ℕ) (ctx : OuterRecContext)
    (ps : OuterSeedPhiState) (ks : OuterSeedKummerState) : OuterRecState :=
  let sf := 1 <<< 112
  sumAbsTwos256CPS mMax ks.hhTwos fun gHhTot w1HhFinal =>
  sumAbsTwos256CPS mMax ps.phi0Twos fun gPhiTot w1Phi0 =>
  convOuterSeedCPS ps.phi0Twos mMax ks.hhTwos mMax mMax false 1 fun gPH pHTwos mpH epH =>
  sumAbsTwos256CPS mpH pHTwos fun gPHTot w1PH =>
  withStrictNat ((ps.errPhi0 * w1HhFinal + (w1Phi0 + ps.errPhi0) * ks.errHh + sf - 1) / sf + epH) fun errPH =>
  convOuterSeedCPS ctx.dU65 ma pHTwos mpH mMax false 1 fun gQ0 q0Twos _ eq0 =>
  withStrictNat ((ctx.uQErr * w1PH + (ctx.w1DU + ctx.uQErr) * errPH + sf - 1) / sf + eq0) fun errQ0U =>
  withStrictNat ((q0Twos + ctx.biasL) &&& ctx.maskL) fun uQ0All =>
  let uQ0From1 := uQ0All >>> ((mMax + 1) * 256)
  withStrictNat ((1 <<< 254) + (uQ0From1 <<< 256)) fun uQ0Pos =>
  swarSumAbsCPS ctx.spec721 uQ0Pos fun gQ0Pos sumQ0Pos =>
  let w1Q0Pos := 2 * sumQ0Pos
  withStrictNat ((uQ0Pos + ctx.mod721 - ctx.bias721) &&& ctx.mask721) fun q0PosTwos =>
  let (sc0Lo, sc0Hi) := outerScaleBrackets64.headD (0, 0)
  withStrictNat ((q0PosTwos * (2 * sc0Lo)) &&& ctx.mask721) fun scaledQ0 =>
  dotRow80ToScaled721CPS ctx.mod721 ctx.mask721 ctx.rep633_80_1 ctx.rep633_256_190
    ctx.exp80To256 (uePackedRows36.headD 0) ctx.veRows80 fun gDot0 g0Scaled =>
  withStrictNat ((scaledQ0 + (ctx.mod721 - g0Scaled)) &&& ctx.mask721) fun diff0 =>
  withStrictNat ((diff0 + ctx.bias721) &&& ctx.mask721) fun uDiff0 =>
  swarSumAbsCPS ctx.spec721 uDiff0 fun gOk0 svdTail0 =>
  withStrictNat (((errQ0U * sc0Hi + w1Q0Pos * (sc0Hi - sc0Lo) + svdTail0 + sf - 1) >>> 112) + 20000) fun err0_64 =>
  let st0 : OuterRecState := {
    currL   := ps.phi0Twos
    prevL   := 0
    w1Prev  := 0
    dCurr   := ps.errPhi0
    dPrev   := 0
    bTuran  := 0
    sumSq64 := err0_64 * err0_64
    guardOk := ks.guardOk && gHhTot && gPhiTot && gPH && gPHTot && gQ0 && gQ0Pos && gDot0 && gOk0
  }
  withStrictOuterRecState st0 id

private lemma finalizeOuterSeedFromKummer_eq_gen
    (ctx : OuterRecContext) (ps : OuterSeedPhiState) (ks : OuterSeedKummerState) :
    finalizeOuterSeedFromKummer ctx ps ks = finalizeOuterSeedFromKummerGen 720 32 ctx ps ks := by
  unfold finalizeOuterSeedFromKummer finalizeOuterSeedFromKummerGen
  dsimp (config := { zeta := false, zetaDelta := false, proj := false, iota := false }) only

private lemma finalizeOuterSeedFromKummerGen_eq (mMax ma : ℕ)
    (ctx : OuterRecContext) (ps : OuterSeedPhiState) (ks : OuterSeedKummerState) :
    finalizeOuterSeedFromKummerGen mMax ma ctx ps ks =
      (let sf := 1 <<< 112
       let hhAbs := sumAbsTwos256CPS mMax ks.hhTwos (fun g w => (g, w))
       let phiAbs := sumAbsTwos256CPS mMax ps.phi0Twos (fun g w => (g, w))
       let pHRes := convOuterSeedCPS ps.phi0Twos mMax ks.hhTwos mMax mMax false 1
         (fun g r m e => (g, r, m, e))
       let pHTwos := pHRes.2.1
       let mpH := pHRes.2.2.1
       let epH := pHRes.2.2.2
       let pHAbs := sumAbsTwos256CPS mpH pHTwos (fun g w => (g, w))
       let errPH := (ps.errPhi0 * hhAbs.2 + (phiAbs.2 + ps.errPhi0) * ks.errHh + sf - 1) / sf + epH
       let qRes := convOuterSeedCPS ctx.dU65 ma pHTwos mpH mMax false 1
         (fun g r m e => (g, r, m, e))
       let qTwos := qRes.2.1
       let eq0 := qRes.2.2.2
       let errQ0U := (ctx.uQErr * pHAbs.2 + (ctx.w1DU + ctx.uQErr) * errPH + sf - 1) / sf + eq0
       let uQAll := (qTwos + ctx.biasL) &&& ctx.maskL
       let uQPos := (1 <<< 254) + ((uQAll >>> ((mMax + 1) * 256)) <<< 256)
       let qPosSum := swarSumAbsCPS ctx.spec721 uQPos (fun g s => (g, s))
       let w1Q0Pos := 2 * qPosSum.2
       let qPosTwos := (uQPos + ctx.mod721 - ctx.bias721) &&& ctx.mask721
       let sc0 := outerScaleBrackets64.headD (0, 0)
       let scaledQ := (qPosTwos * (2 * sc0.1)) &&& ctx.mask721
       let gDot := dotRow80ToScaled721CPS ctx.mod721 ctx.mask721 ctx.rep633_80_1 ctx.rep633_256_190
         ctx.exp80To256 (uePackedRows36.headD 0) ctx.veRows80 (fun g r => (g, r))
       let diff := (scaledQ + (ctx.mod721 - gDot.2)) &&& ctx.mask721
       let uDiff := (diff + ctx.bias721) &&& ctx.mask721
       let diffSum := swarSumAbsCPS ctx.spec721 uDiff (fun g s => (g, s))
       let err0_64 := ((errQ0U * sc0.2 + w1Q0Pos * (sc0.2 - sc0.1) + diffSum.2 + sf - 1) >>> 112) + 20000
       { currL := ps.phi0Twos
         prevL := 0
         w1Prev := 0
         dCurr := ps.errPhi0
         dPrev := 0
         bTuran := 0
         sumSq64 := err0_64 * err0_64
         guardOk := ks.guardOk && hhAbs.1 && phiAbs.1 && pHRes.1 && pHAbs.1 &&
           qRes.1 && qPosSum.1 && gDot.1 && diffSum.1 }) := by
  unfold finalizeOuterSeedFromKummerGen
  rw [sumAbsTwosOuterCPS_step, sumAbsTwosOuterCPS_step, convOuterSeedCPS_step,
      sumAbsTwosOuterCPS_step, withStrictNat_eq, convOuterSeedCPS_step,
      withStrictNat_eq, withStrictNat_eq, withStrictNat_eq, swarSumAbsCPS_step,
      withStrictNat_eq]
  rcases hsc : outerScaleBrackets64.headD (0, 0) with ⟨scLo, scHi⟩
  dsimp only
  rw [withStrictNat_eq, dotRowOuterCPS_step, withStrictNat_eq, withStrictNat_eq,
      swarSumAbsCPS_step, withStrictNat_eq, withStrictOuterRecState_eq, id_eq]

private lemma finalizeOuterSeedFromKummerGen_currL (mMax ma : ℕ)
    (ctx : OuterRecContext) (ps : OuterSeedPhiState) (ks : OuterSeedKummerState) :
    (finalizeOuterSeedFromKummerGen mMax ma ctx ps ks).currL = ps.phi0Twos := by
  rw [finalizeOuterSeedFromKummerGen_eq]

private lemma finalizeOuterSeedFromKummerGen_dCurr (mMax ma : ℕ)
    (ctx : OuterRecContext) (ps : OuterSeedPhiState) (ks : OuterSeedKummerState) :
    (finalizeOuterSeedFromKummerGen mMax ma ctx ps ks).dCurr = ps.errPhi0 := by
  rw [finalizeOuterSeedFromKummerGen_eq]

private lemma finalizeOuterSeedFromKummerGen_dotGuard (mMax ma : ℕ)
    (ctx : OuterRecContext) (ps : OuterSeedPhiState) (ks : OuterSeedKummerState)
    (h : (finalizeOuterSeedFromKummerGen mMax ma ctx ps ks).guardOk = true) :
    (dotRow80ToScaled721CPS ctx.mod721 ctx.mask721 ctx.rep633_80_1 ctx.rep633_256_190
      ctx.exp80To256 (uePackedRows36.headD 0) ctx.veRows80 (fun g r => (g, r))).1 = true := by
  rw [finalizeOuterSeedFromKummerGen_eq] at h
  dsimp only at h
  simp only [Bool.and_eq_true] at h
  exact h.1.2

private lemma finalizeOuterSeedFromKummerGen_guards (mMax ma : ℕ)
    (ctx : OuterRecContext) (ps : OuterSeedPhiState) (ks : OuterSeedKummerState)
    (h : (finalizeOuterSeedFromKummerGen mMax ma ctx ps ks).guardOk = true) :
    let pHRes := convOuterSeedCPS ps.phi0Twos mMax ks.hhTwos mMax mMax false 1 (fun g r m e => (g, r, m, e))
    let qRes := convOuterSeedCPS ctx.dU65 ma pHRes.2.1 pHRes.2.2.1 mMax false 1 (fun g r m e => (g, r, m, e))
    let uQAll := (qRes.2.1 + ctx.biasL) &&& ctx.maskL
    let uQPos := (1 <<< 254) + ((uQAll >>> ((mMax + 1) * 256)) <<< 256)
    let qPosTwos := (uQPos + ctx.mod721 - ctx.bias721) &&& ctx.mask721
    let sc0Lo := (outerScaleBrackets64.headD (0, 0)).1
    let scaledQ := (qPosTwos * (2 * sc0Lo)) &&& ctx.mask721
    let g0Scaled := dotRow80ToScaled721CPS ctx.mod721 ctx.mask721 ctx.rep633_80_1 ctx.rep633_256_190
      ctx.exp80To256 (uePackedRows36.headD 0) ctx.veRows80 (fun _ r => r)
    let diff := (scaledQ + (ctx.mod721 - g0Scaled)) &&& ctx.mask721
    let uDiff := (diff + ctx.bias721) &&& ctx.mask721
    (sumAbsTwos256CPS mMax ks.hhTwos (fun g _ => g)) = true ∧
    (sumAbsTwos256CPS mMax ps.phi0Twos (fun g _ => g)) = true ∧
    pHRes.1 = true ∧
    (sumAbsTwos256CPS pHRes.2.2.1 pHRes.2.1 (fun g _ => g)) = true ∧
    qRes.1 = true ∧
    (swarSumAbsCPS ctx.spec721 uQPos (fun g _ => g)) = true ∧
    (swarSumAbsCPS ctx.spec721 uDiff (fun g _ => g)) = true := by
  rw [finalizeOuterSeedFromKummerGen_eq] at h
  dsimp only at h ⊢
  simp only [Bool.and_eq_true] at h
  refine ⟨?_, ?_, h.1.1.1.1.1.2, ?_, h.1.1.1.2, ?_, ?_⟩
  · rw [← sumAbsTwosOuterCPS_fst]; exact h.1.1.1.1.1.1.1.2
  · rw [← sumAbsTwosOuterCPS_fst]; exact h.1.1.1.1.1.1.2
  · rw [← sumAbsTwosOuterCPS_fst]; exact h.1.1.1.1.2
  · rw [← swarSumAbsCPS_fst]; exact h.1.1.2
  · rw [← dotRowOuterCPS_snd, ← swarSumAbsCPS_fst]; exact h.2

private lemma finalizeOuterSeedFromKummerGen_sumSq64 (mMax ma : ℕ)
    (ctx : OuterRecContext) (ps : OuterSeedPhiState) (ks : OuterSeedKummerState) :
    let sf := 1 <<< 112
    let w1Hh := sumAbsTwos256CPS mMax ks.hhTwos (fun _ w => w)
    let w1Phi := sumAbsTwos256CPS mMax ps.phi0Twos (fun _ w => w)
    let pHRes := convOuterSeedCPS ps.phi0Twos mMax ks.hhTwos mMax mMax false 1 (fun g r m e => (g, r, m, e))
    let w1PH := sumAbsTwos256CPS pHRes.2.2.1 pHRes.2.1 (fun _ w => w)
    let errPH := (ps.errPhi0 * w1Hh + (w1Phi + ps.errPhi0) * ks.errHh + sf - 1) / sf + pHRes.2.2.2
    let qRes := convOuterSeedCPS ctx.dU65 ma pHRes.2.1 pHRes.2.2.1 mMax false 1 (fun g r m e => (g, r, m, e))
    let errQ0U := (ctx.uQErr * w1PH + (ctx.w1DU + ctx.uQErr) * errPH + sf - 1) / sf + qRes.2.2.2
    let uQAll := (qRes.2.1 + ctx.biasL) &&& ctx.maskL
    let uQPos := (1 <<< 254) + ((uQAll >>> ((mMax + 1) * 256)) <<< 256)
    let sumQPos := swarSumAbsCPS ctx.spec721 uQPos (fun _ s => s)
    let w1QPos := 2 * sumQPos
    let qPosTwos := (uQPos + ctx.mod721 - ctx.bias721) &&& ctx.mask721
    let sc0Lo := (outerScaleBrackets64.headD (0, 0)).1
    let sc0Hi := (outerScaleBrackets64.headD (0, 0)).2
    let scaledQ := (qPosTwos * (2 * sc0Lo)) &&& ctx.mask721
    let g0Scaled := dotRow80ToScaled721CPS ctx.mod721 ctx.mask721 ctx.rep633_80_1 ctx.rep633_256_190
      ctx.exp80To256 (uePackedRows36.headD 0) ctx.veRows80 (fun _ r => r)
    let diff := (scaledQ + (ctx.mod721 - g0Scaled)) &&& ctx.mask721
    let uDiff := (diff + ctx.bias721) &&& ctx.mask721
    let svdTail := swarSumAbsCPS ctx.spec721 uDiff (fun _ s => s)
    let err0_64 := ((errQ0U * sc0Hi + w1QPos * (sc0Hi - sc0Lo) + svdTail + sf - 1) >>> 112) + 20000
    (finalizeOuterSeedFromKummerGen mMax ma ctx ps ks).sumSq64 = err0_64 * err0_64 := by
  rw [finalizeOuterSeedFromKummerGen_eq]
  dsimp only
  rw [sumAbsTwosOuterCPS_snd, sumAbsTwosOuterCPS_snd, sumAbsTwosOuterCPS_snd,
      swarSumAbsCPS_snd, dotRowOuterCPS_snd, swarSumAbsCPS_snd]

attribute [local irreducible] finalizeOuterSeedFromKummer finalizeOuterSeedFromKummerGen

lemma abs_packed36Coeff_le_pow35 (u q : ℕ) : |packed36Coeff u q| ≤ (2 ^ 35 : ℤ) := by
  rw [packedCoeff_eq_natLimb, abs_le]
  have h := natLimb_lt 36 u q
  omega

lemma abs_dot104_packed36Coeff_le (u v : ℕ) :
    |∑ q ∈ Finset.range 104, packed36Coeff u q * packed36Coeff v q| ≤ 104 * (2 ^ 35 * 2 ^ 35) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ q ∈ Finset.range 104,
      |packed36Coeff u q * packed36Coeff v q| ≤ (2 ^ 35 * 2 ^ 35 : ℤ) := by
    intro q _
    rw [abs_mul]
    exact mul_le_mul (abs_packed36Coeff_le_pow35 u q) (abs_packed36Coeff_le_pow35 v q)
      (abs_nonneg _) (by positivity)
  exact (Finset.sum_le_sum hterm).trans (by simp)

lemma int_modEq_of_eq {m a b : ℤ} (h : a = b) : a ≡ b [ZMOD m] :=
  h ▸ Int.ModEq.rfl

lemma nat_linear_div_176_eq (a b c d e : ℕ) :
    ((b : ℝ) / (2 : ℝ) ^ 64) * ((a : ℝ) / (2 : ℝ) ^ 112) +
      ((d : ℝ) / (2 : ℝ) ^ 64) * ((c : ℝ) / (2 : ℝ) ^ 112) +
      (e : ℝ) / (2 : ℝ) ^ 176 =
    ((a * b + c * d + e : ℕ) : ℝ) / (2 : ℝ) ^ 176 := by
  have h64 : ((2 : ℝ) ^ 64) ≠ 0 := by positivity
  have h112 : ((2 : ℝ) ^ 112) ≠ 0 := by positivity
  have h176 : (2 : ℝ) ^ 176 = (2 : ℝ) ^ 64 * (2 : ℝ) ^ 112 := by norm_num
  rw [h176]
  push_cast
  field_simp [h64, h112]

lemma nat_div_176_le_shr112 (X : ℕ) :
    (X : ℝ) / (2 : ℝ) ^ 176 ≤
      (((X + (1 <<< 112) - 1) >>> 112 : ℕ) : ℝ) / (2 : ℝ) ^ 64 := by
  rw [Nat.shiftRight_eq_div_pow]
  have hsf : (1 <<< 112) = 2 ^ 112 := by simp [Nat.shiftLeft_eq]
  rw [hsf]
  have h1 : X ≤ ((X + 2 ^ 112 - 1) / 2 ^ 112) * 2 ^ 112 :=
    le_div_ceil_mul X (2 ^ 112) (by positivity)
  have h2 : (X : ℝ) ≤ ((((X + 2 ^ 112 - 1) / 2 ^ 112 : ℕ) : ℝ)) * (2 : ℝ) ^ 112 := by
    exact_mod_cast h1
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h176 : (2 : ℝ) ^ 176 = (2 : ℝ) ^ 64 * (2 : ℝ) ^ 112 := by norm_num
  rw [h176]
  linarith only [h2]

private lemma nat_div_176_le_shr112_add (X : ℕ) :
    (X : ℝ) / (2 : ℝ) ^ 176 ≤
      ((((X + (1 <<< 112) - 1) >>> 112) + 20000 : ℕ) : ℝ) / (2 : ℝ) ^ 64 := by
  refine (nat_div_176_le_shr112 X).trans ?_
  gcongr
  exact Nat.le_add_right _ 20000

lemma dotRow80ToScaled721CPS_lt_of_mask
    (mod721 mask721 rep80 rep256 : ℕ) (expSteps : List (ℕ × ℕ × ℕ))
    (uRow36 : ℕ) (vRows80 : List ℕ)
    (hmask : mask721 = (1 <<< (721 * 256)) - 1) :
    dotRow80ToScaled721CPS mod721 mask721 rep80 rep256 expSteps uRow36 vRows80 (fun _ r => r) <
      2 ^ (721 * 256) := by
  have hmask' : mask721 = 2 ^ (721 * 256) - 1 := by
    rw [hmask, Nat.shiftLeft_eq, one_mul]
  rw [← dotRowOuterCPS_snd]
  unfold dotRow80ToScaled721CPS
  simp only [withStrictNat_eq]
  suffices hloop : ∀ (uRem : ℕ) (vs : List ℕ) (pA nA sP sN : ℕ),
      (dotRow80ToScaled721CPS.loop mod721 mask721 rep80 rep256 expSteps
        (fun g r => (g, r)) ((1 <<< 36) - 1) (1 <<< 35) uRem vs pA nA sP sN).2 <
        2 ^ (721 * 256) from hloop uRow36 vRows80 0 0 0 0
  intro uRem vs
  induction vs generalizing uRem with
  | nil =>
      intro pA nA sP sN
      simp only [dotRow80ToScaled721CPS.loop, withStrictNat_eq]
      split_ifs
      · positivity
      · dsimp only; rw [hmask', nat_and_two_pow_sub_one]; exact Nat.mod_lt _ (by positivity)
  | cons vRow vs ih =>
      intro pA nA sP sN
      simp only [dotRow80ToScaled721CPS.loop, withStrictNat_eq]
      split_ifs
      · exact ih _ _ _ _ _
      · exact ih _ _ _ _ _
      · exact ih _ _ _ _ _

lemma limbs_of_zmod_sum {L u bias : ℕ} (dLimb : ℕ → ℤ)
    (hbias : bias = ∑ n ∈ Finset.range L, (2 ^ 254) * (2 ^ 256) ^ n)
    (hu_lt : u < 2 ^ (L * 256))
    (hd_bd : ∀ n < L, |dLimb n| < (2 ^ 254 : ℤ))
    (hmod : (u : ℤ) ≡
      (∑ n ∈ Finset.range L, dLimb n * ((2 ^ 256 : ℕ) : ℤ) ^ n) + (bias : ℤ)
      [ZMOD ((2 ^ (L * 256) : ℕ) : ℤ)]) :
    ∀ n < L, biasedLimbOuter u n = dLimb n := by
  let cVal : ℕ → ℕ := fun n => (dLimb n + (2 ^ 254 : ℤ)).toNat
  have hc_lt : ∀ n < L, cVal n < 2 ^ 256 := by
    intro n hn; have := abs_lt.mp (hd_bd n hn); dsimp only [cVal]; omega
  have htarget_lt : ∑ n ∈ Finset.range L, cVal n * (2 ^ 256) ^ n < 2 ^ (L * 256) :=
    sum_lt_pow_mul 256 L cVal hc_lt
  have hsum_cast :
      (((∑ n ∈ Finset.range L, cVal n * (2 ^ 256) ^ n : ℕ) : ℤ)) =
      (∑ n ∈ Finset.range L, dLimb n * ((2 ^ 256 : ℕ) : ℤ) ^ n) + (bias : ℤ) := by
    rw [hbias]
    push_cast
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_range] at hn
    have hbd := abs_lt.mp (hd_bd n hn)
    dsimp only [cVal]
    rw [Int.toNat_of_nonneg (by omega)]
    push_cast
    ring
  have hu_mod_nat : (u : ℤ) ≡
      ((∑ n ∈ Finset.range L, cVal n * (2 ^ 256) ^ n : ℕ) : ℤ)
      [ZMOD ((2 ^ (L * 256) : ℕ) : ℤ)] := by
    rwa [hsum_cast]
  have hu_eq : u = ∑ n ∈ Finset.range L, cVal n * (2 ^ 256) ^ n :=
    nat_eq_of_zmodEq_lt hu_mod_nat hu_lt htarget_lt
  intro n hn
  rw [biasedLimbOuter, hu_eq, natLimb_sum_of_lt 256 L cVal hc_lt n hn]
  have hbd := abs_lt.mp (hd_bd n hn)
  dsimp only [cVal]
  rw [Int.toNat_of_nonneg (by omega)]
  ring

private lemma convOuterSeed_eval_bound_trunc (aTwos ma bTwos mb mkeep : ℕ)
    (hma : 2 * ma + 1 < 32768) (hmb : 2 * mb + 1 < 32768)
    (hgt : ¬ ma + mb ≤ mkeep)
    (hmc_pow : 2 * mkeep + 1 ≤ 2 ^ 11)
    (hlo_pow : ma + mb - mkeep ≤ 2 ^ 10)
    (hca_bd : ∀ k < (2 * ma + 1) + (2 * mb + 1) - 1,
      |∑ ij ∈ (Finset.range (2 * ma + 1) ×ˢ Finset.range (2 * mb + 1)).filter (fun ij => ij.1 + ij.2 = k),
        (1 : ℤ) *
          biasedLimbOuter (unbiasTwosOuter ma aTwos) ij.1 *
          biasedLimbOuter (unbiasTwosOuter mb bTwos) ij.2| < ((2 ^ 254 : ℕ) : ℤ))
    (hg : (convOuterSeedCPS aTwos ma bTwos mb mkeep false 1 (fun g out _ err => (g, out, err))).1 = true)
    (s : ℝ) :
    ‖evalLaurentOuterC mkeep
        (unbiasTwosOuter mkeep
          (convOuterSeedCPS aTwos ma bTwos mb mkeep false 1 (fun g out _ err => (g, out, err))).2.1) s -
      evalLaurentOuterC ma (unbiasTwosOuter ma aTwos) s *
        evalLaurentOuterC mb (unbiasTwosOuter mb bTwos) s‖ ≤
      (((convOuterSeedCPS aTwos ma bTwos mb mkeep false 1 (fun g out _ err => (g, out, err))).2.2 : ℕ) : ℝ) /
        (2 : ℝ) ^ 112 := by
  have h := convOuterSeed_eval_bound aTwos ma bTwos mb mkeep false 1
    hma hmb (by decide)
    (by rw [if_neg hgt]; exact hmc_pow)
    (by rw [if_neg hgt]; exact hlo_pow)
    (by simpa only [Bool.false_eq_true, ↓reduceIte] using hca_bd)
    hg s
  rw [if_neg hgt] at h
  simpa only [Bool.false_eq_true, ↓reduceIte, one_mul, Nat.cast_one, div_one] using h

private lemma finalizeOuterSeed_h0_bound (s : ℝ)
    (ctx : OuterRecContext) (ps : OuterSeedPhiState) (ksEnd : OuterSeedKummerState)
    (hdU65_ctx : ctx.dU65 = packIntListPow2 256 (1 <<< 254) buildOuterDUSpec.1)
    (hw1DU_ctx : ctx.w1DU = sumNatAbs buildOuterDUSpec.1)
    (hbiasL_ctx : ctx.biasL = repLimbMaskStrict 1441 256 (1 <<< 254))
    (hmaskL_ctx : ctx.maskL = (1 <<< (1441 * 256)) - 1)
    (hmod721_ctx : ctx.mod721 = 1 <<< (721 * 256))
    (hmask721_ctx : ctx.mask721 = (1 <<< (721 * 256)) - 1)
    (hbias721_ctx : ctx.bias721 = repLimbMaskStrict 721 256 (1 <<< 254))
    (hspec721_ctx : ctx.spec721 = mkSwarSumSpecStrict 721 256 254 10)
    (hdu :
      ‖evalLaurentOuterC 32
          ((ctx.dU65 + repLimbMaskStrict 65 256 (1 <<< 254)) &&& ((1 <<< (65 * 256)) - 1)) s -
        Complex.I * (outerPeriodicShift s : ℂ)‖ ≤ (ctx.uQErr : ℝ) / (2 : ℝ) ^ 112 ∧
      ‖evalLaurentOuterC 32
          ((ctx.dU65 + repLimbMaskStrict 65 256 (1 <<< 254)) &&& ((1 <<< (65 * 256)) - 1)) s‖ ≤
        (ctx.w1DU : ℝ) / (2 : ℝ) ^ 112)
    (hdot_coeff_in : ∀ n < 721,
      biasedLimbOuter
        (((dotRow80ToScaled721CPS ctx.mod721 ctx.mask721 ctx.rep633_80_1 ctx.rep633_256_190
            ctx.exp80To256 (uePackedRows36.headD 0) ctx.veRows80 (fun _ r => r)) +
          ctx.bias721) &&& ctx.mask721) n =
        if n < 633 then
          (∑ q ∈ Finset.range 104,
            packed36Coeff (uePackedRows36.headD 0) q *
              packed36Coeff (vePackedCols36.getD n 0) q) * (2 ^ 112 : ℤ)
        else 0)
    (hq0_eq_in :
      convOuterSeedCPS ctx.dU65 32 outerSeedPHTwos outerSeedMPHPair.1 720 false 1
        (fun g r m e => (g, r, m, e)) =
      (true, outerSeedQ0Twos, outerSeedMQ0Pair.1, outerSeedMQ0Pair.2))
    (hg0_lt_in :
      dotRow80ToScaled721CPS ctx.mod721 ctx.mask721 ctx.rep633_80_1 ctx.rep633_256_190
        ctx.exp80To256 (uePackedRows36.headD 0) ctx.veRows80 (fun _ r => r) < 2 ^ (721 * 256))
    (hguard : outerCheckpointState0.guardOk = true)
    (hst0_g : finalizeOuterSeedFromKummer ctx ps ksEnd = outerCheckpointState0)
    (hprod_ph_in : (sumAbsTwos256CPS 720 ps.phi0Twos (fun _ w => w)) *
      (sumAbsTwos256CPS 720 ksEnd.hhTwos (fun _ w => w)) < (1 <<< 254))
    (hprod_q0_in : ctx.w1DU *
      (sumAbsTwos256CPS
        (convOuterSeedCPS ps.phi0Twos 720 ksEnd.hhTwos 720 720 false 1 (fun g r m e => (g, r, m, e))).2.2.1
        (convOuterSeedCPS ps.phi0Twos 720 ksEnd.hhTwos 720 720 false 1 (fun g r m e => (g, r, m, e))).2.1
        (fun _ w => w)) < (1 <<< 254))
    (hpH_val_pre : (convOuterSeedCPS ps.phi0Twos 720 ksEnd.hhTwos 720 720 false 1
      (fun g r m e => (g, r, m, e))).2.1 = outerSeedPHTwos)
    (hmpH_val_pre : (convOuterSeedCPS ps.phi0Twos 720 ksEnd.hhTwos 720 720 false 1
      (fun g r m e => (g, r, m, e))).2.2.1 = outerSeedMPHPair.1)
    (hphi0_sound : ‖evalLaurentOuterC 720 (unbiasTwosOuter 720 ps.phi0Twos) s -
      (Real.exp (-(outerPeriodicShift s) ^ 2 / 2) : ℂ)‖ ≤ (ps.errPhi0 : ℝ) / (2 : ℝ) ^ 112)
    (hksEnd_sound : ‖evalLaurentOuterC 720 (unbiasTwosOuter 720 ksEnd.hhTwos) s -
      (kummerHornerTail (outerPeriodicShift s) 60 : ℂ)‖ ≤
      (ksEnd.errHh : ℝ) / (2 : ℝ) ^ 112) :
    |kummerErfApprox 60 (outerPeriodicShift s) - outerApproxProfile 0 s| ≤
      (outerCheckpointState0.sumSq64.sqrt : ℝ) / (2 : ℝ) ^ 64 := by
    set sf : ℕ := 1 <<< 112
    have hsf_eq : (sf : ℝ) = (2 : ℝ) ^ 112 := by norm_num [sf, Nat.shiftLeft_eq]
    have h0_bound : |kummerErfApprox 60 (outerPeriodicShift s) - outerApproxProfile 0 s| ≤
        (outerCheckpointState0.sumSq64.sqrt : ℝ) / (2 : ℝ) ^ 64 := by
      have hsc := outerScaleAndWitnesses_ok
      simp only [checkOuterScaleAndWitnesses, Bool.and_eq_true] at hsc
      set sc0Pair := outerScaleBrackets64.headD (0, 0)
      have hsc0Pair_def : outerScaleBrackets64.headD (0, 0) = sc0Pair := rfl
      set sc0Lo := sc0Pair.1
      set sc0Hi := sc0Pair.2
      have hsc0Lo_def : sc0Pair.1 = sc0Lo := rfl
      have hsc0Hi_def : sc0Pair.2 = sc0Hi := rfl
      have hbr0 : sc0Lo * sc0Lo * 314159265358979323847 ≤ 2 * 100000000000000000000 * (1 <<< 128) ∧
          2 * 100000000000000000000 * (1 <<< 128) ≤ sc0Hi * sc0Hi * 314159265358979323846 ∧
          sc0Lo < 1 <<< 65 ∧ sc0Lo ≤ sc0Hi := by
        decide
      clear_value sc0Lo sc0Hi sc0Pair
      have hpi_lo : (314159265358979323846 : ℝ) / 100000000000000000000 ≤ π := by
        linarith [Real.pi_gt_d20]
      have hpi_hi : π ≤ (314159265358979323847 : ℝ) / 100000000000000000000 := by
        linarith [Real.pi_lt_d20]
      have hsc_lo : (sc0Lo : ℝ) / (2 : ℝ) ^ 64 ≤ √(2 / π) := by
        rw [div_le_iff₀ (by positivity),
            ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (sc0Lo : ℝ)),
            ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 64),
            ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 / π)]
        refine Real.sqrt_le_sqrt ?_
        rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]
        have h1 : ((sc0Lo * sc0Lo : ℕ) : ℝ) * π ≤
            ((sc0Lo * sc0Lo : ℕ) : ℝ) * ((314159265358979323847 : ℝ) / 100000000000000000000) := by
          gcongr
        have h2 : ((sc0Lo * sc0Lo * 314159265358979323847 : ℕ) : ℝ) ≤
            ((2 * 100000000000000000000 * (1 <<< 128) : ℕ) : ℝ) := by
          exact_mod_cast hbr0.1
        push_cast at h1 h2; norm_num [Nat.shiftLeft_eq] at h1 h2 ⊢
        linarith
      have hsc_hi : √(2 / π) ≤ (sc0Hi : ℝ) / (2 : ℝ) ^ 64 := by
        rw [le_div_iff₀ (by positivity),
            ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (sc0Hi : ℝ)),
            ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 64),
            ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 / π)]
        refine Real.sqrt_le_sqrt ?_
        rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos]
        have h1 : ((sc0Hi * sc0Hi : ℕ) : ℝ) * ((314159265358979323846 : ℝ) / 100000000000000000000) ≤
            ((sc0Hi * sc0Hi : ℕ) : ℝ) * π := by
          gcongr
        have h2 : ((2 * 100000000000000000000 * (1 <<< 128) : ℕ) : ℝ) ≤
            ((sc0Hi * sc0Hi * 314159265358979323846 : ℕ) : ℝ) := by
          exact_mod_cast hbr0.2.1
        push_cast at h1 h2; norm_num [Nat.shiftLeft_eq] at h1 h2 ⊢
        linarith
      have hkummer_eq : kummerErfApprox 60 (outerPeriodicShift s) =
          √(2 / π) * (Real.exp (-(outerPeriodicShift s) ^ 2 / 2) *
            ((outerPeriodicShift s) * kummerHornerTail (outerPeriodicShift s) 60)) := by
        unfold kummerErfApprox gaussianPDFReal
        rw [kummerHornerTail_60_eq]
        have hsq : √(2 / π) = 2 * (√(2 * π))⁻¹ := by
          have hp2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
          have hppi : (0 : ℝ) < √π := Real.sqrt_pos.mpr Real.pi_pos
          rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
          have h2sq : (2 : ℝ) = √2 * √2 := (Real.mul_self_sqrt (by norm_num)).symm
          calc √2 / √π = (√2 * √2) / (√2 * √π) := by field_simp [hp2.ne', hppi.ne']
            _ = 2 * (√2 * √π)⁻¹ := by rw [← h2sq, div_eq_mul_inv]
        rw [hsq]
        norm_num
        ring
      have hst0_k : finalizeOuterSeedFromKummer ctx ps ksEnd = outerCheckpointState0 := hst0_g
      set pHTwos := (convOuterSeedCPS ps.phi0Twos 720 ksEnd.hhTwos 720 720 false 1
        (fun g r m e => (g, r, m, e))).2.1
      set mpH := (convOuterSeedCPS ps.phi0Twos 720 ksEnd.hhTwos 720 720 false 1
        (fun g r m e => (g, r, m, e))).2.2.1
      set epH := (convOuterSeedCPS ps.phi0Twos 720 ksEnd.hhTwos 720 720 false 1
        (fun g r m e => (g, r, m, e))).2.2.2
      set q0Twos := (convOuterSeedCPS ctx.dU65 32 pHTwos mpH 720 false 1
        (fun g r m e => (g, r, m, e))).2.1
      set eq0 := (convOuterSeedCPS ctx.dU65 32 pHTwos mpH 720 false 1
        (fun g r m e => (g, r, m, e))).2.2.2
      set uQ0All := (q0Twos + ctx.biasL) &&& ctx.maskL
      have hpH_val : pHTwos = outerSeedPHTwos := hpH_val_pre
      have hmpH_val : mpH = outerSeedMPHPair.1 := hmpH_val_pre
      have hq0_val : q0Twos = outerSeedQ0Twos := by
        dsimp (config := { proj := false }) only [q0Twos]
        rw [hpH_val, hmpH_val, hq0_eq_in]
      have hq0_sym_chk :
          ((uQ0All &&& repLimbMaskStrict 1441 256 ((1 <<< 255) - 1)) == uQ0All) &&
          ((uQ0All + applyRevSteps256 mkRev2048Steps256 uQ0All) ==
            repLimbMaskStrict 1441 256 (1 <<< 255)) &&
          (mpH == 720) &&
          ((convOuterSeedCPS ctx.dU65 32 pHTwos mpH 720 false 1
            (fun g r m e => (g, r, m, e))).2.2.1 == 720) = true := by
        have hmq0_p : (convOuterSeedCPS ctx.dU65 32 pHTwos mpH 720 false 1
            (fun g r m e => (g, r, m, e))).2.2.1 = outerSeedMQ0Pair.1 := by
          rw [hpH_val, hmpH_val, hq0_eq_in]
        have hbiasL_def := hbiasL_ctx
        have hmaskL_def := hmaskL_ctx
        rw [hmq0_p, hmpH_val]
        dsimp only [uQ0All]
        rw [hq0_val, hbiasL_def, hmaskL_def]
        have haux := outerSeedQ0SymAux_ok
        unfold checkOuterSeedQ0SymAux at haux
        exact (Bool.and_eq_true _ _ |>.mp haux).1
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq0_sym_chk
      have hmpH_eq : mpH = 720 := hq0_sym_chk.1.2
      have hmq0_eq : (convOuterSeedCPS ctx.dU65 32 pHTwos mpH 720 false 1
          (fun g r m e => (g, r, m, e))).2.2.1 = 720 := hq0_sym_chk.2
      have huQ0All_lt : uQ0All < 2 ^ (1441 * 256) := by
        have hmL := hmaskL_ctx
        dsimp only [uQ0All]; rw [hmL]
        rw [Nat.shiftLeft_eq, one_mul, nat_and_two_pow_sub_one]
        exact Nat.mod_lt _ (by positivity)
      have hq0_sym := symOk_odd_evalLaurentOuterC
        (u := uQ0All)
        (low255L := repLimbMaskStrict 1441 256 ((1 <<< 255) - 1))
        (twoBiasL := repLimbMaskStrict 1441 256 (1 <<< 255))
        rfl rfl huQ0All_lt hq0_sym_chk.1.1.1 hq0_sym_chk.1.1.2 s
      have hgKum_ok :
          (sumAbsTwos256CPS 720 ksEnd.hhTwos (fun g _ => g)) = true ∧
          (sumAbsTwos256CPS 720 ps.phi0Twos (fun g _ => g)) = true ∧
          (convOuterSeedCPS ps.phi0Twos 720 ksEnd.hhTwos 720 720 false 1 (fun g o m e => (g, o, m, e))).1 = true ∧
          (sumAbsTwos256CPS mpH pHTwos (fun g _ => g)) = true ∧
          (convOuterSeedCPS ctx.dU65 32 pHTwos mpH 720 false 1 (fun g o m e => (g, o, m, e))).1 = true ∧
          (swarSumAbsCPS ctx.spec721 ((1 <<< 254) + ((uQ0All >>> (721 * 256)) <<< 256)) (fun g _ => g)) = true ∧
          (let uQ0Pos := (1 <<< 254) + ((uQ0All >>> (721 * 256)) <<< 256)
           let q0PosTwos := (uQ0Pos + ctx.mod721 - ctx.bias721) &&& ctx.mask721
           let scaledQ0 := (q0PosTwos * (2 * sc0Lo)) &&& ctx.mask721
           let g0Scaled := dotRow80ToScaled721CPS ctx.mod721 ctx.mask721 ctx.rep633_80_1 ctx.rep633_256_190
             ctx.exp80To256 (uePackedRows36.headD 0) ctx.veRows80 (fun _ r => r)
           let diff0 := (scaledQ0 + (ctx.mod721 - g0Scaled)) &&& ctx.mask721
           let uDiff0 := (diff0 + ctx.bias721) &&& ctx.mask721
           swarSumAbsCPS ctx.spec721 uDiff0 (fun g _ => g)) = true := by
        have hfg : (finalizeOuterSeedFromKummerGen 720 32 ctx ps ksEnd).guardOk = true := by
          rw [← finalizeOuterSeedFromKummer_eq_gen, hst0_k]; exact hguard
        have hg := finalizeOuterSeedFromKummerGen_guards 720 32 ctx ps ksEnd hfg
        dsimp (config := { proj := false, iota := false }) only at hg
        rw [hsc0Pair_def, hsc0Lo_def] at hg
        exact hg
      set w1HhFinal := sumAbsTwos256CPS 720 ksEnd.hhTwos (fun _ w => w)
      set w1Phi0 := sumAbsTwos256CPS 720 ps.phi0Twos (fun _ w => w)
      set w1PH := sumAbsTwos256CPS mpH pHTwos (fun _ w => w)
      have hsum_hh : sumAbsTwos256CPS 720 ksEnd.hhTwos (fun g w => (g, w)) = (true, w1HhFinal) := by
        have h := hgKum_ok.1
        have : sumAbsTwos256CPS 720 ksEnd.hhTwos (fun g w => (g, w)) =
            (sumAbsTwos256CPS 720 ksEnd.hhTwos (fun g _ => g), w1HhFinal) :=
          sumAbsTwosOuterCPS_pair_split 720 ksEnd.hhTwos
        rw [h] at this; exact this
      rw [sumAbsTwosOuter_sound 720 _ (by decide) (by decide)] at hsum_hh
      obtain ⟨hgHh_tot, hw1Hh_tot⟩ := Prod.mk.injEq _ _ _ _ |>.mp hsum_hh
      have hw1Hh : ‖evalLaurentOuterC 720 (unbiasTwosOuter 720 ksEnd.hhTwos) s‖ ≤
          (w1HhFinal : ℝ) / (2 : ℝ) ^ 112 := by
        simpa [hw1Hh_tot] using sumAbsTwosOuter_norm_le (m := 720) (polyTwos := ksEnd.hhTwos)
          (by decide) (by decide) hgHh_tot s
      have hsum_phi0 : sumAbsTwos256CPS 720 ps.phi0Twos (fun g w => (g, w)) = (true, w1Phi0) := by
        have h := hgKum_ok.2.1
        have : sumAbsTwos256CPS 720 ps.phi0Twos (fun g w => (g, w)) =
            (sumAbsTwos256CPS 720 ps.phi0Twos (fun g _ => g), w1Phi0) :=
          sumAbsTwosOuterCPS_pair_split 720 ps.phi0Twos
        rw [h] at this; exact this
      rw [sumAbsTwosOuter_sound 720 _ (by decide) (by decide)] at hsum_phi0
      obtain ⟨hgPhi0_tot, hw1Phi0_tot⟩ := Prod.mk.injEq _ _ _ _ |>.mp hsum_phi0
      have hw1Phi0 : ‖evalLaurentOuterC 720 (unbiasTwosOuter 720 ps.phi0Twos) s‖ ≤
          (w1Phi0 : ℝ) / (2 : ℝ) ^ 112 := by
        simpa [hw1Phi0_tot] using sumAbsTwosOuter_norm_le (m := 720) (polyTwos := ps.phi0Twos)
          (by decide) (by decide) hgPhi0_tot s
      have hw1PH_prod_lt : w1Phi0 * w1HhFinal < 2 ^ 254 := by
        have h2 := hprod_ph_in
        rw [Nat.shiftLeft_eq, one_mul] at h2
        exact h2
      have hconvPH := convOuterSeed_eval_bound_trunc ps.phi0Twos 720 ksEnd.hhTwos 720 720
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by
          have hca := ca_bd_of_swar_sum ps.phi0Twos 720 ksEnd.hhTwos 720 false (by decide) (by decide)
            hgPhi0_tot hgHh_tot (by rwa [hw1Phi0_tot, hw1Hh_tot])
          simpa only [Bool.false_eq_true, ↓reduceIte] using hca)
        (by
          have h := hgKum_ok.2.2.1
          rw [← convOuterSeedCPS_proj1]; exact h) s
      have hphi_err : ‖evalLaurentOuterC 720 (unbiasTwosOuter 720 ps.phi0Twos) s -
            (Real.exp (-(outerPeriodicShift s) ^ 2 / 2) : ℂ)‖ ≤ (ps.errPhi0 : ℝ) / (2 : ℝ) ^ 112 :=
        hphi0_sound
      set errPH := (ps.errPhi0 * w1HhFinal + (w1Phi0 + ps.errPhi0) * ksEnd.errHh + sf - 1) / sf + epH
      have hpH_err : ‖evalLaurentOuterC 720 (unbiasTwosOuter 720 pHTwos) s -
            ((Real.exp (-(outerPeriodicShift s) ^ 2 / 2) *
              kummerHornerTail (outerPeriodicShift s) 60 : ℝ) : ℂ)‖ ≤
            (errPH : ℝ) / (2 : ℝ) ^ 112 := by
        have hconv_err : ‖evalLaurentOuterC 720 (unbiasTwosOuter 720 pHTwos) s -
              evalLaurentOuterC 720 (unbiasTwosOuter 720 ps.phi0Twos) s *
                evalLaurentOuterC 720 (unbiasTwosOuter 720 ksEnd.hhTwos) s‖ ≤ (epH : ℝ) / (2 : ℝ) ^ 112 := by
          have ho : pHTwos = (convOuterSeedCPS ps.phi0Twos 720 ksEnd.hhTwos 720 720 false 1 (fun g o _ e => (g, o, e))).2.1 := by
            exact convOuterSeedCPS_proj21 ps.phi0Twos 720 ksEnd.hhTwos 720 720 false 1
          have he : epH = (convOuterSeedCPS ps.phi0Twos 720 ksEnd.hhTwos 720 720 false 1 (fun g o _ e => (g, o, e))).2.2 := by
            exact convOuterSeedCPS_proj222 ps.phi0Twos 720 ksEnd.hhTwos 720 720 false 1
          rw [ho, he]
          exact hconvPH
        have hprod : ‖evalLaurentOuterC 720 (unbiasTwosOuter 720 ps.phi0Twos) s *
              evalLaurentOuterC 720 (unbiasTwosOuter 720 ksEnd.hhTwos) s -
              ((Real.exp (-(outerPeriodicShift s) ^ 2 / 2) *
                kummerHornerTail (outerPeriodicShift s) 60 : ℝ) : ℂ)‖ ≤
              ((ps.errPhi0 : ℝ) / (2 : ℝ) ^ 112) * ((w1HhFinal : ℝ) / (2 : ℝ) ^ 112) +
              (((w1Phi0 : ℝ) + (ps.errPhi0 : ℝ)) / (2 : ℝ) ^ 112) * ((ksEnd.errHh : ℝ) / (2 : ℝ) ^ 112) := by
          set A := evalLaurentOuterC 720 (unbiasTwosOuter 720 ps.phi0Twos) s
          set B := evalLaurentOuterC 720 (unbiasTwosOuter 720 ksEnd.hhTwos) s
          set a : ℂ := (Real.exp (-(outerPeriodicShift s) ^ 2 / 2) : ℂ)
          set b : ℂ := (kummerHornerTail (outerPeriodicShift s) 60 : ℂ)
          have ha_le : ‖a‖ ≤ ((w1Phi0 : ℝ) + (ps.errPhi0 : ℝ)) / (2 : ℝ) ^ 112 := by
            have h1 : ‖a‖ ≤ ‖A‖ + ‖A - a‖ := by
              have := norm_sub_le A (A - a)
              simpa using this
            have h2 := add_le_add hw1Phi0 hphi_err
            linarith only [h1, h2]
          have hsub : A * B - a * b = (A - a) * B + a * (B - b) := by ring
          rw [show ((Real.exp (-(outerPeriodicShift s) ^ 2 / 2) *
              kummerHornerTail (outerPeriodicShift s) 60 : ℝ) : ℂ) = a * b by
                dsimp only [a, b]; exact Complex.ofReal_mul _ _, hsub]
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_mul]
            exact mul_le_mul hphi_err hw1Hh (norm_nonneg _) (by positivity)
          · rw [norm_mul]
            exact mul_le_mul ha_le hksEnd_sound (norm_nonneg _) (by positivity)
        have htri :=
          calc ‖evalLaurentOuterC 720 (unbiasTwosOuter 720 pHTwos) s -
                ((Real.exp (-(outerPeriodicShift s) ^ 2 / 2) *
                  kummerHornerTail (outerPeriodicShift s) 60 : ℝ) : ℂ)‖
              = ‖(evalLaurentOuterC 720 (unbiasTwosOuter 720 pHTwos) s -
                  evalLaurentOuterC 720 (unbiasTwosOuter 720 ps.phi0Twos) s *
                    evalLaurentOuterC 720 (unbiasTwosOuter 720 ksEnd.hhTwos) s) +
                 (evalLaurentOuterC 720 (unbiasTwosOuter 720 ps.phi0Twos) s *
                    evalLaurentOuterC 720 (unbiasTwosOuter 720 ksEnd.hhTwos) s -
                  ((Real.exp (-(outerPeriodicShift s) ^ 2 / 2) *
                    kummerHornerTail (outerPeriodicShift s) 60 : ℝ) : ℂ))‖ := by ring_nf
            _ ≤ _ := (norm_add_le _ _).trans (add_le_add hconv_err hprod)
        have hceil : (((ps.errPhi0 : ℝ) / (2 : ℝ) ^ 112) * ((w1HhFinal : ℝ) / (2 : ℝ) ^ 112) +
              (((w1Phi0 : ℝ) + (ps.errPhi0 : ℝ)) / (2 : ℝ) ^ 112) * ((ksEnd.errHh : ℝ) / (2 : ℝ) ^ 112)) +
              (epH : ℝ) / (2 : ℝ) ^ 112 ≤ (errPH : ℝ) / (2 : ℝ) ^ 112 := by
          have hdiv : ((ps.errPhi0 * w1HhFinal + (w1Phi0 + ps.errPhi0) * ksEnd.errHh : ℕ) : ℝ) / (sf : ℝ) ≤
              (((ps.errPhi0 * w1HhFinal + (w1Phi0 + ps.errPhi0) * ksEnd.errHh + sf - 1) / sf : ℕ) : ℝ) := by
            rw [div_le_iff₀ (by positivity : (0 : ℝ) < (sf : ℝ))]
            exact_mod_cast le_div_ceil_mul _ sf (by dsimp only [sf]; decide)
          rw [hsf_eq] at hdiv
          push_cast at hdiv
          dsimp only [errPH]
          push_cast
          calc (((ps.errPhi0 : ℝ) / (2 : ℝ) ^ 112) * ((w1HhFinal : ℝ) / (2 : ℝ) ^ 112) +
                (((w1Phi0 : ℝ) + (ps.errPhi0 : ℝ)) / (2 : ℝ) ^ 112) * ((ksEnd.errHh : ℝ) / (2 : ℝ) ^ 112)) +
                (epH : ℝ) / (2 : ℝ) ^ 112
              = (((ps.errPhi0 : ℝ) * (w1HhFinal : ℝ) + ((w1Phi0 : ℝ) + (ps.errPhi0 : ℝ)) * (ksEnd.errHh : ℝ)) /
                  (2 : ℝ) ^ 112 + (epH : ℝ)) / (2 : ℝ) ^ 112 := by ring
            _ ≤ ((((ps.errPhi0 * w1HhFinal + (w1Phi0 + ps.errPhi0) * ksEnd.errHh + sf - 1) / sf : ℕ) : ℝ) +
                  (epH : ℝ)) / (2 : ℝ) ^ 112 :=
                div_le_div_of_nonneg_right (add_le_add hdiv (le_refl _)) (by positivity)
        linarith only [htri, hceil]
      -- Now `q0Twos` from `dU65 * pHTwos`:
      have hsum_ph : sumAbsTwos256CPS 720 pHTwos (fun g w => (g, w)) = (true, w1PH) := by
        have h := hgKum_ok.2.2.2.1
        have : sumAbsTwos256CPS 720 pHTwos (fun g w => (g, w)) =
            (sumAbsTwos256CPS mpH pHTwos (fun g _ => g), w1PH) := by
          dsimp only [w1PH]; rw [hmpH_eq]; exact sumAbsTwosOuterCPS_pair_split 720 pHTwos
        rw [h] at this; exact this
      rw [sumAbsTwosOuter_sound 720 _ (by decide) (by decide)] at hsum_ph
      obtain ⟨hgPH_tot, hw1PH_tot⟩ := Prod.mk.injEq _ _ _ _ |>.mp hsum_ph
      have hw1PH : ‖evalLaurentOuterC 720 (unbiasTwosOuter 720 pHTwos) s‖ ≤
          (w1PH : ℝ) / (2 : ℝ) ^ 112 := by
        simpa [hw1PH_tot] using sumAbsTwosOuter_norm_le (m := 720) (polyTwos := pHTwos)
          (by decide) (by decide) hgPH_tot s
      have hdu_guard : swarGuardOk (mkSwarSumSpec (2 * 32 + 1) 256 254 11) (unbiasTwosOuter 32 ctx.dU65) = true ∧
          swarSumAbs (mkSwarSumSpec (2 * 32 + 1) 256 254 11) (unbiasTwosOuter 32 ctx.dU65) = ctx.w1DU := by
        change swarGuardOk (mkSwarSumSpec 65 256 254 11)
            ((ctx.dU65 + repLimbMaskStrict 65 256 (1 <<< 254)) &&& ((1 <<< (65 * 256)) - 1)) = true ∧
          swarSumAbs (mkSwarSumSpec 65 256 254 11)
            ((ctx.dU65 + repLimbMaskStrict 65 256 (1 <<< 254)) &&& ((1 <<< (65 * 256)) - 1)) = ctx.w1DU
        rw [hdU65_ctx, hw1DU_ctx]; exact ⟨outerDU_swar_ok.1, outerDU_swar_ok.2.1⟩
      have hw1Q0_prod_lt : ctx.w1DU * w1PH < 2 ^ 254 := by
        have h2 := hprod_q0_in
        rw [Nat.shiftLeft_eq, one_mul] at h2
        exact h2
      have hconvQ0 := convOuterSeed_eval_bound_trunc ctx.dU65 32 pHTwos 720 720
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by
          have hca := ca_bd_of_swar_sum ctx.dU65 32 pHTwos 720 false (by decide) (by decide)
            hdu_guard.1 hgPH_tot (by rw [hdu_guard.2, hw1PH_tot]; exact hw1Q0_prod_lt)
          simpa only [Bool.false_eq_true, ↓reduceIte] using hca)
        (by
          have h := hgKum_ok.2.2.2.2.1
          rw [hmpH_eq] at h
          rw [← convOuterSeedCPS_proj1]; exact h) s
      set errQ0U := (ctx.uQErr * w1PH + (ctx.w1DU + ctx.uQErr) * errPH + sf - 1) / sf + eq0
      have hq0_err : ‖evalLaurentOuterC 720 uQ0All s -
            Complex.I * ((outerPeriodicShift s * (Real.exp (-(outerPeriodicShift s) ^ 2 / 2) *
              kummerHornerTail (outerPeriodicShift s) 60) : ℝ) : ℂ)‖ ≤
            (errQ0U : ℝ) / (2 : ℝ) ^ 112 := by
        have hconv_err : ‖evalLaurentOuterC 720 uQ0All s -
              evalLaurentOuterC 32 (unbiasTwosOuter 32 ctx.dU65) s *
                evalLaurentOuterC 720 (unbiasTwosOuter 720 pHTwos) s‖ ≤ (eq0 : ℝ) / (2 : ℝ) ^ 112 := by
          have ho : q0Twos = (convOuterSeedCPS ctx.dU65 32 pHTwos 720 720 false 1 (fun g o _ e => (g, o, e))).2.1 := by
            have h1 : q0Twos = (convOuterSeedCPS ctx.dU65 32 pHTwos mpH 720 false 1 (fun g o _ e => (g, o, e))).2.1 :=
              convOuterSeedCPS_proj21 ctx.dU65 32 pHTwos mpH 720 false 1
            rwa [hmpH_eq] at h1
          have he : eq0 = (convOuterSeedCPS ctx.dU65 32 pHTwos 720 720 false 1 (fun g o _ e => (g, o, e))).2.2 := by
            have h1 : eq0 = (convOuterSeedCPS ctx.dU65 32 pHTwos mpH 720 false 1 (fun g o _ e => (g, o, e))).2.2 :=
              convOuterSeedCPS_proj222 ctx.dU65 32 pHTwos mpH 720 false 1
            rwa [hmpH_eq] at h1
          have huQ_eq : uQ0All = unbiasTwosOuter 720 q0Twos := by
            dsimp only [uQ0All, unbiasTwosOuter]; rw [hbiasL_ctx, hmaskL_ctx]
          rw [huQ_eq, ho, he]
          exact hconvQ0
        have hdu_unb : unbiasTwosOuter 32 ctx.dU65 =
            (ctx.dU65 + repLimbMaskStrict 65 256 (1 <<< 254)) &&& ((1 <<< (65 * 256)) - 1) := rfl
        rw [hdu_unb] at hconv_err
        have hprod : ‖evalLaurentOuterC 32 ((ctx.dU65 + repLimbMaskStrict 65 256 (1 <<< 254)) &&&
                ((1 <<< (65 * 256)) - 1)) s *
              evalLaurentOuterC 720 (unbiasTwosOuter 720 pHTwos) s -
              Complex.I * ((outerPeriodicShift s * (Real.exp (-(outerPeriodicShift s) ^ 2 / 2) *
                kummerHornerTail (outerPeriodicShift s) 60) : ℝ) : ℂ)‖ ≤
              ((ctx.uQErr : ℝ) / (2 : ℝ) ^ 112) * ((w1PH : ℝ) / (2 : ℝ) ^ 112) +
              (((ctx.w1DU : ℝ) + (ctx.uQErr : ℝ)) / (2 : ℝ) ^ 112) * ((errPH : ℝ) / (2 : ℝ) ^ 112) := by
          set A := evalLaurentOuterC 32 ((ctx.dU65 + repLimbMaskStrict 65 256 (1 <<< 254)) &&&
            ((1 <<< (65 * 256)) - 1)) s
          set B := evalLaurentOuterC 720 (unbiasTwosOuter 720 pHTwos) s
          set a : ℂ := Complex.I * (outerPeriodicShift s : ℂ)
          set b : ℂ := ((Real.exp (-(outerPeriodicShift s) ^ 2 / 2) *
            kummerHornerTail (outerPeriodicShift s) 60 : ℝ) : ℂ)
          have ha_le : ‖a‖ ≤ ((ctx.w1DU : ℝ) + (ctx.uQErr : ℝ)) / (2 : ℝ) ^ 112 := by
            have h1 : ‖a‖ ≤ ‖A‖ + ‖A - a‖ := by simpa using norm_sub_le A (A - a)
            linarith only [h1, hdu.1, hdu.2]
          have hsub : A * B - a * b = (A - a) * B + a * (B - b) := by ring
          have hab_eq : Complex.I * ((outerPeriodicShift s * (Real.exp (-(outerPeriodicShift s) ^ 2 / 2) *
              kummerHornerTail (outerPeriodicShift s) 60) : ℝ) : ℂ) = a * b := by
            dsimp only [a, b]; push_cast; ring
          rw [hab_eq, hsub]
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_mul]
            exact mul_le_mul hdu.1 (by simpa [hmpH_eq] using hw1PH) (norm_nonneg _) (by positivity)
          · rw [norm_mul]
            exact mul_le_mul ha_le hpH_err (norm_nonneg _) (by positivity)
        have htri :=
          calc ‖evalLaurentOuterC 720 uQ0All s -
                Complex.I * ((outerPeriodicShift s * (Real.exp (-(outerPeriodicShift s) ^ 2 / 2) *
                  kummerHornerTail (outerPeriodicShift s) 60) : ℝ) : ℂ)‖
              = ‖(evalLaurentOuterC 720 uQ0All s -
                  evalLaurentOuterC 32 ((ctx.dU65 + repLimbMaskStrict 65 256 (1 <<< 254)) &&&
                    ((1 <<< (65 * 256)) - 1)) s *
                    evalLaurentOuterC 720 (unbiasTwosOuter 720 pHTwos) s) +
                 (evalLaurentOuterC 32 ((ctx.dU65 + repLimbMaskStrict 65 256 (1 <<< 254)) &&&
                    ((1 <<< (65 * 256)) - 1)) s *
                    evalLaurentOuterC 720 (unbiasTwosOuter 720 pHTwos) s -
                  Complex.I * ((outerPeriodicShift s * (Real.exp (-(outerPeriodicShift s) ^ 2 / 2) *
                    kummerHornerTail (outerPeriodicShift s) 60) : ℝ) : ℂ))‖ := by ring_nf
            _ ≤ _ := (norm_add_le _ _).trans (add_le_add hconv_err hprod)
        have hceil : (((ctx.uQErr : ℝ) / (2 : ℝ) ^ 112) * ((w1PH : ℝ) / (2 : ℝ) ^ 112) +
              (((ctx.w1DU : ℝ) + (ctx.uQErr : ℝ)) / (2 : ℝ) ^ 112) * ((errPH : ℝ) / (2 : ℝ) ^ 112)) +
              (eq0 : ℝ) / (2 : ℝ) ^ 112 ≤ (errQ0U : ℝ) / (2 : ℝ) ^ 112 := by
          have hdiv : ((ctx.uQErr * w1PH + (ctx.w1DU + ctx.uQErr) * errPH : ℕ) : ℝ) / (sf : ℝ) ≤
              (((ctx.uQErr * w1PH + (ctx.w1DU + ctx.uQErr) * errPH + sf - 1) / sf : ℕ) : ℝ) := by
            rw [div_le_iff₀ (by rw [hsf_eq]; positivity : (0 : ℝ) < (sf : ℝ))]
            exact_mod_cast le_div_ceil_mul _ sf (by dsimp only [sf]; decide)
          rw [hsf_eq] at hdiv
          push_cast at hdiv
          dsimp only [errQ0U]
          push_cast
          calc (((ctx.uQErr : ℝ) / (2 : ℝ) ^ 112) * ((w1PH : ℝ) / (2 : ℝ) ^ 112) +
                (((ctx.w1DU : ℝ) + (ctx.uQErr : ℝ)) / (2 : ℝ) ^ 112) * ((errPH : ℝ) / (2 : ℝ) ^ 112)) +
                (eq0 : ℝ) / (2 : ℝ) ^ 112
              = (((ctx.uQErr : ℝ) * (w1PH : ℝ) + ((ctx.w1DU : ℝ) + (ctx.uQErr : ℝ)) * (errPH : ℝ)) /
                  (2 : ℝ) ^ 112 + (eq0 : ℝ)) / (2 : ℝ) ^ 112 := by ring
            _ ≤ ((((ctx.uQErr * w1PH + (ctx.w1DU + ctx.uQErr) * errPH + sf - 1) / sf : ℕ) : ℝ) +
                  (eq0 : ℝ)) / (2 : ℝ) ^ 112 :=
                div_le_div_of_nonneg_right (add_le_add hdiv (le_refl _)) (by positivity)
        linarith only [htri, hceil]
      -- Extract imaginary part bound and relate to `uQ0Pos` / `svdTail0` / `outerApproxProfile 0 s`
      set Q0Sin : ℝ := ∑ n ∈ Finset.Icc 1 720,
        (2 * (biasedLimbOuter uQ0All (720 + n) : ℝ) / (2 : ℝ) ^ 112) * Real.sin ((n : ℝ) * (s / 4))
      have hq0_im_err : |Q0Sin - outerPeriodicShift s * (Real.exp (-(outerPeriodicShift s) ^ 2 / 2) *
            kummerHornerTail (outerPeriodicShift s) 60)| ≤ (errQ0U : ℝ) / (2 : ℝ) ^ 112 := by
        have him : (evalLaurentOuterC 720 uQ0All s - Complex.I * ((outerPeriodicShift s *
            (Real.exp (-(outerPeriodicShift s) ^ 2 / 2) *
              kummerHornerTail (outerPeriodicShift s) 60) : ℝ) : ℂ)).im =
            Q0Sin - outerPeriodicShift s * (Real.exp (-(outerPeriodicShift s) ^ 2 / 2) *
              kummerHornerTail (outerPeriodicShift s) 60) := by
          rw [hq0_sym]
          simp only [Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, zero_add]
        rw [← Real.norm_eq_abs, ← him]
        exact (Complex.abs_im_le_norm _).trans hq0_err
      -- `uQ0Pos` has limb `0` = `0` (`natLimb = 2^254`), limb `n` (`1 ≤ n ≤ 720`) = `uQ0All` limb `720 + n`
      set uQ0Pos := (1 <<< 254) + ((uQ0All >>> (721 * 256)) <<< 256)
      set sumQ0Pos := swarSumAbsCPS ctx.spec721 uQ0Pos (fun _ s => s)
      set w1Q0Pos := 2 * sumQ0Pos
      have hsumQ0Pos_eq : sumQ0Pos = ∑ n ∈ Finset.range 721, (biasedLimbOuter uQ0Pos n).natAbs ∧
          (∀ n < 721, biasedLimbOuter uQ0Pos n =
            if n = 0 then 0 else biasedLimbOuter uQ0All (720 + n)) := by
        obtain ⟨_, hsum_eq⟩ := swarSumAbsCPS_strict_sound 721 256 254 10 uQ0Pos (by decide) (by decide)
          (by decide) (by decide) (by decide) (by rw [← hspec721_ctx]; exact hgKum_ok.2.2.2.2.2.1)
        have hsum_eq' : sumQ0Pos = ∑ n ∈ Finset.range 721, (biasedLimbOuter uQ0Pos n).natAbs := by
          dsimp only [sumQ0Pos]
          rw [hspec721_ctx, hsum_eq]
          refine Finset.sum_congr rfl fun j _ => ?_
          unfold biasedLimbOuter; congr 1
        refine ⟨hsum_eq', fun n hn => ?_⟩
        unfold biasedLimbOuter natLimb
        cases n with
        | zero =>
            simp only [↓reduceIte, Nat.zero_mul, pow_zero, Nat.div_one, uQ0Pos]
            rw [Nat.shiftLeft_eq, one_mul, Nat.shiftLeft_eq,
              show (2 ^ 254 + (uQ0All >>> (721 * 256)) * 2 ^ 256) % 2 ^ 256 = 2 ^ 254 by
                rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by decide)]]
            simp
        | succ m =>
            simp only [Nat.succ_ne_zero, ↓reduceIte, uQ0Pos]
            rw [Nat.shiftLeft_eq, one_mul, Nat.shiftLeft_eq,
              show 2 ^ 254 + (uQ0All >>> (721 * 256)) * 2 ^ 256 =
                2 ^ 254 + 2 ^ 256 * (uQ0All / 2 ^ (721 * 256)) by
                rw [Nat.shiftRight_eq_div_pow]; ring,
              show (2 ^ 254 + 2 ^ 256 * (uQ0All / 2 ^ (721 * 256))) / 2 ^ ((m + 1) * 256) =
                (uQ0All / 2 ^ (721 * 256)) / 2 ^ (m * 256) by
                rw [show (m + 1) * 256 = 256 + m * 256 by ring, pow_add,
                  ← Nat.div_div_eq_div_mul,
                  show (2 ^ 254 + 2 ^ 256 * (uQ0All / 2 ^ (721 * 256))) / 2 ^ 256 =
                    uQ0All / 2 ^ (721 * 256) by
                    rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (by decide), zero_add]],
              Nat.div_div_eq_div_mul, ← pow_add,
              show 721 * 256 + m * 256 = (720 + (m + 1)) * 256 by ring]
      have hQ0Sin_le : |Q0Sin| ≤ (w1Q0Pos : ℝ) / (2 : ℝ) ^ 112 := by
        dsimp only [Q0Sin, w1Q0Pos]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have h1 : ∀ n ∈ Finset.Icc 1 720,
            |(2 * (biasedLimbOuter uQ0All (720 + n) : ℝ) / (2 : ℝ) ^ 112) * Real.sin ((n : ℝ) * (s / 4))| ≤
              2 * ((biasedLimbOuter uQ0Pos n).natAbs : ℝ) / (2 : ℝ) ^ 112 := by
          intro n hn
          rw [Finset.mem_Icc] at hn
          rw [abs_mul, abs_div, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 112),
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          have hsin : |Real.sin ((n : ℝ) * (s / 4))| ≤ 1 := Real.abs_sin_le_one _
          have hlimb := hsumQ0Pos_eq.2 n (by omega_safe)
          rw [if_neg (by omega_safe)] at hlimb
          rw [← hlimb, ← Int.cast_abs, Int.abs_eq_natAbs]
          exact mul_le_of_le_one_right (by positivity) hsin
        refine (Finset.sum_le_sum h1).trans ?_
        rw [← Finset.sum_div, ← Finset.mul_sum]
        have hsub : Finset.Icc 1 720 ⊆ Finset.range 721 := by
          intro n hn; rw [Finset.mem_Icc] at hn; rw [Finset.mem_range]; omega_safe
        have hsum_le : (∑ n ∈ Finset.Icc 1 720, ((biasedLimbOuter uQ0Pos n).natAbs : ℝ)) ≤
            (sumQ0Pos : ℝ) := by
          rw [hsumQ0Pos_eq.1, Nat.cast_sum]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        rw [Nat.cast_mul, Nat.cast_ofNat]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_le (by norm_num)) (by positivity)
      -- `svdTail0` bound between `(sc0Lo / 2^64) * Q0Sin` and `outerApproxProfile 0 s`
      set q0PosTwos := (uQ0Pos + ctx.mod721 - ctx.bias721) &&& ctx.mask721
      set scaledQ0 := (q0PosTwos * (2 * sc0Lo)) &&& ctx.mask721
      set g0Scaled := dotRow80ToScaled721CPS ctx.mod721 ctx.mask721 ctx.rep633_80_1 ctx.rep633_256_190
        ctx.exp80To256 (uePackedRows36.headD 0) ctx.veRows80 (fun _ r => r)
      set diff0 := (scaledQ0 + (ctx.mod721 - g0Scaled)) &&& ctx.mask721
      set uDiff0 := (diff0 + ctx.bias721) &&& ctx.mask721
      set svdTail0 := swarSumAbsCPS ctx.spec721 uDiff0 (fun _ s => s)
      have hsv_ok : sumQ0Pos < 1 <<< 120 ∧ sc0Lo < 1 <<< 65 := by
        have hsum_sym : sumQ0Pos < 1 <<< 120 := by
          have hbiasL_def := hbiasL_ctx
          have hmaskL_def := hmaskL_ctx
          have hspec_def := hspec721_ctx
          dsimp only [sumQ0Pos, uQ0Pos, uQ0All]
          rw [hq0_val, hbiasL_def, hmaskL_def, hspec_def]
          have haux := outerSeedQ0SymAux_ok
          unfold checkOuterSeedQ0SymAux at haux
          exact decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp haux).2
        have hsc_lt : sc0Lo < 1 <<< 65 := hbr0.2.2.1
        exact ⟨hsum_sym, hsc_lt⟩
      have hsvd_diff : |(sc0Lo : ℝ) / (2 : ℝ) ^ 64 * Q0Sin - outerApproxProfile 0 s| ≤
          (svdTail0 : ℝ) / (2 : ℝ) ^ 176 := by
        -- Limb-by-limb congruence mod `2^(721*256)` for `uDiff0`!
        obtain ⟨_, hsvd_sum⟩ := swarSumAbsCPS_strict_sound 721 256 254 10 uDiff0 (by decide) (by decide)
          (by decide) (by decide) (by decide) (by rw [← hspec721_ctx]; exact hgKum_ok.2.2.2.2.2.2)
        -- `uQ0Pos < 2^(721*256)`
        have huQ0Pos_lt : uQ0Pos < 2 ^ (721 * 256) := by
          dsimp only [uQ0Pos]
          have h1 : uQ0All >>> (721 * 256) < 2 ^ (720 * 256) := by
            rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by positivity)]
            exact lt_of_lt_of_le huQ0All_lt (by rw [← pow_add])
          rw [Nat.shiftLeft_eq, one_mul, Nat.shiftLeft_eq]
          calc 2 ^ 254 + (uQ0All >>> (721 * 256)) * 2 ^ 256
              < 2 ^ 256 + (2 ^ (720 * 256) - 1) * 2 ^ 256 := by
                have hle1 := Nat.le_sub_one_of_lt h1
                have hmul1 : (uQ0All >>> (721 * 256)) * 2 ^ 256 ≤ (2 ^ (720 * 256) - 1) * 2 ^ 256 :=
                  Nat.mul_le_mul_right _ hle1
                have hlt254 : (2 ^ 254 : ℕ) < 2 ^ 256 := by decide
                exact Nat.add_lt_add_of_lt_of_le hlt254 hmul1
            _ = 2 ^ (721 * 256) := by
                rw [Nat.sub_mul, one_mul, ← pow_add, show 720 * 256 + 256 = 721 * 256 by ring]
                exact Nat.add_sub_of_le (Nat.pow_le_pow_right (by decide) (by decide))
        have huQ0Pos_eq : (uQ0Pos : ℤ) =
            ∑ n ∈ Finset.range 721, (natLimb 256 uQ0Pos n : ℤ) * ((2 ^ 256 : ℕ) : ℤ) ^ n := by
          exact_mod_cast nat_eq_sum_natLimb 256 721 uQ0Pos huQ0Pos_lt
        have hrep_gen : ∀ (L : ℕ), L < 65536 → repLimbMaskStrict L 256 (1 <<< 254) =
            ∑ n ∈ Finset.range L, (2 ^ 254) * (2 ^ 256) ^ n := fun L hL => by
          simpa [Nat.shiftLeft_eq, one_mul] using repLimbMaskStrict_eq_sum L 256 (1 <<< 254) hL
            (by rw [Nat.shiftLeft_eq, one_mul]; decide)
        have hbias721_eq : ctx.bias721 = ∑ n ∈ Finset.range 721, (2 ^ 254) * (2 ^ 256) ^ n := by
          rw [hbias721_ctx]; exact hrep_gen 721 (by decide)
        have hbias721_lt : ctx.bias721 < 2 ^ (721 * 256) := by
          rw [hbias721_eq]
          exact sum_lt_pow_mul 256 721 _ (fun _ _ => by decide)
        have hmod721_eq : ctx.mod721 = 2 ^ (721 * 256) := by
          rw [hmod721_ctx, Nat.shiftLeft_eq, one_mul]
        have hmask721_eq : ctx.mask721 = 2 ^ (721 * 256) - 1 := by
          rw [hmask721_ctx, Nat.shiftLeft_eq, one_mul]
        have hq0Pos_dvd : ((2 ^ (721 * 256) : ℕ) : ℤ) ∣
            ((q0PosTwos : ℤ) - ∑ n ∈ Finset.range 721,
              biasedLimbOuter uQ0Pos n * ((2 ^ 256 : ℕ) : ℤ) ^ n) := by
          have hsub : q0PosTwos = (uQ0Pos + 2 ^ (721 * 256) - ctx.bias721) % 2 ^ (721 * 256) := by
            dsimp only [q0PosTwos]; rw [hmod721_eq, hmask721_eq, nat_and_two_pow_sub_one]
          rw [hsub, Int.natCast_emod]
          have h1 : ((uQ0Pos + 2 ^ (721 * 256) - ctx.bias721 : ℕ) : ℤ) =
              (uQ0Pos : ℤ) + ((2 ^ (721 * 256) : ℕ) : ℤ) - (ctx.bias721 : ℤ) := by
            rw [Nat.cast_sub (le_trans (le_of_lt hbias721_lt) (Nat.le_add_left _ _)), Nat.cast_add]
          rw [h1]
          have h2 : (uQ0Pos : ℤ) - (ctx.bias721 : ℤ) =
              ∑ n ∈ Finset.range 721, biasedLimbOuter uQ0Pos n * ((2 ^ 256 : ℕ) : ℤ) ^ n := by
            rw [huQ0Pos_eq, hbias721_eq, Nat.cast_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun n _ => ?_
            dsimp only [biasedLimbOuter]; push_cast; ring
          rw [← h2]
          refine int_dvd_sub_of_emod_eq ?_
          rw [show (uQ0Pos : ℤ) + ((2 ^ (721 * 256) : ℕ) : ℤ) - (ctx.bias721 : ℤ) =
              ((uQ0Pos : ℤ) - (ctx.bias721 : ℤ)) + ((2 ^ (721 * 256) : ℕ) : ℤ) by ring,
            Int.add_emod_right, Int.emod_emod]
        -- Define target signed limbs `dLimb n` of `uDiff0`
        set gCoeff : ℕ → ℤ := fun n =>
          if n < 633 then (∑ q ∈ Finset.range 104,
            packed36Coeff (uePackedRows36.headD 0) q *
              packed36Coeff (vePackedCols36.getD n 0) q) * (2 ^ 112 : ℤ)
          else 0
        set dLimb : ℕ → ℤ := fun n => (2 * (sc0Lo : ℤ)) * biasedLimbOuter uQ0Pos n - gCoeff n
        have hg0_dvd : ((2 ^ (721 * 256) : ℕ) : ℤ) ∣
            ((g0Scaled : ℤ) - ∑ n ∈ Finset.range 721, gCoeff n * ((2 ^ 256 : ℕ) : ℤ) ^ n) := by
          have hg0_unb : ((2 ^ (721 * 256) : ℕ) : ℤ) ∣
              (((g0Scaled + ctx.bias721) &&& ctx.mask721 : ℤ) - (g0Scaled : ℤ) - (ctx.bias721 : ℤ)) := by
            have hlt : (g0Scaled + ctx.bias721) &&& ctx.mask721 < 2 ^ (721 * 256) := by
              rw [hmask721_eq, nat_and_two_pow_sub_one]; exact Nat.mod_lt _ (by positivity)
            have hmod : ((g0Scaled + ctx.bias721) &&& ctx.mask721) =
                (g0Scaled + ctx.bias721) % 2 ^ (721 * 256) := by
              rw [hmask721_eq, nat_and_two_pow_sub_one]
            rw [hmod, Int.natCast_emod, sub_sub, ← Nat.cast_add]
            exact int_dvd_sub_of_emod_eq (Int.emod_emod _ _)
          have hg0_sum : (((g0Scaled + ctx.bias721) &&& ctx.mask721 : ℕ) : ℤ) - (ctx.bias721 : ℤ) =
              ∑ n ∈ Finset.range 721, gCoeff n * ((2 ^ 256 : ℕ) : ℤ) ^ n := by
            have hlt : (g0Scaled + ctx.bias721) &&& ctx.mask721 < 2 ^ (721 * 256) := by
              rw [hmask721_eq, nat_and_two_pow_sub_one]; exact Nat.mod_lt _ (by positivity)
            have h1 : (((g0Scaled + ctx.bias721) &&& ctx.mask721 : ℕ) : ℤ) =
                ∑ n ∈ Finset.range 721,
                  (natLimb 256 ((g0Scaled + ctx.bias721) &&& ctx.mask721) n : ℤ) * ((2 ^ 256 : ℕ) : ℤ) ^ n := by
              exact_mod_cast nat_eq_sum_natLimb 256 721 _ hlt
            conv_lhs => rhs; rw [hbias721_eq]
            rw [h1, Nat.cast_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun n hn => ?_
            rw [Finset.mem_range] at hn
            have hc := hdot_coeff_in n hn
            dsimp only [biasedLimbOuter, gCoeff] at hc ⊢
            push_cast at hc ⊢
            linear_combination ((2 ^ 256 : ℕ) : ℤ) ^ n * hc
          have hsub_eq : (g0Scaled : ℤ) - ∑ n ∈ Finset.range 721, gCoeff n * ((2 ^ 256 : ℕ) : ℤ) ^ n =
              -((((g0Scaled + ctx.bias721) &&& ctx.mask721 : ℕ) : ℤ) - (g0Scaled : ℤ) - (ctx.bias721 : ℤ)) := by
            rw [← hg0_sum]; ring
          rw [hsub_eq]
          exact dvd_neg.mpr hg0_unb
        have hd_bound : ∀ n < 721, |dLimb n| < (2 ^ 254 : ℤ) := by
          intro n hn
          have hq_le : |biasedLimbOuter uQ0Pos n| ≤ (sumQ0Pos : ℤ) := by
            rw [hsumQ0Pos_eq.1, Nat.cast_sum]
            have h1 : (biasedLimbOuter uQ0Pos n).natAbs ≤
                ∑ j ∈ Finset.range 721, (biasedLimbOuter uQ0Pos j).natAbs :=
              Finset.single_le_sum (f := fun j => (biasedLimbOuter uQ0Pos j).natAbs)
                (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hn)
            rw [Int.abs_eq_natAbs]; exact_mod_cast h1
          have hg_le : |gCoeff n| ≤ 104 * (2 ^ 35 * 2 ^ 35) * 2 ^ 112 := by
            dsimp only [gCoeff]
            split_ifs
            · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2 ^ 112)]
              exact mul_le_mul_of_nonneg_right
                (abs_dot104_packed36Coeff_le (uePackedRows36.headD 0) (vePackedCols36.getD n 0))
                (by norm_num)
            · norm_num
          have h1 : |2 * (sc0Lo : ℤ) * biasedLimbOuter uQ0Pos n| ≤ 2 * (2 ^ 65 : ℤ) * (2 ^ 120 : ℤ) := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2),
                abs_of_nonneg (Nat.cast_nonneg sc0Lo)]
            have hs1 : (sumQ0Pos : ℤ) < 2 ^ 120 := by
              have := hsv_ok.1; rw [Nat.shiftLeft_eq, one_mul] at this; exact_mod_cast this
            have hs2 : (sc0Lo : ℤ) < 2 ^ 65 := by
              have := hsv_ok.2; rw [Nat.shiftLeft_eq, one_mul] at this; exact_mod_cast this
            exact mul_le_mul (mul_le_mul_of_nonneg_left hs2.le (by norm_num))
              (hq_le.trans hs1.le) (abs_nonneg _) (by norm_num)
          have h2 := abs_sub (2 * (sc0Lo : ℤ) * biasedLimbOuter uQ0Pos n) (gCoeff n)
          dsimp only [dLimb]
          have hnum_bd : (2 * (2 ^ 65 : ℤ) * 2 ^ 120 + 104 * (2 ^ 35 * 2 ^ 35) * 2 ^ 112 : ℤ) < 2 ^ 254 := by
            norm_num
          linarith only [h1, hg_le, h2, hnum_bd]
        -- Hence `uDiff0` has exact limbs `dLimb n + 2^254`
        have huDiff0_limbs : ∀ n < 721, biasedLimbOuter uDiff0 n = dLimb n := by
          have huDiff0_lt : uDiff0 < 2 ^ (721 * 256) := by
            dsimp only [uDiff0]; rw [hmask721_eq, nat_and_two_pow_sub_one]
            exact Nat.mod_lt _ (pow_pos (by decide : 0 < 2) _)
          have huDiff0_mod : ((uDiff0 : ℤ)) ≡
              (∑ n ∈ Finset.range 721, dLimb n * ((2 ^ 256 : ℕ) : ℤ) ^ n) + (ctx.bias721 : ℤ)
              [ZMOD ((2 ^ (721 * 256) : ℕ) : ℤ)] := by
            have hu_eq : (uDiff0 : ℤ) ≡
                ((scaledQ0 : ℤ) + (ctx.mod721 : ℤ) - (g0Scaled : ℤ) + (ctx.bias721 : ℤ))
                [ZMOD ((2 ^ (721 * 256) : ℕ) : ℤ)] := by
              have h1 : uDiff0 = ((scaledQ0 + (ctx.mod721 - g0Scaled)) % 2 ^ (721 * 256) + ctx.bias721) % 2 ^ (721 * 256) := by
                dsimp only [uDiff0, diff0]; rw [hmask721_eq, nat_and_two_pow_sub_one, nat_and_two_pow_sub_one]
              have hg_lt : g0Scaled ≤ ctx.mod721 := by
                rw [hmod721_eq]
                exact le_of_lt hg0_lt_in
              rw [h1, Int.natCast_emod, Nat.cast_add, Int.natCast_emod, Nat.cast_add, Nat.cast_sub hg_lt]
              exact Int.ModEq.trans (Int.mod_modEq _ _)
                ((Int.ModEq.add_right _ (Int.mod_modEq _ _)).trans (int_modEq_of_eq (by ring)))
            have hsc_mod : (scaledQ0 : ℤ) ≡
                (2 * (sc0Lo : ℤ)) * ∑ n ∈ Finset.range 721,
                  biasedLimbOuter uQ0Pos n * ((2 ^ 256 : ℕ) : ℤ) ^ n
                [ZMOD ((2 ^ (721 * 256) : ℕ) : ℤ)] := by
              have h1 : scaledQ0 = (q0PosTwos * (2 * sc0Lo)) % 2 ^ (721 * 256) := by
                dsimp only [scaledQ0]; rw [hmask721_eq, nat_and_two_pow_sub_one]
              rw [h1, Int.natCast_emod]
              refine Int.ModEq.trans (Int.mod_modEq _ _) ?_
              rw [Nat.cast_mul, mul_comm _ ((2 * sc0Lo : ℕ) : ℤ), Nat.cast_mul, Nat.cast_ofNat]
              exact Int.ModEq.mul_left _ (Int.modEq_iff_dvd.mpr hq0Pos_dvd).symm
            have hg_mod : (g0Scaled : ℤ) ≡
                ∑ n ∈ Finset.range 721, gCoeff n * ((2 ^ 256 : ℕ) : ℤ) ^ n
                [ZMOD ((2 ^ (721 * 256) : ℕ) : ℤ)] :=
              (Int.modEq_iff_dvd.mpr hg0_dvd).symm
            have hmod_zero : ((ctx.mod721 : ℤ)) ≡ 0 [ZMOD ((2 ^ (721 * 256) : ℕ) : ℤ)] := by
              rw [hmod721_eq]; exact Int.modEq_zero_iff_dvd.mpr dvd_rfl
            have h0 : (scaledQ0 : ℤ) + (ctx.mod721 : ℤ) - (g0Scaled : ℤ) + (ctx.bias721 : ℤ) ≡
                ((2 * (sc0Lo : ℤ)) * ∑ n ∈ Finset.range 721,
                  biasedLimbOuter uQ0Pos n * ((2 ^ 256 : ℕ) : ℤ) ^ n) -
                (∑ n ∈ Finset.range 721, gCoeff n * ((2 ^ 256 : ℕ) : ℤ) ^ n) + (ctx.bias721 : ℤ)
                [ZMOD ((2 ^ (721 * 256) : ℕ) : ℤ)] := by
              have htmp := ((hsc_mod.add hmod_zero).sub hg_mod).add_right (ctx.bias721 : ℤ)
              rwa [add_zero] at htmp
            refine hu_eq.trans (h0.trans ?_)
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine int_modEq_of_eq ?_
            congr 1; refine Finset.sum_congr rfl fun n _ => ?_; dsimp only [dLimb]; ring
          exact limbs_of_zmod_sum dLimb hbias721_eq huDiff0_lt hd_bound huDiff0_mod
        -- Now compute `(sc0Lo / 2^64) * Q0Sin - outerApproxProfile 0 s`
        have houter0 : outerApproxProfile 0 s =
            ∑ n ∈ Finset.Icc 1 632, outerEvenMatrix 0 n * Real.sin ((n : ℝ) * (s / 4)) := by
          unfold outerApproxProfile evalSin8Pi
          simp
        have hgCoeff_eq : ∀ n < 633, (gCoeff n : ℝ) / (2 : ℝ) ^ 176 = outerEvenMatrix 0 n := by
          intro n hn
          dsimp only [gCoeff, outerEvenMatrix, outerUeCoeff, outerVeCoeff]
          rw [if_pos hn]
          have hhead : uePackedRows36.getD 0 0 = uePackedRows36.headD 0 := by cases uePackedRows36 <;> rfl
          rw [hhead]
          push_cast
          rw [Finset.sum_mul, Finset.sum_div]
          refine Finset.sum_congr rfl fun q _ => ?_
          have h176 : (2 : ℝ) ^ 176 = (2 : ℝ) ^ 32 * (2 : ℝ) ^ 32 * (2 : ℝ) ^ 112 := by norm_num
          rw [h176]; ring
        have hdiff_sum : (sc0Lo : ℝ) / (2 : ℝ) ^ 64 * Q0Sin - outerApproxProfile 0 s =
            ∑ n ∈ Finset.Icc 1 720, ((dLimb n : ℝ) / (2 : ℝ) ^ 176) * Real.sin ((n : ℝ) * (s / 4)) := by
          rw [houter0]
          have hsplit : Finset.Icc 1 720 = Finset.Icc 1 632 ∪ Finset.Icc 633 720 := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega_safe
          have hdisj : Disjoint (Finset.Icc 1 632) (Finset.Icc 633 720) := by
            rw [Finset.disjoint_left]; intro x h1 h2; rw [Finset.mem_Icc] at h1 h2; omega_safe
          rw [hsplit, Finset.sum_union hdisj]
          dsimp only [Q0Sin]
          rw [Finset.mul_sum, hsplit, Finset.sum_union hdisj]
          have h1 : ∀ n ∈ Finset.Icc 1 632,
              (sc0Lo : ℝ) / (2 : ℝ) ^ 64 * ((2 * (biasedLimbOuter uQ0All (720 + n) : ℝ) / (2 : ℝ) ^ 112) *
                Real.sin ((n : ℝ) * (s / 4))) - outerEvenMatrix 0 n * Real.sin ((n : ℝ) * (s / 4)) =
              ((dLimb n : ℝ) / (2 : ℝ) ^ 176) * Real.sin ((n : ℝ) * (s / 4)) := by
            intro n hn; rw [Finset.mem_Icc] at hn
            have hlimb := hsumQ0Pos_eq.2 n (by omega_safe)
            rw [if_neg (by omega_safe)] at hlimb
            rw [← hlimb, ← hgCoeff_eq n (by omega_safe)]
            dsimp only [dLimb]; push_cast
            have h176 : (2 : ℝ) ^ 176 = (2 : ℝ) ^ 64 * (2 : ℝ) ^ 112 := by norm_num
            rw [h176]; ring
          have h2 : ∀ n ∈ Finset.Icc 633 720,
              (sc0Lo : ℝ) / (2 : ℝ) ^ 64 * ((2 * (biasedLimbOuter uQ0All (720 + n) : ℝ) / (2 : ℝ) ^ 112) *
                Real.sin ((n : ℝ) * (s / 4))) =
              ((dLimb n : ℝ) / (2 : ℝ) ^ 176) * Real.sin ((n : ℝ) * (s / 4)) := by
            intro n hn; rw [Finset.mem_Icc] at hn
            have hlimb := hsumQ0Pos_eq.2 n (by omega_safe)
            rw [if_neg (by omega_safe)] at hlimb
            rw [← hlimb]
            dsimp only [dLimb, gCoeff]; rw [if_neg (by omega_safe)]; push_cast
            have h176 : (2 : ℝ) ^ 176 = (2 : ℝ) ^ 64 * (2 : ℝ) ^ 112 := by norm_num
            rw [h176]; ring
          have heq1 : (∑ n ∈ Finset.Icc 1 632,
              (sc0Lo : ℝ) / (2 : ℝ) ^ 64 * ((2 * (biasedLimbOuter uQ0All (720 + n) : ℝ) / (2 : ℝ) ^ 112) *
                Real.sin ((n : ℝ) * (s / 4)))) -
              ∑ n ∈ Finset.Icc 1 632, outerEvenMatrix 0 n * Real.sin ((n : ℝ) * (s / 4)) =
              ∑ n ∈ Finset.Icc 1 632, ((dLimb n : ℝ) / (2 : ℝ) ^ 176) * Real.sin ((n : ℝ) * (s / 4)) := by
            rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl h1
          have heq2 : ∑ n ∈ Finset.Icc 633 720,
              (sc0Lo : ℝ) / (2 : ℝ) ^ 64 * ((2 * (biasedLimbOuter uQ0All (720 + n) : ℝ) / (2 : ℝ) ^ 112) *
                Real.sin ((n : ℝ) * (s / 4))) =
              ∑ n ∈ Finset.Icc 633 720, ((dLimb n : ℝ) / (2 : ℝ) ^ 176) * Real.sin ((n : ℝ) * (s / 4)) :=
            Finset.sum_congr rfl h2
          linarith only [heq1, heq2]
        rw [hdiff_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hterm : ∀ n ∈ Finset.Icc 1 720,
            |((dLimb n : ℝ) / (2 : ℝ) ^ 176) * Real.sin ((n : ℝ) * (s / 4))| ≤
              ((biasedLimbOuter uDiff0 n).natAbs : ℝ) / (2 : ℝ) ^ 176 := by
          intro n hn; rw [Finset.mem_Icc] at hn
          rw [abs_mul, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 176)]
          rw [huDiff0_limbs n (by omega_safe), ← Int.cast_abs, Int.abs_eq_natAbs]
          exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
        refine (Finset.sum_le_sum hterm).trans ?_
        rw [← Finset.sum_div]
        have hsub : Finset.Icc 1 720 ⊆ Finset.range 721 := by
          intro n hn; rw [Finset.mem_Icc] at hn; rw [Finset.mem_range]; omega_safe
        have hsvd_eq' : svdTail0 = ∑ n ∈ Finset.range 721, (biasedLimbOuter uDiff0 n).natAbs := by
          dsimp only [svdTail0]
          rw [hspec721_ctx, hsvd_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          unfold biasedLimbOuter; congr 1
        have hsum_le : (∑ n ∈ Finset.Icc 1 720, ((biasedLimbOuter uDiff0 n).natAbs : ℝ)) ≤
            (svdTail0 : ℝ) := by
          rw [hsvd_eq', Nat.cast_sum]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        exact div_le_div_of_nonneg_right hsum_le (by positivity)
      -- Assemble `|kummerErfApprox 60 u - outerApproxProfile 0 s|`
      have hsc_diff : |√(2 / π) - (sc0Lo : ℝ) / (2 : ℝ) ^ 64| ≤ ((sc0Hi - sc0Lo : ℕ) : ℝ) / (2 : ℝ) ^ 64 := by
        have hle : sc0Lo ≤ sc0Hi := hbr0.2.2.2
        rw [Nat.cast_sub hle, abs_of_nonneg (by linarith only [hsc_lo])]
        linarith only [hsc_lo, hsc_hi]
      have hmain_tri : |kummerErfApprox 60 (outerPeriodicShift s) - outerApproxProfile 0 s| ≤
          √(2 / π) * ((errQ0U : ℝ) / (2 : ℝ) ^ 112) +
            (((sc0Hi - sc0Lo : ℕ) : ℝ) / (2 : ℝ) ^ 64) * ((w1Q0Pos : ℝ) / (2 : ℝ) ^ 112) +
            (svdTail0 : ℝ) / (2 : ℝ) ^ 176 := by
        rw [hkummer_eq]
        set u := outerPeriodicShift s
        set target := Real.exp (-u ^ 2 / 2) * (u * kummerHornerTail u 60)
        have hdecomp : √(2 / π) * target - outerApproxProfile 0 s =
            √(2 / π) * (target - Q0Sin) +
            (√(2 / π) - (sc0Lo : ℝ) / (2 : ℝ) ^ 64) * Q0Sin +
            ((sc0Lo : ℝ) / (2 : ℝ) ^ 64 * Q0Sin - outerApproxProfile 0 s) := by ring
        rw [hdecomp]
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) hsvd_diff)
        · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          have hcomm : target - Q0Sin = -(Q0Sin - u * (Real.exp (-u ^ 2 / 2) * kummerHornerTail u 60)) := by
            dsimp only [target]; ring
          rw [hcomm, abs_neg]
          exact mul_le_mul_of_nonneg_left hq0_im_err (Real.sqrt_nonneg _)
        · rw [abs_mul]
          exact mul_le_mul hsc_diff hQ0Sin_le (abs_nonneg _) (by positivity)
      have hstep1 : √(2 / π) * ((errQ0U : ℝ) / (2 : ℝ) ^ 112) ≤
          ((sc0Hi : ℝ) / (2 : ℝ) ^ 64) * ((errQ0U : ℝ) / (2 : ℝ) ^ 112) :=
        mul_le_mul_of_nonneg_right hsc_hi (by positivity)
      have herr0_eq : outerCheckpointState0.sumSq64.sqrt =
          ((errQ0U * sc0Hi + w1Q0Pos * (sc0Hi - sc0Lo) + svdTail0 + sf - 1) >>> 112) + 20000 := by
        have h1 : outerCheckpointState0.sumSq64 =
            (((errQ0U * sc0Hi + w1Q0Pos * (sc0Hi - sc0Lo) + svdTail0 + sf - 1) >>> 112) + 20000) *
            (((errQ0U * sc0Hi + w1Q0Pos * (sc0Hi - sc0Lo) + svdTail0 + sf - 1) >>> 112) + 20000) := by
          have hsq_gen := finalizeOuterSeedFromKummerGen_sumSq64 720 32 ctx ps ksEnd
          dsimp (config := { proj := false, iota := false }) only at hsq_gen
          rw [hsc0Pair_def, hsc0Lo_def, hsc0Hi_def] at hsq_gen
          rw [← hst0_g, finalizeOuterSeedFromKummer_eq_gen]
          exact hsq_gen
        rw [h1, Nat.sqrt_eq]
      rw [herr0_eq]
      have hdiv_le : ((errQ0U * sc0Hi + w1Q0Pos * (sc0Hi - sc0Lo) + svdTail0 : ℕ) : ℝ) / (2 : ℝ) ^ 176 ≤
          ((((errQ0U * sc0Hi + w1Q0Pos * (sc0Hi - sc0Lo) + svdTail0 + sf - 1) >>> 112) + 20000 : ℕ) : ℝ) /
            (2 : ℝ) ^ 64 := by
        dsimp only [sf]
        exact nat_div_176_le_shr112_add (errQ0U * sc0Hi + w1Q0Pos * (sc0Hi - sc0Lo) + svdTail0)
      calc |kummerErfApprox 60 (outerPeriodicShift s) - outerApproxProfile 0 s|
          ≤ ((sc0Hi : ℝ) / (2 : ℝ) ^ 64) * ((errQ0U : ℝ) / (2 : ℝ) ^ 112) +
              (((sc0Hi - sc0Lo : ℕ) : ℝ) / (2 : ℝ) ^ 64) * ((w1Q0Pos : ℝ) / (2 : ℝ) ^ 112) +
              (svdTail0 : ℝ) / (2 : ℝ) ^ 176 := by linarith only [hmain_tri, hstep1]
        _ = ((errQ0U * sc0Hi + w1Q0Pos * (sc0Hi - sc0Lo) + svdTail0 : ℕ) : ℝ) / (2 : ℝ) ^ 176 :=
            nat_linear_div_176_eq errQ0U sc0Hi w1Q0Pos (sc0Hi - sc0Lo) svdTail0
        _ ≤ _ := hdiv_le
    exact h0_bound

lemma finalizeOuterSeedFromKummer_sound (s : ℝ) :
    let st0 := outerCheckpointState0
    st0.guardOk = true ∧
    ‖evalLaurentOuterC 720 (unbiasTwosOuter 720 st0.currL) s -
      (Real.exp (-(outerPeriodicShift s) ^ 2 / 2) * normHermite 0 (outerPeriodicShift s) : ℂ)‖ ≤
      (st0.dCurr : ℝ) / (2 : ℝ) ^ 112 ∧
    |condHermiteProfile 0 (outerPeriodicShift s) - outerApproxProfile 0 s| ≤
      (st0.sumSq64.sqrt : ℝ) / (2 : ℝ) ^ 64 +
        (543 / 100 : ℝ) ^ 122 / (oddDoubleFac 60 : ℝ) := by
  have hst0_eq : finalizeOuterSeedFromKummer mkOuterRecContext outerSeedPhiCheckpoint
      (runOuterKummerChunk outerSeedPhiCheckpoint.u2Twos outerSeedPhiCheckpoint.mu2
        outerSeedPhiCheckpoint.errU2 outerSeedPhiCheckpoint.w1U2 0 30
        outerSeedKummerMidCheckpoint) = outerCheckpointState0 := by
    have h := outerSeedState_ok
    unfold checkOuterSeedState at h
    rw [withStrictOuterRecContext_eq] at h
    exact beq_iff_eq.mp h
  have hguard : outerCheckpointState0.guardOk = true := rfl
  set ctx := mkOuterRecContext
  set ps := outerSeedPhiCheckpoint
  set ksEnd := runOuterKummerChunk ps.u2Twos ps.mu2 ps.errU2 ps.w1U2 0 30 outerSeedKummerMidCheckpoint
  have hst0_g : finalizeOuterSeedFromKummer ctx ps ksEnd = outerCheckpointState0 := hst0_eq
  set sf : ℕ := 1 <<< 112
  have hsf_eq : (sf : ℝ) = (2 : ℝ) ^ 112 := by norm_num [sf, Nat.shiftLeft_eq]
  have hps_eq : computeOuterSeedPhi mkOuterRecContext = ps := by
    have h := outerSeedPhi_ok
    unfold checkOuterSeedPhi at h
    rw [withStrictOuterRecContext_eq] at h
    exact beq_iff_eq.mp h
  have hps_sound := computeOuterSeedPhi_sound s
  dsimp only at hps_sound
  rw [hps_eq] at hps_sound
  have hcurr_eq : outerCheckpointState0.currL = ps.phi0Twos := by
    rw [← hst0_g, finalizeOuterSeedFromKummer_eq_gen, finalizeOuterSeedFromKummerGen_currL]
  have hdCurr_eq : outerCheckpointState0.dCurr = ps.errPhi0 := by
    rw [← hst0_g, finalizeOuterSeedFromKummer_eq_gen, finalizeOuterSeedFromKummerGen_dCurr]
  refine ⟨hguard, ?_, ?_⟩
  · rw [hcurr_eq, hdCurr_eq]
    simpa [normHermite, realHermite_zero] using hps_sound.2.1
  · -- Bound `|kummerErfApprox 60 u - outerApproxProfile 0 s| ≤ err0_64 / 2^64`
    -- and combine with `abs_condHermiteProfile_zero_sub_kummerErfApprox_le 60 u`!
    set ks0 : OuterSeedKummerState := { hhTwos := sf, mHh := 0, errHh := 0, guardOk := ps.guardOk }
    have hchk_parts :
        outerSeedKummerCheck sf ps 30 0 outerSeedKummerMidCheckpoint
          (outerSeedKummerCheck sf ps 30 30 ks0 true) = true ∧
        checkRows36MatchCols vePackedRows36 vePackedCols36 = true ∧
        (sumAbsTwos256CPS 720 ps.phi0Twos (fun _ w => w)) *
          (sumAbsTwos256CPS 720 ksEnd.hhTwos (fun _ w => w)) < (1 <<< 254) ∧
        ctx.w1DU *
          (sumAbsTwos256CPS
            (convOuterSeedCPS ps.phi0Twos 720 ksEnd.hhTwos 720 720 false 1 (fun g r m e => (g, r, m, e))).2.2.1
            (convOuterSeedCPS ps.phi0Twos 720 ksEnd.hhTwos 720 720 false 1 (fun g r m e => (g, r, m, e))).2.1
            (fun _ w => w)) < (1 <<< 254) := by
      have hmid : outerSeedKummerCheck sf ps 30 30 ks0 true = true := by
        dsimp (config := { proj := false }) only [sf, ps, ks0]
        rw [show (30 : ℕ) = 15 + 15 from rfl, outerSeedKummerCheck_add outerSeedPhiCheckpoint 15 15 30]
        simp only [show 30 + 15 = 45 from rfl, beq_iff_eq.mp outerKummerQ1_eq, outerKummerQ1_chk, outerKummerQ2_chk]
      have hend : outerSeedKummerCheck sf ps 30 0 outerSeedKummerMidCheckpoint true = true := by
        dsimp (config := { proj := false }) only [sf, ps]
        rw [show (30 : ℕ) = 15 + 15 from rfl, outerSeedKummerCheck_add outerSeedPhiCheckpoint 15 15 0]
        simp only [Nat.zero_add, beq_iff_eq.mp outerKummerQ3_eq, outerKummerQ3_chk, outerKummerQ4_chk]
      have htail_gen : checkOuterSeedTailFastGen 720 = true := by
        rw [← checkOuterSeedTailFast_eq_gen]; exact outerSeedTailFast_ok
      obtain ⟨hp1, hp2⟩ := checkOuterSeedTailFastGen_prods 720 htail_gen
      have hke_d : ksEnd = outerSeedKummerEnd := by
        dsimp (config := { proj := false }) only [ksEnd, ps]; exact outerKummerEnd_eq
      have hph_d : convOuterSeedCPS ps.phi0Twos 720 ksEnd.hhTwos 720 720 false 1
          (fun g r m e => (g, r, m, e)) =
          (true, outerSeedPHTwos, outerSeedMPHPair.1, outerSeedMPHPair.2) := by
        have hps_d : ps = outerSeedPhiCheckpoint := rfl
        rw [hps_d, hke_d]; exact outerSeedPH_eq
      have hph_21 : (convOuterSeedCPS ps.phi0Twos 720 ksEnd.hhTwos 720 720 false 1
          (fun g r m e => (g, r, m, e))).2.1 = outerSeedPHTwos :=
        congrArg (fun q => q.2.1) hph_d
      have hph_221 : (convOuterSeedCPS ps.phi0Twos 720 ksEnd.hhTwos 720 720 false 1
          (fun g r m e => (g, r, m, e))).2.2.1 = outerSeedMPHPair.1 :=
        congrArg (fun q => q.2.2.1) hph_d
      refine ⟨by rw [hmid]; exact hend, outerTransposeVe_ok, ?_, ?_⟩
      · have hps_d : ps = outerSeedPhiCheckpoint := rfl
        rw [hps_d, hke_d]; exact hp1
      · have hctx_d : ctx = mkOuterRecContext := rfl
        rw [hctx_d, hph_221, hph_21]; exact hp2
    have hmid_eq : runOuterKummerChunk ps.u2Twos ps.mu2 ps.errU2 ps.w1U2 30 30 ks0 =
        outerSeedKummerMidCheckpoint :=
      beq_iff_eq.mp outerSeedKummerMid_ok
    have hks0_err : ‖evalLaurentOuterC ks0.mHh (unbiasTwosOuter ks0.mHh ks0.hhTwos) s -
        (kummerHornerTail (outerPeriodicShift s) (60 - (30 + 30)) : ℂ)‖ ≤
        (ks0.errHh : ℝ) / (2 : ℝ) ^ 112 := by
      have h1 : evalLaurentOuterC 0 (unbiasTwosOuter 0 sf) s = 1 := by
        unfold evalLaurentOuterC unbiasTwosOuter biasedLimbOuter
        simp only [Nat.mul_zero, zero_add, Finset.range_one, Finset.sum_singleton,
          Nat.cast_zero, sub_self, zero_div, zero_mul, Complex.exp_zero, mul_one]
        have hmask : repLimbMaskStrict 1 256 (1 <<< 254) = 2 ^ 254 := by decide
        have hm1 : (1 <<< (1 * 256)) - 1 = 2 ^ 256 - 1 := by decide
        rw [hmask, hm1, nat_and_two_pow_sub_one]; dsimp only [natLimb]; simp only [Nat.zero_mul, pow_zero, Nat.div_one]
        have hlt256 : sf + 2 ^ 254 < 2 ^ 256 := by dsimp only [sf]; decide
        rw [Nat.mod_eq_of_lt hlt256, Nat.mod_eq_of_lt hlt256]
        push_cast; rw [show (sf : ℂ) = (2 : ℂ) ^ 112 by dsimp only [sf]; norm_num [Nat.shiftLeft_eq]]
        simp
      simp [ks0, kummerHornerTail, h1]
    have hokEnd_all : outerSeedKummerCheck sf ps 30 0 outerSeedKummerMidCheckpoint
        (outerSeedKummerCheck sf ps 30 30 ks0 true) = true := hchk_parts.1
    have hokMid : outerSeedKummerCheck sf ps 30 30 ks0 true = true :=
      outerSeedKummerCheck_true sf ps 30 0 outerSeedKummerMidCheckpoint _ hokEnd_all
    have hmu2_ps : ps.mu2 = 64 := rfl
    have hsum_u2_ps : sumAbsTwos256CPS 64 ps.u2Twos (fun g w => (g, w)) = (true, ps.w1U2) :=
      outerSeedPhiU2Sum_ok
    have hksMid_sound := runOuterKummerChunk_sound ps hmu2_ps hsum_u2_ps 30 30 (by decide) ks0
      (by decide) hokMid s hps_sound.2.2.1 hps_sound.2.2.2 hks0_err
      outerSeedKummerMidCheckpoint hmid_eq
    have hokEnd : outerSeedKummerCheck sf ps 30 0 outerSeedKummerMidCheckpoint true = true := by
      simpa only [hokMid] using hokEnd_all
    have hm_mid : outerSeedKummerMidCheckpoint.mHh ≤ 720 := Nat.le_refl 720
    have hksEnd_sound := runOuterKummerChunk_sound ps hmu2_ps hsum_u2_ps 0 30 (by decide)
      outerSeedKummerMidCheckpoint hm_mid hokEnd s hps_sound.2.2.1 hps_sound.2.2.2 hksMid_sound
      ksEnd rfl
    have hke_def : ksEnd = outerSeedKummerEnd := by
      dsimp (config := { proj := false }) only [ksEnd, ps]; exact outerKummerEnd_eq
    have hm_end : ksEnd.mHh = 720 := by rw [hke_def]; rfl
    rw [hm_end] at hksEnd_sound
    have hpH_tuple :
        convOuterSeedCPS ps.phi0Twos 720 ksEnd.hhTwos 720 720 false 1
          (fun g r m e => (g, r, m, e)) =
        (true, outerSeedPHTwos, outerSeedMPHPair.1, outerSeedMPHPair.2) := by
      have hps_d : ps = outerSeedPhiCheckpoint := rfl
      rw [hps_d, hke_def]; exact outerSeedPH_eq
    have hpH_val_pre : (convOuterSeedCPS ps.phi0Twos 720 ksEnd.hhTwos 720 720 false 1
        (fun g r m e => (g, r, m, e))).2.1 = outerSeedPHTwos :=
      congrArg (fun q => q.2.1) hpH_tuple
    have hmpH_val_pre : (convOuterSeedCPS ps.phi0Twos 720 ksEnd.hhTwos 720 720 false 1
        (fun g r m e => (g, r, m, e))).2.2.1 = outerSeedMPHPair.1 :=
      congrArg (fun q => q.2.2.1) hpH_tuple
    have hksEnd_60 : ‖evalLaurentOuterC 720 (unbiasTwosOuter 720 ksEnd.hhTwos) s -
        (kummerHornerTail (outerPeriodicShift s) 60 : ℂ)‖ ≤
        (ksEnd.errHh : ℝ) / (2 : ℝ) ^ 112 := hksEnd_sound
    have hdot_coeff_ctx : ∀ n < 721,
        biasedLimbOuter
          (((dotRow80ToScaled721CPS ctx.mod721 ctx.mask721 ctx.rep633_80_1 ctx.rep633_256_190
              ctx.exp80To256 (uePackedRows36.headD 0) ctx.veRows80 (fun _ r => r)) +
            ctx.bias721) &&& ctx.mask721) n =
          if n < 633 then
            (∑ q ∈ Finset.range 104,
              packed36Coeff (uePackedRows36.headD 0) q *
                packed36Coeff (vePackedCols36.getD n 0) q) * (2 ^ 112 : ℤ)
          else 0 := by
      have hfg : (finalizeOuterSeedFromKummerGen 720 32 ctx ps ksEnd).guardOk = true := by
        rw [← finalizeOuterSeedFromKummer_eq_gen, hst0_g]; exact hguard
      have hdg := finalizeOuterSeedFromKummerGen_dotGuard 720 32 ctx ps ksEnd hfg
      have hdot_mk :
          dotRow80ToScaled721CPS mkOuterRecContext.mod721 mkOuterRecContext.mask721
            mkOuterRecContext.rep633_80_1 mkOuterRecContext.rep633_256_190
            mkOuterRecContext.exp80To256 (uePackedRows36.headD 0)
            (buildPackedVRowsBiased80 vePackedRows36) (fun g r => (g, r)) =
          dotRow80ToScaled721CPS ctx.mod721 ctx.mask721 ctx.rep633_80_1 ctx.rep633_256_190
            ctx.exp80To256 (uePackedRows36.headD 0) ctx.veRows80 (fun g r => (g, r)) := by
        dsimp (config := { proj := false }) only [ctx]
        rw [← mkOuterRecContext_veRows80]
      have hc0 := dotRowToScaledOuter_coeff (uePackedRows36.headD 0) vePackedRows36 vePackedCols36
        hchk_parts.2.1 _ hdot_mk hdg
      intro n hn
      have hcn := hc0 n hn
      rw [dotRowOuterCPS_snd] at hcn
      exact hcn
    have h0_bound : |kummerErfApprox 60 (outerPeriodicShift s) - outerApproxProfile 0 s| ≤
        (outerCheckpointState0.sumSq64.sqrt : ℝ) / (2 : ℝ) ^ 64 :=
      finalizeOuterSeed_h0_bound s ctx ps ksEnd
        mkOuterRecContext_dU65 mkOuterRecContext_w1DU
        mkOuterRecContext_biasL mkOuterRecContext_maskL
        mkOuterRecContext_mod721 mkOuterRecContext_mask721
        mkOuterRecContext_bias721 mkOuterRecContext_spec721
        (outerDUSpec_eval s) hdot_coeff_ctx outerSeedQ0_eq
        (dotRow80ToScaled721CPS_lt_of_mask ctx.mod721 ctx.mask721 ctx.rep633_80_1
          ctx.rep633_256_190 ctx.exp80To256 (uePackedRows36.headD 0) ctx.veRows80
          mkOuterRecContext_mask721)
        hguard hst0_g hchk_parts.2.2.1 hchk_parts.2.2.2
        hpH_val_pre hmpH_val_pre hps_sound.2.1 hksEnd_60
    have hrem_bd : |condHermiteProfile 0 (outerPeriodicShift s) -
          kummerErfApprox 60 (outerPeriodicShift s)| ≤
        (543 / 100 : ℝ) ^ 122 / (oddDoubleFac 60 : ℝ) := by
      refine (abs_condHermiteProfile_zero_sub_kummerErfApprox_le 60 (outerPeriodicShift s)).trans ?_
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _) (abs_outerPeriodicShift_le s) 122)
        (Nat.cast_nonneg _)
    change |condHermiteProfile 0 (outerPeriodicShift s) - outerApproxProfile 0 s| ≤
      (outerCheckpointState0.sumSq64.sqrt : ℝ) / (2 : ℝ) ^ 64 +
        (543 / 100 : ℝ) ^ 122 / (oddDoubleFac 60 : ℝ)
    rw [add_comm]
    exact (abs_sub_le _ (kummerErfApprox 60 (outerPeriodicShift s)) _).trans
      (add_le_add hrem_bd h0_bound)


end

end TruthMines.RealGrothendieckConstant
