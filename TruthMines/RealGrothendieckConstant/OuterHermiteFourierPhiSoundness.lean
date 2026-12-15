import TruthMines.RealGrothendieckConstant.OuterHermiteFourierSeedCheckpoints
import TruthMines.RealGrothendieckConstant.OuterHermiteFourierLaurentSoundness

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

open scoped BigOperators Real

namespace TruthMines.RealGrothendieckConstant

lemma swarSumAbsCPS_strict_sound (count w biasBit depth u : ℕ)
    (hw : 1 < w) (hcnt : count < 65536) (hcnt_pow : count ≤ 2 ^ depth)
    (hbw : biasBit + 1 ≤ w) (hdw : depth ≤ w)
    (hguard : swarSumAbsCPS (mkSwarSumSpecStrict count w biasBit depth) u (fun g _ => g) = true) :
    u < 2 ^ (count * w) ∧
      swarSumAbsCPS (mkSwarSumSpecStrict count w biasBit depth) u (fun _ s => s) =
        ∑ i ∈ Finset.range count,
          (((natLimb w u i : ℤ) - ((2 ^ biasBit : ℕ) : ℤ)).natAbs) := by
  rw [mkSwarSumSpecStrict_eq, swarSumAbsCPS_eq] at hguard ⊢
  exact swarSumAbs_sound count w biasBit depth u hw hcnt hcnt_pow hbw hdw hguard


noncomputable section

/-! ## 5. Seed and Recurrence Step Soundness -/


private lemma finset_sum_range_eq_natSumRange (f : ℕ → ℕ) (n : ℕ) :
    (∑ i ∈ Finset.range n, f i) = natSumRange f n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ih]; rfl

private lemma biasedLimbOuter_eq_raw (u i : ℕ) :
    biasedLimbOuter u i =
      ((((u >>> (i * 256)) &&& ((1 <<< 256) - 1) : ℕ) : ℤ) - ((1 <<< 254 : ℕ) : ℤ)) := by
  simp only [biasedLimbOuter, natLimb, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
    one_mul, nat_and_two_pow_sub_one]
  norm_num

lemma outerDUSpec_eval (s : ℝ) :
    let ctx := mkOuterRecContext
    let uDU65 := (ctx.dU65 + repLimbMaskStrict 65 256 (1 <<< 254)) &&& ((1 <<< (65 * 256)) - 1)
    ‖evalLaurentOuterC 32 uDU65 s - Complex.I * (outerPeriodicShift s : ℂ)‖ ≤
      (ctx.uQErr : ℝ) / (2 : ℝ) ^ 112 ∧
    ‖evalLaurentOuterC 32 uDU65 s‖ ≤ (ctx.w1DU : ℝ) / (2 : ℝ) ^ 112 := by
  intro ctx uDU65
  have hw1 : ctx.w1DU = sumNatAbs buildOuterDUSpec.1 := mkOuterRecContext_w1DU
  have huQ_def : ctx.uQErr = buildOuterDUSpec.2 := mkOuterRecContext_uQErr
  have huDU_def : uDU65 = (packIntListPow2 256 (1 <<< 254) buildOuterDUSpec.1 +
      repLimbMaskStrict 65 256 (1 <<< 254)) &&& ((1 <<< (65 * 256)) - 1) := by
    dsimp (config := { proj := false }) only [uDU65, ctx]; rw [mkOuterRecContext_dU65]
  clear_value uDU65 ctx
  have hnorm_le : ‖evalLaurentOuterC 32 uDU65 s‖ ≤ (ctx.w1DU : ℝ) / (2 : ℝ) ^ 112 := by
    refine (norm_evalLaurentOuterC_le 32 uDU65 s).trans ?_
    rw [← Finset.sum_div, div_le_div_iff_of_pos_right (by positivity)]
    have hlim : ∀ idx < 65, biasedLimbOuter uDU65 idx = buildOuterDUSpec.1.getD idx 0 := by
      intro idx hidx
      rw [huDU_def, biasedLimbOuter_eq_raw]
      exact outerDU_limb_raw idx hidx
    have hsum_eq : (∑ idx ∈ Finset.range (2 * 32 + 1), |(biasedLimbOuter uDU65 idx : ℝ)|) =
        (sumNatAbs buildOuterDUSpec.1 : ℝ) := by
      have h1 : ∀ idx ∈ Finset.range 65,
          |(biasedLimbOuter uDU65 idx : ℝ)| = ((buildOuterDUSpec.1.getD idx 0).natAbs : ℝ) := by
        intro idx hidx
        rw [Finset.mem_range] at hidx
        rw [hlim idx hidx, ← Int.cast_abs, Int.abs_eq_natAbs]
        rfl
      rw [show 2 * 32 + 1 = 65 from rfl, Finset.sum_congr rfl h1, ← Nat.cast_sum]
      rw [finset_sum_range_eq_natSumRange]
      exact_mod_cast outerDU_natSum_ok
    rw [hw1]
    exact le_of_eq hsum_eq
  refine ⟨?_, hnorm_le⟩
  -- For the approximation error `‖evalLaurentOuterC 32 uDU65 s - Complex.I * outerPeriodicShift s‖`:
  -- Decompose `outerPeriodicShift s` via `outerPeriodicShift_eq_ramp_add` and match the 8 modes!
  have hmodes :
      (outerPeriodicShift s : ℂ) =
        ((1225 / 256 : ℝ) * Real.sin (1 * (s / 4)) +
         (-245 / 768 : ℝ) * Real.sin (3 * (s / 4)) +
         (49 / 1280 : ℝ) * Real.sin (5 * (s / 4)) +
         (-5 / 1792 : ℝ) * Real.sin (7 * (s / 4)) +
         (-683664790512221 / 5000000000000000 : ℝ) * Real.sin (8 * (s / 4)) +
         (210251029030421 / 2500000000000000 : ℝ) * Real.sin (16 * (s / 4)) +
         (-2136926142618817 / 50000000000000000 : ℝ) * Real.sin (24 * (s / 4)) +
         (3815733882548219 / 250000000000000000 : ℝ) * Real.sin (32 * (s / 4)) : ℝ) := by
    rw [outerPeriodicShift_eq_ramp_add]
    congr 1
    unfold ramp8Pi
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    dsimp only [ramp8PiCoeff, pengOuterAmp]
    norm_num
    simp only [show (1 / 4 : ℝ) * s = s / 4 by ring,
               show (3 / 4 : ℝ) * s = 3 * (s / 4) by ring,
               show (5 / 4 : ℝ) * s = 5 * (s / 4) by ring,
               show (7 / 4 : ℝ) * s = 7 * (s / 4) by ring,
               show (2 : ℝ) * s = 8 * (s / 4) by ring,
               show (4 : ℝ) * s = 16 * (s / 4) by ring,
               show (6 : ℝ) * s = 24 * (s / 4) by ring,
               show (8 : ℝ) * s = 32 * (s / 4) by ring]
    ring
  -- Check each of the `65` limbs of `uDU65` explicitly (`decide` on `ℤ`!), then triangle inequality:
  have hlim : ∀ idx < 65, biasedLimbOuter uDU65 idx = buildOuterDUSpec.1.getD idx 0 := by
    intro idx hidx
    rw [huDU_def, biasedLimbOuter_eq_raw]
    exact outerDU_limb_raw idx hidx
  -- Pair `32 + m` and `32 - m` in `evalLaurentOuterC 32 uDU65 s`
  have hsym : ∀ m ≤ 32,
      biasedLimbOuter uDU65 (32 - m) = -biasedLimbOuter uDU65 (32 + m) := by
    intro m hm
    rw [hlim (32 - m) (by omega), hlim (32 + m) (by omega)]
    exact outerDU_sym_ok m hm
  have heval_du : evalLaurentOuterC 32 uDU65 s =
      Complex.I * ((∑ n ∈ Finset.Icc 1 32,
        (2 * (biasedLimbOuter uDU65 (32 + n) : ℝ) / (2 : ℝ) ^ 112) *
          Real.sin ((n : ℝ) * (s / 4)) : ℝ) : ℂ) := by
    rw [evalLaurentOuterC_sym_odd hsym s]
    unfold evalSin8Pi
    congr 1; congr 1
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn_ne : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
    simp only [hn_ne, ↓reduceIte, mul_div_assoc']
  rw [heval_du, hmodes, ← mul_sub]
  rw [norm_mul, Complex.norm_I, one_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  -- Now compare `2 * biasedLimbOuter uDU65 (32 + m) / 2^112` against the exact rational coefficients!
  have heval_sum :
      (∑ n ∈ Finset.Icc 1 32,
        (2 * (biasedLimbOuter uDU65 (32 + n) : ℝ) / (2 : ℝ) ^ 112) * Real.sin ((n : ℝ) * (s / 4))) -
      ((1225 / 256 : ℝ) * Real.sin (1 * (s / 4)) +
       (-245 / 768 : ℝ) * Real.sin (3 * (s / 4)) +
       (49 / 1280 : ℝ) * Real.sin (5 * (s / 4)) +
       (-5 / 1792 : ℝ) * Real.sin (7 * (s / 4)) +
       (-683664790512221 / 5000000000000000 : ℝ) * Real.sin (8 * (s / 4)) +
       (210251029030421 / 2500000000000000 : ℝ) * Real.sin (16 * (s / 4)) +
       (-2136926142618817 / 50000000000000000 : ℝ) * Real.sin (24 * (s / 4)) +
       (3815733882548219 / 250000000000000000 : ℝ) * Real.sin (32 * (s / 4))) =
      ∑ n ∈ ({1, 3, 5, 7, 8, 16, 24, 32} : Finset ℕ),
        ((2 * (biasedLimbOuter uDU65 (32 + n) : ℝ) / (2 : ℝ) ^ 112) -
          (if n = 1 then 1225 / 256
           else if n = 3 then -245 / 768
           else if n = 5 then 49 / 1280
           else if n = 7 then -5 / 1792
           else if n = 8 then -683664790512221 / 5000000000000000
           else if n = 16 then 210251029030421 / 2500000000000000
           else if n = 24 then -2136926142618817 / 50000000000000000
           else 3815733882548219 / 250000000000000000)) * Real.sin ((n : ℝ) * (s / 4)) := by
    have hzero : ∀ n ∈ Finset.Icc 1 32,
        n ∉ ({1, 3, 5, 7, 8, 16, 24, 32} : Finset ℕ) →
        biasedLimbOuter uDU65 (32 + n) = 0 := by
      intro n hn hnot
      have hn' := Finset.mem_Icc.mp hn
      rw [hlim (32 + n) (by omega)]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      exact outerDU_zero_modes_ok n hn'.1 hn'.2 hnot
    rw [← Finset.sum_subset (s₁ := ({1, 3, 5, 7, 8, 16, 24, 32} : Finset ℕ)) (by decide)
      (fun n hn hnot => by simp [hzero n hn hnot])]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      OfNat.one_ne_ofNat, or_self, not_false_eq_true, ↓reduceIte,
      Nat.reduceEqDiff, Nat.cast_one, Nat.cast_ofNat]
    ring
  rw [heval_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ n ∈ ({1, 3, 5, 7, 8, 16, 24, 32} : Finset ℕ),
      |((2 * (biasedLimbOuter uDU65 (32 + n) : ℝ) / (2 : ℝ) ^ 112) -
          (if n = 1 then 1225 / 256
           else if n = 3 then -245 / 768
           else if n = 5 then 49 / 1280
           else if n = 7 then -5 / 1792
           else if n = 8 then -683664790512221 / 5000000000000000
           else if n = 16 then 210251029030421 / 2500000000000000
           else if n = 24 then -2136926142618817 / 50000000000000000
           else 3815733882548219 / 250000000000000000)) * Real.sin ((n : ℝ) * (s / 4))| ≤
        (if n = 1 then 1 else if n = 3 then 1 else if n = 5 then 1 else if n = 7 then 1
         else 1) / (2 : ℝ) ^ 112 := by
    intro n hn
    rw [abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans ?_
    have hlimb_val : ∀ m ∈ ({1, 3, 5, 7, 8, 16, 24, 32} : Finset ℕ),
        biasedLimbOuter uDU65 (32 + m) = buildOuterDUSpec.1.getD (32 + m) 0 := by
      intro m hm
      exact hlim (32 + m) (by fin_cases hm <;> decide)
    have hq_int := outerDU_mode_bounds_ok
    have hmode_bd : ∀ (q num den : ℤ), 0 < den → (2 * q * den - num * (2 ^ 112 : ℤ)).natAbs ≤ den.natAbs →
        |2 * (q : ℝ) / (2 : ℝ) ^ 112 - (num : ℝ) / (den : ℝ)| ≤ 1 / (2 : ℝ) ^ 112 := by
      intro q num den hden hbd
      have hden_r : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
      have habs_z : |(2 * q * den - num * (2 ^ 112 : ℤ) : ℤ)| ≤ den := by
        have h1 : ((2 * q * den - num * (2 ^ 112 : ℤ)).natAbs : ℤ) ≤ (den.natAbs : ℤ) := by
          exact_mod_cast hbd
        rwa [← Int.abs_eq_natAbs, Int.natAbs_of_nonneg hden.le] at h1
      have habs_r : |2 * (q : ℝ) * (den : ℝ) - (num : ℝ) * (2 : ℝ) ^ 112| ≤ (den : ℝ) := by
        exact_mod_cast habs_z
      have hrew : 2 * (q : ℝ) / (2 : ℝ) ^ 112 - (num : ℝ) / (den : ℝ) =
          (2 * (q : ℝ) * (den : ℝ) - (num : ℝ) * (2 : ℝ) ^ 112) / ((den : ℝ) * (2 : ℝ) ^ 112) := by
        field_simp [hden_r.ne']
      rw [hrew, abs_div, abs_of_pos (mul_pos hden_r (by positivity)), div_le_iff₀ (mul_pos hden_r (by positivity))]
      have h1 : (1 : ℝ) / (2 : ℝ) ^ 112 * ((den : ℝ) * (2 : ℝ) ^ 112) = (den : ℝ) := by field_simp
      rw [h1]
      exact habs_r
    rcases hq_int with ⟨hq1, hq3, hq5, hq7, hq8, hq16, hq24, hq32⟩
    fin_cases hn <;> rw [hlimb_val _ (by simp)] <;> simp only [↓reduceIte, Nat.reduceEqDiff, OfNat.one_ne_ofNat]
    · simpa using hmode_bd _ 1225 256 (by decide) hq1
    · simpa [neg_div] using hmode_bd _ (-245) 768 (by decide) hq3
    · simpa using hmode_bd _ 49 1280 (by decide) hq5
    · simpa [neg_div] using hmode_bd _ (-5) 1792 (by decide) hq7
    · simpa [neg_div] using hmode_bd _ (-683664790512221) 5000000000000000 (by decide) hq8
    · simpa using hmode_bd _ 210251029030421 2500000000000000 (by decide) hq16
    · simpa [neg_div] using hmode_bd _ (-2136926142618817) 50000000000000000 (by decide) hq24
    · simpa using hmode_bd _ 3815733882548219 250000000000000000 (by decide) hq32
  have h8 : (∑ n ∈ ({1, 3, 5, 7, 8, 16, 24, 32} : Finset ℕ),
      (if n = 1 then 1 else if n = 3 then 1 else if n = 5 then 1 else if n = 7 then 1
       else 1 : ℝ) / (2 : ℝ) ^ 112) = 8 / (2 : ℝ) ^ 112 := by norm_num
  have huQ : (8 : ℝ) ≤ (ctx.uQErr : ℝ) := by
    have : 8 ≤ ctx.uQErr := by rw [huQ_def]; exact outerDU_uQErr_ge_8
    exact_mod_cast this
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [h8]
  exact div_le_div_of_nonneg_right huQ (by positivity)

lemma ca_bd_of_swar_sum (aTwos ma bTwos mb : ℕ) (negate : Bool)
    (ha_pow : 2 * ma + 1 ≤ 2 ^ 11) (hb_pow : 2 * mb + 1 ≤ 2 ^ 11)
    (ha_ok : swarGuardOk (mkSwarSumSpec (2 * ma + 1) 256 254 11) (unbiasTwosOuter ma aTwos) = true)
    (hb_ok : swarGuardOk (mkSwarSumSpec (2 * mb + 1) 256 254 11) (unbiasTwosOuter mb bTwos) = true)
    (hmul_lt :
      swarSumAbs (mkSwarSumSpec (2 * ma + 1) 256 254 11) (unbiasTwosOuter ma aTwos) *
      swarSumAbs (mkSwarSumSpec (2 * mb + 1) 256 254 11) (unbiasTwosOuter mb bTwos) < 2 ^ 254) :
    ∀ k < (2 * ma + 1) + (2 * mb + 1) - 1,
      |∑ ij ∈ (Finset.range (2 * ma + 1) ×ˢ Finset.range (2 * mb + 1)).filter (fun ij => ij.1 + ij.2 = k),
        (if negate then -1 else 1) *
          biasedLimbOuter (unbiasTwosOuter ma aTwos) ij.1 *
          biasedLimbOuter (unbiasTwosOuter mb bTwos) ij.2| < ((2 ^ 254 : ℕ) : ℤ) := by
  intro k _
  obtain ⟨_, ha_sum⟩ := swarSumAbs_sound (2 * ma + 1) 256 254 11 (unbiasTwosOuter ma aTwos)
    (by decide) (by omega) ha_pow (by decide) (by decide) ha_ok
  obtain ⟨_, hb_sum⟩ := swarSumAbs_sound (2 * mb + 1) 256 254 11 (unbiasTwosOuter mb bTwos)
    (by decide) (by omega) hb_pow (by decide) (by decide) hb_ok
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
  have hle_prod :
      (∑ ij ∈ (Finset.range (2 * ma + 1) ×ˢ Finset.range (2 * mb + 1)).filter (fun ij => ij.1 + ij.2 = k),
        |(if negate then -1 else 1) *
          biasedLimbOuter (unbiasTwosOuter ma aTwos) ij.1 *
          biasedLimbOuter (unbiasTwosOuter mb bTwos) ij.2|) ≤
      (∑ i ∈ Finset.range (2 * ma + 1), |biasedLimbOuter (unbiasTwosOuter ma aTwos) i|) *
      (∑ j ∈ Finset.range (2 * mb + 1), |biasedLimbOuter (unbiasTwosOuter mb bTwos) j|) := by
    have hrew :
        (∑ ij ∈ (Finset.range (2 * ma + 1) ×ˢ Finset.range (2 * mb + 1)).filter (fun ij => ij.1 + ij.2 = k),
          |(if negate then -1 else 1) *
            biasedLimbOuter (unbiasTwosOuter ma aTwos) ij.1 *
            biasedLimbOuter (unbiasTwosOuter mb bTwos) ij.2|) =
        ∑ ij ∈ (Finset.range (2 * ma + 1) ×ˢ Finset.range (2 * mb + 1)).filter (fun ij => ij.1 + ij.2 = k),
          |biasedLimbOuter (unbiasTwosOuter ma aTwos) ij.1| *
            |biasedLimbOuter (unbiasTwosOuter mb bTwos) ij.2| := by
      refine Finset.sum_congr rfl fun ij _ => ?_
      rw [abs_mul, abs_mul]
      have hsign : |(if negate then (-1 : ℤ) else 1)| = 1 := by cases negate <;> simp
      rw [hsign, one_mul]
    rw [hrew, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
  refine hle_prod.trans_lt ?_
  have ha_eq : (∑ i ∈ Finset.range (2 * ma + 1), |biasedLimbOuter (unbiasTwosOuter ma aTwos) i|) =
      (swarSumAbs (mkSwarSumSpec (2 * ma + 1) 256 254 11) (unbiasTwosOuter ma aTwos) : ℤ) := by
    rw [ha_sum]; push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [biasedLimbOuter]; rw [Int.abs_eq_natAbs]; push_cast; rfl
  have hb_eq : (∑ j ∈ Finset.range (2 * mb + 1), |biasedLimbOuter (unbiasTwosOuter mb bTwos) j|) =
      (swarSumAbs (mkSwarSumSpec (2 * mb + 1) 256 254 11) (unbiasTwosOuter mb bTwos) : ℤ) := by
    rw [hb_sum]; push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [biasedLimbOuter]; rw [Int.abs_eq_natAbs]; push_cast; rfl
  rw [ha_eq, hb_eq]
  exact_mod_cast hmul_lt

lemma sumAbsTwosOuterCPS_pair_eta {α : Type} (m polyTwos : ℕ) (k : Bool → ℕ → α) :
    sumAbsTwos256CPS m polyTwos k =
      let p := sumAbsTwos256CPS m polyTwos (fun g w => (g, w))
      k p.1 p.2 := by
  rw [sumAbsTwosOuterCPS_eta]
  conv_rhs => dsimp only; rw [sumAbsTwosOuterCPS_eta]

lemma swarSumAbsCPS_pair_eta {α : Type} (spec : SwarSumSpec) (u : ℕ) (k : Bool → ℕ → α) :
    swarSumAbsCPS spec u k =
      let p := swarSumAbsCPS spec u (fun g s => (g, s))
      k p.1 p.2 := by
  rw [swarSumAbsCPS_eta]
  conv_rhs => dsimp only; rw [swarSumAbsCPS_eta]

private lemma sqLoop_eta {α : Type} (sf rem eCur errCur : ℕ) (gAcc : Bool)
    (k : Bool → ℕ → ℕ → α) :
    computeOuterSeedPhi.sqLoop sf rem eCur errCur gAcc k =
      let p := computeOuterSeedPhi.sqLoop sf rem eCur errCur gAcc (fun g p e => (g, p, e))
      k p.1 p.2.1 p.2.2 := by
  induction rem generalizing eCur errCur gAcc with
  | zero => simp [computeOuterSeedPhi.sqLoop]
  | succ rem ih =>
      simp only [computeOuterSeedPhi.sqLoop]
      rw [sumAbsTwosOuterCPS_eta]
      try dsimp only
      rw [convOuterSeedCPS_eta]
      conv_rhs =>
        rw [sumAbsTwosOuterCPS_eta]
        try dsimp only
        rw [convOuterSeedCPS_eta]
      simp only [withStrictNat_eq, withStrictBool_eq]
      exact ih _ _ _

private lemma taylorLoop_eta {α : Type} (sf w0Twos mw0 w1W0 rem m term mTerm acc errT : ℕ)
    (gAcc : Bool) (k : Bool → ℕ → ℕ → α) :
    computeOuterSeedPhi.taylorLoop sf w0Twos mw0 w1W0 rem m term mTerm acc errT gAcc k =
      let p := computeOuterSeedPhi.taylorLoop sf w0Twos mw0 w1W0 rem m term mTerm acc errT gAcc
        (fun g a e => (g, a, e))
      k p.1 p.2.1 p.2.2 := by
  induction rem generalizing m term mTerm acc errT gAcc with
  | zero => simp [computeOuterSeedPhi.taylorLoop]
  | succ rem ih =>
      simp only [computeOuterSeedPhi.taylorLoop]
      rw [convOuterSeedCPS_eta]
      simp only [withStrictNat_eq]
      rw [addCenteredTwosOuterCPS_eta]
      conv_rhs =>
        rw [convOuterSeedCPS_eta]
        simp only [withStrictNat_eq]
        rw [addCenteredTwosOuterCPS_eta]
      simp only [withStrictNat_eq, withStrictBool_eq]
      exact ih _ _ _ _ _ _

lemma convOuterSeedCPS_mout_eq
    (aTwos ma bTwos mb mkeep : ℕ) (negate : Bool) (extraDiv : ℕ) :
    (convOuterSeedCPS aTwos ma bTwos mb mkeep negate extraDiv
      (fun g o m e => (g, o, m, e))).2.2.1 =
      if ma + mb ≤ mkeep then ma + mb else mkeep := by
  unfold convOuterSeedCPS
  simp only [swarSumAbsCPS_eq, withStrictNat_eq, withStrictBool_eq]
  split_ifs <;> rfl

attribute [local irreducible]
  convOuterSeedCPS sumAbsTwos256CPS swarSumAbsCPS addCenteredTwos256CPS
  dotRow80ToScaled721CPS computeOuterSeedPhi.sqLoop computeOuterSeedPhi.taylorLoop
  outerSeedTaylorCheck outerSeedSqCheck mkOuterRecContext buildOuterDUSpec

lemma sumAbsTwosOuterCPS_step {α : Type} (m polyTwos : ℕ) (k : Bool → ℕ → α) :
    sumAbsTwos256CPS m polyTwos k =
      k (sumAbsTwos256CPS m polyTwos (fun g w => (g, w))).1
        (sumAbsTwos256CPS m polyTwos (fun g w => (g, w))).2 :=
  sumAbsTwosOuterCPS_pair_eta m polyTwos k

lemma convOuterSeedCPS_step {α : Type} (a ma b mb mMax : ℕ) (neg : Bool) (divD : ℕ)
    (k : Bool → ℕ → ℕ → ℕ → α) :
    convOuterSeedCPS a ma b mb mMax neg divD k =
      k (convOuterSeedCPS a ma b mb mMax neg divD (fun g o m e => (g, o, m, e))).1
        (convOuterSeedCPS a ma b mb mMax neg divD (fun g o m e => (g, o, m, e))).2.1
        (convOuterSeedCPS a ma b mb mMax neg divD (fun g o m e => (g, o, m, e))).2.2.1
        (convOuterSeedCPS a ma b mb mMax neg divD (fun g o m e => (g, o, m, e))).2.2.2 :=
  convOuterSeedCPS_eta a ma b mb mMax neg divD k

lemma addCenteredTwosOuterCPS_step {α : Type} (m1 m2 p1 p2 : ℕ) (k : Bool → ℕ → α) :
    addCenteredTwos256CPS m1 m2 p1 p2 k =
      k (addCenteredTwos256CPS m1 m2 p1 p2 (fun g r => (g, r))).1
        (addCenteredTwos256CPS m1 m2 p1 p2 (fun g r => (g, r))).2 :=
  addCenteredTwosOuterCPS_eta m1 m2 p1 p2 k

lemma convOuterSeedCPS_proj1 (a ma b mb mMax : ℕ) (neg : Bool) (divD : ℕ) :
    (convOuterSeedCPS a ma b mb mMax neg divD (fun g o m e => (g, o, m, e))).1 =
    (convOuterSeedCPS a ma b mb mMax neg divD (fun g o _ e => (g, o, e))).1 := by
  conv_rhs => rw [convOuterSeedCPS_eta]

lemma convOuterSeedCPS_proj21 (a ma b mb mMax : ℕ) (neg : Bool) (divD : ℕ) :
    (convOuterSeedCPS a ma b mb mMax neg divD (fun g o m e => (g, o, m, e))).2.1 =
    (convOuterSeedCPS a ma b mb mMax neg divD (fun g o _ e => (g, o, e))).2.1 := by
  conv_rhs => rw [convOuterSeedCPS_eta]

lemma convOuterSeedCPS_proj222 (a ma b mb mMax : ℕ) (neg : Bool) (divD : ℕ) :
    (convOuterSeedCPS a ma b mb mMax neg divD (fun g o m e => (g, o, m, e))).2.2.2 =
    (convOuterSeedCPS a ma b mb mMax neg divD (fun g o _ e => (g, o, e))).2.2 := by
  conv_rhs => rw [convOuterSeedCPS_eta]

private def computeOuterSeedPhiGen (ma mb mMax n1 n2 : ℕ) (ctx : OuterRecContext) : OuterSeedPhiState :=
  let sf := 1 <<< 112
  convOuterSeedCPS ctx.dU65 ma ctx.dU65 ma mb false 2048 fun gW0 w0Twos mw0 ew0c =>
  let errU2In := (ctx.uQErr * (2 * ctx.w1DU + ctx.uQErr) + sf - 1) / sf
  let errW0 := (errU2In + 2047) / 2048 + ew0c
  sumAbsTwos256CPS mw0 w0Twos fun gW0Abs w1W0 =>
  let tayRem := (sf + 1000000000000000000000000 - 1) / 1000000000000000000000000
  let sfTwos0 := sf
  addCenteredTwos256CPS mMax 0 0 sfTwos0 fun _ acc0Twos =>
  computeOuterSeedPhi.taylorLoop sf w0Twos mw0 w1W0 n1 1 sfTwos0 0 acc0Twos 0 (gW0 && gW0Abs)
    fun gTay eTay errTay =>
    computeOuterSeedPhi.sqLoop sf n2 eTay (2 * errW0 + errTay + tayRem) gTay
      fun gPhi phi0Twos errPhi0 =>
      convOuterSeedCPS ctx.dU65 ma ctx.dU65 ma mb true 1 fun gU2 u2Twos mu2 eu2 =>
      withStrictNat (errU2In + eu2) fun errU2 =>
      sumAbsTwos256CPS mu2 u2Twos fun gU2Abs w1U2 =>
      { phi0Twos := phi0Twos, errPhi0 := errPhi0, u2Twos := u2Twos,
        mu2 := mu2, errU2 := errU2, w1U2 := w1U2, guardOk := gPhi && gU2 && gU2Abs }

private lemma computeOuterSeedPhi_eq_gen (ctx : OuterRecContext) :
    computeOuterSeedPhi ctx = computeOuterSeedPhiGen 32 64 720 10 10 ctx := rfl

private def checkOuterSeedPhiStepsGen (ma mb mMax n1 : ℕ) (ctx : OuterRecContext) : Bool :=
  let sf := 1 <<< 112
  convOuterSeedCPS ctx.dU65 ma ctx.dU65 ma mb false 2048 fun gW0 w0Twos mw0 ew0c =>
  let errU2In := (ctx.uQErr * (2 * ctx.w1DU + ctx.uQErr) + sf - 1) / sf
  let errW0 := (errU2In + 2047) / 2048 + ew0c
  sumAbsTwos256CPS mw0 w0Twos fun gW0Abs w1W0 =>
  let tayRem := (sf + 1000000000000000000000000 - 1) / 1000000000000000000000000
  let sfTwos0 := sf
  addCenteredTwos256CPS mMax 0 0 sfTwos0 fun _ acc0Twos =>
  outerSeedTaylorCheck sf w0Twos mw0 w1W0 errW0 tayRem n1 1 sfTwos0 0 acc0Twos 0 0
    ((mw0 == 64) && gW0 && gW0Abs && (w1W0 * 100 <= 2 * sf))

private lemma checkOuterSeedPhiSteps_eq_gen :
    checkOuterSeedPhiSteps = checkOuterSeedPhiStepsGen 32 64 720 10 mkOuterRecContext := rfl

private lemma checkOuterSeedPhiStepsGen_eq (ma mb mMax n1 : ℕ) (ctx : OuterRecContext) :
    checkOuterSeedPhiStepsGen ma mb mMax n1 ctx =
      let sf := 1 <<< 112
      let w0Res := convOuterSeedCPS ctx.dU65 ma ctx.dU65 ma mb false 2048 (fun g o m e => (g, o, m, e))
      let errU2In := (ctx.uQErr * (2 * ctx.w1DU + ctx.uQErr) + sf - 1) / sf
      let errW0 := (errU2In + 2047) / 2048 + w0Res.2.2.2
      let w0Abs := sumAbsTwos256CPS w0Res.2.2.1 w0Res.2.1 (fun g w => (g, w))
      let tayRem := (sf + 1000000000000000000000000 - 1) / 1000000000000000000000000
      let acc0 := addCenteredTwos256CPS mMax 0 0 sf (fun g r => (g, r))
      outerSeedTaylorCheck sf w0Res.2.1 w0Res.2.2.1 w0Abs.2 errW0 tayRem n1 1 sf 0 acc0.2 0 0
        ((w0Res.2.2.1 == 64) && w0Res.1 && w0Abs.1 && (w0Abs.2 * 100 <= 2 * sf)) := by
  unfold checkOuterSeedPhiStepsGen
  rw [convOuterSeedCPS_eta]; dsimp only
  rw [sumAbsTwosOuterCPS_pair_eta]; dsimp only
  rw [addCenteredTwosOuterCPS_eta]

private lemma computeOuterSeedPhiGen_unwrap (ma mb mMax n1 n2 : ℕ) (ctx : OuterRecContext) :
    let sf := 1 <<< 112
    let w0Res := convOuterSeedCPS ctx.dU65 ma ctx.dU65 ma mb false 2048 (fun g o m e => (g, o, m, e))
    let errU2In := (ctx.uQErr * (2 * ctx.w1DU + ctx.uQErr) + sf - 1) / sf
    let errW0 := (errU2In + 2047) / 2048 + w0Res.2.2.2
    let w0Abs := sumAbsTwos256CPS w0Res.2.2.1 w0Res.2.1 (fun g w => (g, w))
    let tayRem := (sf + 1000000000000000000000000 - 1) / 1000000000000000000000000
    let acc0 := addCenteredTwos256CPS mMax 0 0 sf (fun g r => (g, r))
    ((computeOuterSeedPhiGen ma mb mMax n1 n2 ctx).u2Twos =
      (convOuterSeedCPS ctx.dU65 ma ctx.dU65 ma mb true 1 (fun g out _ err => (g, out, err))).2.1 ∧
     (computeOuterSeedPhiGen ma mb mMax n1 n2 ctx).errU2 =
      errU2In + (convOuterSeedCPS ctx.dU65 ma ctx.dU65 ma mb true 1 (fun g out _ err => (g, out, err))).2.2) ∧
    ∃ phiRes : Bool × ℕ × ℕ,
      computeOuterSeedPhi.taylorLoop sf w0Res.2.1 w0Res.2.2.1 w0Abs.2
        n1 1 sf 0 acc0.2 0 (w0Res.1 && w0Abs.1)
        (fun g e err =>
          computeOuterSeedPhi.sqLoop sf n2 e (2 * errW0 + err + tayRem) g
            (fun g2 p2 e2 => (g2, p2, e2))) = phiRes ∧
      (computeOuterSeedPhiGen ma mb mMax n1 n2 ctx).phi0Twos = phiRes.2.1 ∧
      (computeOuterSeedPhiGen ma mb mMax n1 n2 ctx).errPhi0 = phiRes.2.2 := by
  intro sf w0Res errU2In errW0 w0Abs tayRem acc0
  have hgen : computeOuterSeedPhiGen ma mb mMax n1 n2 ctx =
      let tayRes := computeOuterSeedPhi.taylorLoop sf w0Res.2.1 w0Res.2.2.1 w0Abs.2
        n1 1 sf 0 acc0.2 0 (w0Res.1 && w0Abs.1) (fun g e err => (g, e, err))
      let phiRes := computeOuterSeedPhi.sqLoop sf n2 tayRes.2.1
        (2 * errW0 + tayRes.2.2 + tayRem) tayRes.1 (fun g2 p2 e2 => (g2, p2, e2))
      let u2Res := convOuterSeedCPS ctx.dU65 ma ctx.dU65 ma mb true 1 (fun g o m e => (g, o, m, e))
      let u2Abs := sumAbsTwos256CPS u2Res.2.2.1 u2Res.2.1 (fun g w => (g, w))
      { phi0Twos := phiRes.2.1
        errPhi0 := phiRes.2.2
        u2Twos := u2Res.2.1
        mu2 := u2Res.2.2.1
        errU2 := errU2In + u2Res.2.2.2
        w1U2 := u2Abs.2
        guardOk := phiRes.1 && u2Res.1 && u2Abs.1 } := by
    unfold computeOuterSeedPhiGen
    rw [convOuterSeedCPS_eta]; dsimp only
    rw [sumAbsTwosOuterCPS_pair_eta]; dsimp only
    rw [addCenteredTwosOuterCPS_eta]; dsimp only
    rw [taylorLoop_eta]; dsimp only
    rw [sqLoop_eta]; dsimp only
    rw [convOuterSeedCPS_eta]; dsimp only
    rw [withStrictNat_eq, sumAbsTwosOuterCPS_pair_eta]
  have htaySq :
      computeOuterSeedPhi.taylorLoop sf w0Res.2.1 w0Res.2.2.1 w0Abs.2
        n1 1 sf 0 acc0.2 0 (w0Res.1 && w0Abs.1)
        (fun g e err =>
          computeOuterSeedPhi.sqLoop sf n2 e (2 * errW0 + err + tayRem) g
            (fun g2 p2 e2 => (g2, p2, e2))) =
      let tayRes := computeOuterSeedPhi.taylorLoop sf w0Res.2.1 w0Res.2.2.1 w0Abs.2
        n1 1 sf 0 acc0.2 0 (w0Res.1 && w0Abs.1) (fun g e err => (g, e, err))
      computeOuterSeedPhi.sqLoop sf n2 tayRes.2.1
        (2 * errW0 + tayRes.2.2 + tayRem) tayRes.1 (fun g2 p2 e2 => (g2, p2, e2)) := by
    rw [taylorLoop_eta]
  rw [hgen, htaySq]
  refine ⟨⟨?_, ?_⟩, _, rfl, rfl, rfl⟩
  · conv_rhs => rw [convOuterSeedCPS_eta]
  · conv_rhs => rw [convOuterSeedCPS_eta]

private lemma outerSeedSqCheck_true (sf : ℕ) :
    ∀ (r eC errC : ℕ) (gS : Bool),
      outerSeedSqCheck sf r eC errC gS = true → gS = true := by
  intro r; induction r with
  | zero => intro _ _ gS hg; simp only [outerSeedSqCheck] at hg; exact hg
  | succ r ih =>
      intro eC errC gS hg
      simp only [outerSeedSqCheck] at hg
      rw [sumAbsTwosOuterCPS_step, convOuterSeedCPS_step] at hg
      have h := ih _ _ _ hg
      simp only [Bool.and_eq_true] at h
      exact h.1.1.1

private lemma outerSeedTaylorCheck_true (sf w0Twos mw0 w1W0 errW0 tayRem : ℕ) :
    ∀ (r m t mt a e se : ℕ) (g : Bool),
      outerSeedTaylorCheck sf w0Twos mw0 w1W0 errW0 tayRem r m t mt a e se g = true → g = true := by
  intro r; induction r with
  | zero =>
      intro _ _ _ a e se g h
      simp only [outerSeedTaylorCheck] at h
      have h2 := outerSeedSqCheck_true sf 10 a (2 * errW0 + e + tayRem)
        (g && decide (se ≤ e + tayRem / 2)) h
      simp only [Bool.and_eq_true] at h2
      exact h2.1
  | succ r ih =>
      intro _ _ _ _ _ _ g h
      simp only [outerSeedTaylorCheck] at h
      rw [sumAbsTwosOuterCPS_step, convOuterSeedCPS_step, sumAbsTwosOuterCPS_step,
          sumAbsTwosOuterCPS_step, addCenteredTwosOuterCPS_step] at h
      have h2 := ih _ _ _ _ _ _ _ h
      simp only [Bool.and_eq_true] at h2
      exact h2.1

private lemma sqLoop_succ_step {α : Type} (sf r eC errC : ℕ) (gSr : Bool)
    (k : Bool → ℕ → ℕ → α) :
    let eSum := sumAbsTwos256CPS 720 eC (fun g w => (g, w))
    let sqRes := convOuterSeedCPS eC 720 eC 720 720 false 1 (fun g o m e => (g, o, m, e))
    let errNext := (errC * (2 * eSum.2 + errC) + sf - 1) / sf + sqRes.2.2.2
    computeOuterSeedPhi.sqLoop sf (r + 1) eC errC gSr k =
      computeOuterSeedPhi.sqLoop sf r sqRes.2.1 errNext (gSr && eSum.1 && sqRes.1) k := by
  dsimp (config := { proj := false, iota := false }) only
  simp only [computeOuterSeedPhi.sqLoop]
  rw [sumAbsTwosOuterCPS_step, convOuterSeedCPS_step]
  simp (config := { proj := false }) only [withStrictNat_eq, withStrictBool_eq]

private lemma taylorLoop_succ_step {α : Type}
    (sf w0Twos mw0 w1W0 rem m term mTerm acc errT : ℕ) (gRun : Bool)
    (k : Bool → ℕ → ℕ → α) :
    let cRes := convOuterSeedCPS term mTerm w0Twos mw0 720 false m (fun g o mO e => (g, o, mO, e))
    let errT' := (errT * w1W0 + m * sf - 1) / (m * sf) + cRes.2.2.2
    let addRes := addCenteredTwos256CPS 720 cRes.2.2.1 acc cRes.2.1 (fun g r => (g, r))
    computeOuterSeedPhi.taylorLoop sf w0Twos mw0 w1W0 (rem + 1) m term mTerm acc errT gRun k =
      computeOuterSeedPhi.taylorLoop sf w0Twos mw0 w1W0 rem (m + 1)
        cRes.2.1 cRes.2.2.1 addRes.2 errT' (gRun && cRes.1 && addRes.1) k := by
  dsimp (config := { proj := false, iota := false }) only
  simp only [computeOuterSeedPhi.taylorLoop]
  rw [convOuterSeedCPS_step, withStrictNat_eq, addCenteredTwosOuterCPS_step]
  simp (config := { proj := false }) only [withStrictNat_eq, withStrictBool_eq]

lemma limbs_lt_of_sumAbsTwosOuter (m polyTwos : ℕ)
    (hm_lt : 2 * m + 1 < 65536) (hm_pow : 2 * m + 1 ≤ 2 ^ 11)
    (w1 : ℕ)
    (hsum : sumAbsTwos256CPS m polyTwos (fun g w => (g, w)) = (true, w1))
    (hw1 : w1 < 1 <<< 253) :
    ∀ idx < 2 * m + 1,
      |biasedLimbOuter (unbiasTwosOuter m polyTwos) idx| < (2 ^ 253 : ℤ) := by
  rw [sumAbsTwosOuter_sound m polyTwos hm_lt hm_pow] at hsum
  obtain ⟨hg_ok, hw1_eq⟩ := Prod.mk.injEq _ _ _ _ |>.mp hsum
  obtain ⟨_, hsum_eq⟩ := swarSumAbs_sound (2 * m + 1) 256 254 11 (unbiasTwosOuter m polyTwos)
    (by decide) (by omega_safe) hm_pow (by decide) (by decide) hg_ok
  intro idx hidx
  have hlimb_eq : ∀ j,
      (((natLimb 256 (unbiasTwosOuter m polyTwos) j : ℤ) - ((2 ^ 254 : ℕ) : ℤ)).natAbs) =
        (biasedLimbOuter (unbiasTwosOuter m polyTwos) j).natAbs := by
    intro j; unfold biasedLimbOuter; congr 1
  simp_rw [hlimb_eq] at hsum_eq
  have hle_w1 : (biasedLimbOuter (unbiasTwosOuter m polyTwos) idx).natAbs ≤ w1 := by
    rw [← hw1_eq, hsum_eq]
    exact Finset.single_le_sum (f := fun j => (biasedLimbOuter (unbiasTwosOuter m polyTwos) j).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hidx)
  have hlt : (biasedLimbOuter (unbiasTwosOuter m polyTwos) idx).natAbs < 2 ^ 253 := by
    rw [Nat.shiftLeft_eq, one_mul] at hw1
    exact Nat.lt_of_le_of_lt hle_w1 hw1
  rw [Int.abs_eq_natAbs]; exact_mod_cast hlt

attribute [local irreducible]
  computeOuterSeedPhi computeOuterSeedPhiGen checkOuterSeedPhiStepsGen
  swarSumAbs swarGuardOk mkSwarSumSpec packIntListPow2

private lemma outerSeedSqLoop_sound (s : ℝ) :
    let sf : ℕ := 1 <<< 112
    ∀ (r eC errC : ℕ) (gSc gSr : Bool) (x : ℝ),
      outerSeedSqCheck sf r eC errC gSc = true →
      ‖evalLaurentOuterC 720 (unbiasTwosOuter 720 eC) s - (x : ℂ)‖ ≤ (errC : ℝ) / (2 : ℝ) ^ 112 →
      ∀ (sq : Bool × ℕ × ℕ),
        computeOuterSeedPhi.sqLoop sf r eC errC gSr (fun g2 p2 e2 => (g2, p2, e2)) = sq →
        ‖evalLaurentOuterC 720 (unbiasTwosOuter 720 sq.2.1) s - ((x ^ (2 ^ r) : ℝ) : ℂ)‖ ≤
          (sq.2.2 : ℝ) / (2 : ℝ) ^ 112 := by
  intro sf r
  have hsf_eq : (sf : ℝ) = (2 : ℝ) ^ 112 := by norm_num [sf, Nat.shiftLeft_eq]
  induction r with
  | zero =>
      intro eC errC gSc gSr x _ heC sq hsq_eq
      simp only [computeOuterSeedPhi.sqLoop] at hsq_eq
      subst hsq_eq
      simpa [pow_zero, pow_one] using heC
  | succ r ih =>
      intro eC errC gSc gSr x hsq_chk heC sq hsq_eq
      have hsq_step := sqLoop_succ_step sf r eC errC gSr (fun g2 p2 e2 => (g2, p2, e2))
      dsimp (config := { proj := false, iota := false }) only at hsq_step
      rw [hsq_step] at hsq_eq
      clear hsq_step
      simp only [outerSeedSqCheck] at hsq_chk
      rw [sumAbsTwosOuterCPS_step, convOuterSeedCPS_step] at hsq_chk
      have hgSq3_pre := convOuterSeedCPS_proj1 eC 720 eC 720 720 false 1
      have ho_pre := convOuterSeedCPS_proj21 eC 720 eC 720 720 false 1
      have he_pre := convOuterSeedCPS_proj222 eC 720 eC 720 720 false 1
      generalize heSum : sumAbsTwos256CPS 720 eC (fun g w => (g, w)) = eSum at hsq_chk hsq_eq
      rcases eSum with ⟨gE, w1E⟩
      generalize hsqRes : convOuterSeedCPS eC 720 eC 720 720 false 1 (fun g o m e => (g, o, m, e)) = sqRes
        at hsq_chk hsq_eq hgSq3_pre ho_pre he_pre
      rcases sqRes with ⟨gSq, eNext, mSq, eSq⟩
      dsimp only at hsq_chk hsq_eq hgSq3_pre ho_pre he_pre
      set errNext := (errC * (2 * w1E + errC) + sf - 1) / sf + eSq
      have hflags := outerSeedSqCheck_true sf r eNext errNext (gSc && gE && gSq && decide (w1E < 1 <<< 120)) hsq_chk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hflags
      rcases hflags with ⟨⟨⟨_, hgE⟩, hgSq⟩, hw1E_lt⟩
      subst hgE hgSq
      rw [sumAbsTwosOuter_sound 720 _ (by decide) (by decide)] at heSum
      obtain ⟨hgE_guard, hw1E_sum⟩ := Prod.mk.injEq _ _ _ _ |>.mp heSum
      have he_norm : ‖evalLaurentOuterC 720 (unbiasTwosOuter 720 eC) s‖ ≤ (w1E : ℝ) / (2 : ℝ) ^ 112 := by
        simpa [hw1E_sum] using sumAbsTwosOuter_norm_le (m := 720) (polyTwos := eC)
          (by decide) (by decide) hgE_guard s
      have hconv := convOuterSeed_eval_bound eC 720 eC 720 720 false 1
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (ca_bd_of_swar_sum eC 720 eC 720 false (by decide) (by decide) hgE_guard hgE_guard
          (by rw [hw1E_sum]; have := hw1E_lt; rw [Nat.shiftLeft_eq, one_mul] at this; nlinarith))
        hgSq3_pre.symm s
      simp only [Nat.reduceAdd, Nat.reduceLeDiff, Bool.false_eq_true, ↓reduceIte, Nat.cast_one, Nat.cast_ofNat] at hconv
      rw [← ho_pre, ← he_pre] at hconv
      have heNext_err : ‖evalLaurentOuterC 720 (unbiasTwosOuter 720 eNext) s - ((x ^ 2 : ℝ) : ℂ)‖ ≤
          (errNext : ℝ) / (2 : ℝ) ^ 112 := by
        set F := evalLaurentOuterC 720 (unbiasTwosOuter 720 eC) s
        have hsq_id : ((1 : ℂ) * F * F) / (1 : ℂ) - ((x ^ 2 : ℝ) : ℂ) =
            (F - (x : ℂ)) * (F + (x : ℂ)) := by push_cast; ring
        have hprod_bd : ‖(F - (x : ℂ)) * (F + (x : ℂ))‖ ≤
            (((errC * (2 * w1E + errC) + sf - 1) / sf : ℕ) : ℝ) / (2 : ℝ) ^ 112 := by
          rw [norm_mul]
          have hFplus : ‖F + (x : ℂ)‖ ≤ (2 * (w1E : ℝ) + (errC : ℝ)) / (2 : ℝ) ^ 112 := by
            calc ‖F + (x : ℂ)‖ = ‖(2 : ℂ) * F - (F - (x : ℂ))‖ := by congr 1; ring
              _ ≤ ‖(2 : ℂ) * F‖ + ‖F - (x : ℂ)‖ := norm_sub_le _ _
              _ = 2 * ‖F‖ + ‖F - (x : ℂ)‖ := by rw [norm_mul, Complex.norm_ofNat]
              _ ≤ 2 * ((w1E : ℝ) / (2 : ℝ) ^ 112) + (errC : ℝ) / (2 : ℝ) ^ 112 := by
                  linarith [he_norm, heC]
              _ = _ := by ring
          calc ‖F - (x : ℂ)‖ * ‖F + (x : ℂ)‖
              ≤ ((errC : ℝ) / (2 : ℝ) ^ 112) * ((2 * (w1E : ℝ) + (errC : ℝ)) / (2 : ℝ) ^ 112) :=
                mul_le_mul heC hFplus (norm_nonneg _) (by positivity)
            _ = ((errC * (2 * w1E + errC) : ℕ) : ℝ) / (2 : ℝ) ^ 112 / (2 : ℝ) ^ 112 := by
                push_cast; ring
            _ ≤ (((errC * (2 * w1E + errC) + sf - 1) / sf : ℕ) : ℝ) / (2 : ℝ) ^ 112 := by
                gcongr
                rw [div_le_iff₀ (by positivity)]
                have hle := le_div_ceil_mul (errC * (2 * w1E + errC)) sf (by dsimp only [sf]; decide : 0 < sf)
                rw [← hsf_eq]
                exact_mod_cast hle
        have hprod_bd' : ‖((1 : ℂ) * F * F) / (1 : ℂ) - ((x ^ 2 : ℝ) : ℂ)‖ ≤
            (((errC * (2 * w1E + errC) + sf - 1) / sf : ℕ) : ℝ) / (2 : ℝ) ^ 112 := by
          rw [hsq_id]; exact hprod_bd
        have htri := (norm_add_le
          (evalLaurentOuterC 720 (unbiasTwosOuter 720 eNext) s - ((1 : ℂ) * F * F) / (1 : ℂ))
          (((1 : ℂ) * F * F) / (1 : ℂ) - ((x ^ 2 : ℝ) : ℂ))).trans
          (add_le_add hconv hprod_bd')
        have hsub : evalLaurentOuterC 720 (unbiasTwosOuter 720 eNext) s - ((x ^ 2 : ℝ) : ℂ) =
            (evalLaurentOuterC 720 (unbiasTwosOuter 720 eNext) s - ((1 : ℂ) * F * F) / (1 : ℂ)) +
            (((1 : ℂ) * F * F) / (1 : ℂ) - ((x ^ 2 : ℝ) : ℂ)) := by ring
        rw [← hsub] at htri
        refine htri.trans ?_
        dsimp only [errNext]
        push_cast
        rw [add_div, add_comm]
      have hres := ih eNext errNext (gSc && true && true && decide (w1E < 1 <<< 120))
        (gSr && true && true) (x ^ 2) hsq_chk heNext_err sq hsq_eq
      have hxpow : (x ^ 2) ^ (2 ^ r) = x ^ (2 ^ (r + 1)) := by
        rw [← pow_mul, pow_succ']
      rwa [hxpow] at hres

private lemma outerSeedTaylorLoop_sound (s : ℝ)
    (w0Twos mw0 w1W0 errW0 tayRem : ℕ)
    (hmw0 : mw0 = 64)
    (htay_ge_nat : 5192296858 ≤ tayRem)
    (hw1W0_le : w1W0 * 100 ≤ 2 * (1 <<< 112))
    (hw0_sum : sumAbsTwos256CPS mw0 w0Twos (fun g w => (g, w)) = (true, w1W0))
    (hw0_norm : ‖evalLaurentOuterC 64 (unbiasTwosOuter 64 w0Twos) s‖ ≤ (w1W0 : ℝ) / (2 : ℝ) ^ 112)
    (hw0_err : ‖evalLaurentOuterC 64 (unbiasTwosOuter 64 w0Twos) s -
      (-(outerPeriodicShift s) ^ 2 / 2048 : ℂ)‖ ≤ (errW0 : ℝ) / (2 : ℝ) ^ 112) :
    let sf : ℕ := 1 <<< 112
    let W0 : ℂ := evalLaurentOuterC 64 (unbiasTwosOuter 64 w0Twos) s
    ∀ (rem m term mTerm acc errT sumErrT : ℕ) (gChk gRun : Bool),
      rem + m = 11 → 1 ≤ m →
      mTerm ≤ 720 →
      outerSeedTaylorCheck sf w0Twos mw0 w1W0 errW0 tayRem
        rem m term mTerm acc errT sumErrT gChk = true →
      ‖evalLaurentOuterC mTerm (unbiasTwosOuter mTerm term) s - W0 ^ (m - 1) / ((m - 1).factorial : ℂ)‖ ≤
        (errT : ℝ) / (2 : ℝ) ^ 112 →
      ‖evalLaurentOuterC 720 (unbiasTwosOuter 720 acc) s -
        ∑ j ∈ Finset.range m, W0 ^ j / (j.factorial : ℂ)‖ ≤
        (sumErrT : ℝ) / (2 : ℝ) ^ 112 →
      ∀ (res : Bool × ℕ × ℕ),
        computeOuterSeedPhi.taylorLoop sf w0Twos mw0 w1W0
          rem m term mTerm acc errT gRun
          (fun g e err =>
            computeOuterSeedPhi.sqLoop sf 10 e (2 * errW0 + err + tayRem) g (fun g2 p2 e2 => (g2, p2, e2))) = res →
        ‖evalLaurentOuterC 720 (unbiasTwosOuter 720 res.2.1) s -
          (Real.exp (-(outerPeriodicShift s) ^ 2 / 2) : ℂ)‖ ≤
          (res.2.2 : ℝ) / (2 : ℝ) ^ 112 := by
  intro sf W0 rem
  have hsf_eq : (sf : ℝ) = (2 : ℝ) ^ 112 := by norm_num [sf, Nat.shiftLeft_eq]
  have hw0_sound := hw0_sum
  rw [sumAbsTwosOuter_sound mw0 _ (by omega_safe) (by rw [hmw0]; decide)] at hw0_sound
  obtain ⟨hgW0_guard, hw1W0_sum⟩ := Prod.mk.injEq _ _ _ _ |>.mp hw0_sound
  induction rem with
  | zero =>
      intro m term mTerm acc errTay sumErrT gChk gRun hm_sum hm1 hmTerm hchk hterm hacc res hres_eq
      have hm11 : m = 11 := by omega_safe
      subst hm11
      simp only [outerSeedTaylorCheck] at hchk
      have hsum_le : sumErrT ≤ errTay + tayRem / 2 := by
        have hboth := outerSeedSqCheck_true sf 10 acc (2 * errW0 + errTay + tayRem)
          (gChk && decide (sumErrT ≤ errTay + tayRem / 2)) hchk
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hboth
        exact hboth.2
      have hacc_exp : ‖evalLaurentOuterC 720 (unbiasTwosOuter 720 acc) s -
          (Real.exp (-(outerPeriodicShift s) ^ 2 / 2048) : ℂ)‖ ≤
          ((2 * errW0 + errTay + tayRem : ℕ) : ℝ) / (2 : ℝ) ^ 112 := by
        set w : ℝ := -(outerPeriodicShift s) ^ 2 / 2048
        have hw_abs : |w| ≤ 15 / 1000 := by
          calc |w| = |outerPeriodicShift s| ^ 2 / 2048 := by
                dsimp only [w]; rw [abs_div, abs_neg, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2048)]
            _ ≤ (543 / 100 : ℝ) ^ 2 / 2048 := by
                gcongr; exact abs_outerPeriodicShift_le s
            _ ≤ 15 / 1000 := by norm_num
        have hexp_tay : |Real.exp w - ∑ j ∈ Finset.range 11, w ^ j / (j.factorial : ℝ)| ≤
            (tayRem : ℝ) / 2 / (2 : ℝ) ^ 112 := by
          have hb := Real.exp_bound (hw_abs.trans (by norm_num)) (n := 11) (by decide)
          refine hb.trans ?_
          have hpow : |w| ^ 11 ≤ (15 / 1000 : ℝ) ^ 11 := pow_le_pow_left₀ (abs_nonneg w) hw_abs 11
          have htay_ge : ((5192296858 : ℕ) : ℝ) ≤ (tayRem : ℝ) := by exact_mod_cast htay_ge_nat
          calc |w| ^ 11 * ((Nat.succ 11 : ℝ) / ((Nat.factorial 11 : ℝ) * (11 : ℝ)))
              ≤ (15 / 1000 : ℝ) ^ 11 * ((Nat.succ 11 : ℝ) / ((Nat.factorial 11 : ℝ) * (11 : ℝ))) :=
                mul_le_mul_of_nonneg_right hpow (by positivity)
            _ ≤ ((5192296858 : ℕ) : ℝ) / 2 / (2 : ℝ) ^ 112 := by norm_num [Nat.factorial]
            _ ≤ (tayRem : ℝ) / 2 / (2 : ℝ) ^ 112 := by gcongr
        have hpoly_diff : ‖∑ j ∈ Finset.range 11, W0 ^ j / (j.factorial : ℂ) -
            ∑ j ∈ Finset.range 11, (w : ℂ) ^ j / (j.factorial : ℂ)‖ ≤
            (2 * (errW0 : ℝ)) / (2 : ℝ) ^ 112 := by
          rw [← Finset.sum_sub_distrib]
          refine (norm_sum_le _ _).trans ?_
          have hW0_bd : ‖W0‖ ≤ 2 / 100 := by
            dsimp only [W0]
            refine hw0_norm.trans ?_
            rw [div_le_iff₀ (by positivity)]
            have h1 : ((w1W0 * 100 : ℕ) : ℝ) ≤ ((2 * (1 <<< 112) : ℕ) : ℝ) := by exact_mod_cast hw1W0_le
            push_cast at h1
            norm_num at h1 ⊢
            linarith
          have hw_bd2 : ‖(w : ℂ)‖ ≤ 2 / 100 := by
            rw [Complex.norm_real, Real.norm_eq_abs]; exact hw_abs.trans (by norm_num)
          have hterm_le : ∀ j ∈ Finset.range 11,
              ‖W0 ^ j / (j.factorial : ℂ) - (w : ℂ) ^ j / (j.factorial : ℂ)‖ ≤
                (if j = 0 then 0 else ((2 / 100 : ℝ) ^ (j - 1)) / ((j - 1).factorial : ℝ)) *
                  ((errW0 : ℝ) / (2 : ℝ) ^ 112) := by
            intro j _
            cases j with
            | zero => simp
            | succ j =>
                rw [← sub_div, norm_div, Complex.norm_natCast]
                have hpow_sub : ‖W0 ^ (j + 1) - (w : ℂ) ^ (j + 1)‖ ≤
                    ((j + 1 : ℕ) : ℝ) * (2 / 100 : ℝ) ^ j * ‖W0 - (w : ℂ)‖ := by
                  have hid : W0 ^ (j + 1) - (w : ℂ) ^ (j + 1) =
                      (W0 - (w : ℂ)) * ∑ i ∈ Finset.range (j + 1), W0 ^ i * (w : ℂ) ^ (j - i) := by
                    rw [mul_comm]
                    simpa [Nat.add_sub_cancel] using (geom_sum₂_mul W0 (w : ℂ) (j + 1)).symm
                  rw [hid, norm_mul, mul_comm ‖W0 - (w : ℂ)‖]
                  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
                  refine (norm_sum_le _ _).trans ?_
                  have h1 : ∀ i ∈ Finset.range (j + 1), ‖W0 ^ i * (w : ℂ) ^ (j - i)‖ ≤ (2 / 100 : ℝ) ^ j := by
                    intro i hi
                    rw [Finset.mem_range] at hi
                    rw [norm_mul, norm_pow, norm_pow]
                    calc ‖W0‖ ^ i * ‖(w : ℂ)‖ ^ (j - i)
                        ≤ (2 / 100 : ℝ) ^ i * (2 / 100 : ℝ) ^ (j - i) :=
                          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hW0_bd i)
                            (pow_le_pow_left₀ (norm_nonneg _) hw_bd2 (j - i)) (by positivity) (by positivity)
                      _ = (2 / 100 : ℝ) ^ (i + (j - i)) := (pow_add _ _ _).symm
                      _ = (2 / 100 : ℝ) ^ j := by rw [Nat.add_sub_of_le (by omega_safe)]
                  refine (Finset.sum_le_sum h1).trans ?_
                  simp [Finset.sum_const, nsmul_eq_mul]
                calc ‖W0 ^ (j + 1) - (w : ℂ) ^ (j + 1)‖ / ((j + 1).factorial : ℝ)
                    ≤ (((j + 1 : ℕ) : ℝ) * (2 / 100 : ℝ) ^ j * ‖W0 - (w : ℂ)‖) / ((j + 1).factorial : ℝ) := by
                      gcongr
                  _ = ((2 / 100 : ℝ) ^ j / (j.factorial : ℝ)) * ‖W0 - (w : ℂ)‖ := by
                      rw [Nat.factorial_succ]; push_cast; field_simp
                  _ ≤ ((2 / 100 : ℝ) ^ j / (j.factorial : ℝ)) * ((errW0 : ℝ) / (2 : ℝ) ^ 112) := by
                      have hw0_err' : ‖W0 - (w : ℂ)‖ ≤ (errW0 : ℝ) / (2 : ℝ) ^ 112 := by
                        dsimp only [W0, w]; push_cast; exact hw0_err
                      gcongr
          refine (Finset.sum_le_sum hterm_le).trans ?_
          rw [← Finset.sum_mul]
          rw [mul_div_assoc']
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have hc : (∑ i ∈ Finset.range 11,
              if i = 0 then (0 : ℝ) else (2 / 100 : ℝ) ^ (i - 1) / ((i - 1).factorial : ℝ)) ≤ 2 := by
            norm_num [Finset.sum_range_succ, Nat.factorial]
          exact mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg errW0)
        have hcast_sum : (∑ j ∈ Finset.range 11, (w : ℂ) ^ j / (j.factorial : ℂ)) =
            ((∑ j ∈ Finset.range 11, w ^ j / (j.factorial : ℝ) : ℝ) : ℂ) := by
          push_cast; rfl
        have hexp_tay' : ‖∑ j ∈ Finset.range 11, (w : ℂ) ^ j / (j.factorial : ℂ) - (Real.exp w : ℂ)‖ ≤
            (tayRem : ℝ) / 2 / (2 : ℝ) ^ 112 := by
          rw [hcast_sum, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
          exact hexp_tay
        have htri2 := (norm_add_le
            (evalLaurentOuterC 720 (unbiasTwosOuter 720 acc) s - ∑ j ∈ Finset.range 11, W0 ^ j / (j.factorial : ℂ))
            ((∑ j ∈ Finset.range 11, W0 ^ j / (j.factorial : ℂ) - ∑ j ∈ Finset.range 11, (w : ℂ) ^ j / (j.factorial : ℂ)) +
             (∑ j ∈ Finset.range 11, (w : ℂ) ^ j / (j.factorial : ℂ) - (Real.exp w : ℂ)))).trans
          (add_le_add hacc ((norm_add_le _ _).trans (add_le_add hpoly_diff hexp_tay')))
        have hsub_eq : evalLaurentOuterC 720 (unbiasTwosOuter 720 acc) s - (Real.exp w : ℂ) =
            (evalLaurentOuterC 720 (unbiasTwosOuter 720 acc) s - ∑ j ∈ Finset.range 11, W0 ^ j / (j.factorial : ℂ)) +
            ((∑ j ∈ Finset.range 11, W0 ^ j / (j.factorial : ℂ) - ∑ j ∈ Finset.range 11, (w : ℂ) ^ j / (j.factorial : ℂ)) +
             (∑ j ∈ Finset.range 11, (w : ℂ) ^ j / (j.factorial : ℂ) - (Real.exp w : ℂ))) := by ring
        rw [← hsub_eq] at htri2
        refine htri2.trans ?_
        have hsum_real : (sumErrT : ℝ) ≤ (errTay : ℝ) + (tayRem : ℝ) / 2 := by
          have : sumErrT * 2 ≤ errTay * 2 + tayRem := by omega_safe
          have : (sumErrT : ℝ) * 2 ≤ (errTay : ℝ) * 2 + (tayRem : ℝ) := by exact_mod_cast this
          linarith
        push_cast
        linarith
      simp only [computeOuterSeedPhi.taylorLoop] at hres_eq
      have hsq10 := outerSeedSqLoop_sound s 10 acc (2 * errW0 + errTay + tayRem)
        (gChk && decide (sumErrT ≤ errTay + tayRem / 2)) gRun
        (Real.exp (-(outerPeriodicShift s) ^ 2 / 2048)) hchk hacc_exp res hres_eq
      have hexp_pow : (Real.exp (-(outerPeriodicShift s) ^ 2 / 2048)) ^ (2 ^ 10) =
          Real.exp (-(outerPeriodicShift s) ^ 2 / 2) := by
        rw [← Real.exp_nat_mul]
        congr 1; norm_num; ring
      rwa [hexp_pow] at hsq10
  | succ rem ih =>
      intro m term mTerm acc errT sumErrT gChk gRun hm_sum hm1 hmTerm hchk hterm hacc res hres_eq
      have htay_step := taylorLoop_succ_step sf w0Twos mw0 w1W0 rem m term mTerm acc errT gRun
        (fun g e err =>
          computeOuterSeedPhi.sqLoop sf 10 e (2 * errW0 + err + tayRem) g
            (fun g2 p2 e2 => (g2, p2, e2)))
      dsimp (config := { proj := false, iota := false }) only at htay_step
      rw [htay_step] at hres_eq
      clear htay_step
      simp only [outerSeedTaylorCheck] at hchk
      rw [sumAbsTwosOuterCPS_step, convOuterSeedCPS_step, sumAbsTwosOuterCPS_step,
          sumAbsTwosOuterCPS_step, addCenteredTwosOuterCPS_step] at hchk
      have hmNt_le_pre := convOuterSeedCPS_mout_le term mTerm w0Twos mw0 720 false m
      have hmNt_eq_pre := convOuterSeedCPS_mout_eq term mTerm w0Twos mw0 720 false m
      have hgC3_pre := convOuterSeedCPS_proj1 term mTerm w0Twos mw0 720 false m
      have ho_pre := convOuterSeedCPS_proj21 term mTerm w0Twos mw0 720 false m
      have he_pre := convOuterSeedCPS_proj222 term mTerm w0Twos mw0 720 false m
      generalize htSum : sumAbsTwos256CPS mTerm term (fun g w => (g, w)) = tSum at hchk
      rcases tSum with ⟨gTerm, w1Term⟩
      generalize hcRes : convOuterSeedCPS term mTerm w0Twos mw0 720 false m (fun g o mO e => (g, o, mO, e)) = cRes
        at hchk hres_eq hmNt_le_pre hmNt_eq_pre hgC3_pre ho_pre he_pre
      rcases cRes with ⟨gC, nt, mNt, eS⟩
      dsimp only at hchk hres_eq hmNt_le_pre hmNt_eq_pre hgC3_pre ho_pre he_pre
      generalize haSum : sumAbsTwos256CPS 720 acc (fun g w => (g, w)) = aSum at hchk
      rcases aSum with ⟨gA, w1A⟩
      generalize hnSum : sumAbsTwos256CPS mNt nt (fun g w => (g, w)) = nSum at hchk
      rcases nSum with ⟨gN, w1N⟩
      generalize haddRes : addCenteredTwos256CPS 720 mNt acc nt (fun g r => (g, r)) = addRes at hchk hres_eq
      rcases addRes with ⟨gAdd, acc'⟩
      dsimp only at hchk hres_eq
      set errT' := (errT * w1W0 + m * sf - 1) / (m * sf) + eS
      have hflags := outerSeedTaylorCheck_true sf w0Twos mw0 w1W0 errW0 tayRem
        rem (m + 1) nt mNt acc' errT' (sumErrT + errT') _ hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hflags
      rcases hflags with ⟨_, ⟨⟨⟨⟨⟨⟨⟨hgTerm, hw1_lt⟩, hgC⟩, hgA⟩, hw1A_lt⟩, hgN⟩, hw1N_lt⟩, hgAdd⟩⟩
      subst hgTerm hgC hgA hgN hgAdd
      have hmTerm_pow : 2 * mTerm + 1 ≤ 2 ^ 11 := by omega_safe
      have hmTerm_lt : 2 * mTerm + 1 < 32768 := by omega_safe
      rw [sumAbsTwosOuter_sound mTerm _ (by omega_safe) hmTerm_pow] at htSum
      obtain ⟨hgTerm_guard, hw1Term_sum⟩ := Prod.mk.injEq _ _ _ _ |>.mp htSum
      have hconv := convOuterSeed_eval_bound term mTerm w0Twos mw0 720 false m
        hmTerm_lt (by rw [hmw0]; decide) (by omega_safe)
        (by split_ifs <;> omega_safe) (by rw [hmw0]; split_ifs <;> omega_safe)
        (ca_bd_of_swar_sum term mTerm w0Twos mw0 false hmTerm_pow (by rw [hmw0]; decide)
          hgTerm_guard hgW0_guard
          (by rw [hw1Term_sum, hw1W0_sum]; rw [Nat.shiftLeft_eq, one_mul] at hw1_lt; exact hw1_lt))
        hgC3_pre.symm s
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_one] at hconv
      rw [← hmNt_eq_pre, ← ho_pre, ← he_pre] at hconv
      have hnt_err : ‖evalLaurentOuterC mNt (unbiasTwosOuter mNt nt) s - W0 ^ m / (m.factorial : ℂ)‖ ≤
          (errT' : ℝ) / (2 : ℝ) ^ 112 := by
        set T := evalLaurentOuterC mTerm (unbiasTwosOuter mTerm term) s
        have hmul_id : ((1 : ℂ) * T * W0) / (m : ℂ) - W0 ^ m / (m.factorial : ℂ) =
            ((T - W0 ^ (m - 1) / ((m - 1).factorial : ℂ)) * W0) / (m : ℂ) := by
          have hm_eq : m = (m - 1) + 1 := by omega_safe
          have hpow : W0 ^ m = W0 ^ (m - 1) * W0 := by conv_lhs => rw [hm_eq]; rw [pow_succ]
          have hfac : (m.factorial : ℂ) = (m : ℂ) * ((m - 1).factorial : ℂ) := by
            have : m.factorial = m * (m - 1).factorial := by
              conv_lhs => rw [hm_eq]
              rw [Nat.factorial_succ, ← hm_eq]
            exact_mod_cast this
          have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega_safe)
          have hfac_ne : (((m - 1).factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          rw [hpow, hfac]
          field_simp [hm_ne, hfac_ne]
        have hprod_bd : ‖((T - W0 ^ (m - 1) / ((m - 1).factorial : ℂ)) * W0) / (m : ℂ)‖ ≤
            (((errT * w1W0 + m * sf - 1) / (m * sf) : ℕ) : ℝ) / (2 : ℝ) ^ 112 := by
          rw [norm_div, norm_mul, Complex.norm_natCast]
          calc ‖T - W0 ^ (m - 1) / ((m - 1).factorial : ℂ)‖ * ‖W0‖ / (m : ℝ)
              ≤ ((errT : ℝ) / (2 : ℝ) ^ 112) * ((w1W0 : ℝ) / (2 : ℝ) ^ 112) / (m : ℝ) := by
                gcongr
            _ = ((errT * w1W0 : ℕ) : ℝ) / ((m * sf : ℕ) : ℝ) / (2 : ℝ) ^ 112 := by
                push_cast; rw [hsf_eq]; ring
            _ ≤ (((errT * w1W0 + m * sf - 1) / (m * sf) : ℕ) : ℝ) / (2 : ℝ) ^ 112 := by
                gcongr
                have hpos : 0 < m * sf := Nat.mul_pos (by omega_safe) (by dsimp only [sf]; decide)
                rw [div_le_iff₀ (Nat.cast_pos.mpr hpos)]
                exact_mod_cast le_div_ceil_mul (errT * w1W0) (m * sf) hpos
        have hW0_eq : evalLaurentOuterC mw0 (unbiasTwosOuter mw0 w0Twos) s = W0 := by
          dsimp only [W0]; rw [hmw0]
        rw [hW0_eq] at hconv
        have hprod_bd' : ‖((1 : ℂ) * T * W0) / (m : ℂ) - W0 ^ m / (m.factorial : ℂ)‖ ≤
            (((errT * w1W0 + m * sf - 1) / (m * sf) : ℕ) : ℝ) / (2 : ℝ) ^ 112 := by
          rw [hmul_id]; exact hprod_bd
        have htri := (norm_add_le
          (evalLaurentOuterC mNt (unbiasTwosOuter mNt nt) s - ((1 : ℂ) * T * W0) / (m : ℂ))
          (((1 : ℂ) * T * W0) / (m : ℂ) - W0 ^ m / (m.factorial : ℂ))).trans
          (add_le_add hconv hprod_bd')
        have hsub : evalLaurentOuterC mNt (unbiasTwosOuter mNt nt) s - W0 ^ m / (m.factorial : ℂ) =
            (evalLaurentOuterC mNt (unbiasTwosOuter mNt nt) s - ((1 : ℂ) * T * W0) / (m : ℂ)) +
            (((1 : ℂ) * T * W0) / (m : ℂ) - W0 ^ m / (m.factorial : ℂ)) := by ring
        rw [← hsub] at htri
        refine htri.trans ?_
        dsimp only [errT']
        push_cast
        rw [add_div, add_comm]
      have hacc_limbs : ∀ idx < 2 * 720 + 1,
          |biasedLimbOuter (unbiasTwosOuter 720 acc) idx| < (2 ^ 253 : ℤ) :=
        limbs_lt_of_sumAbsTwosOuter 720 acc (by decide) (by decide) w1A haSum hw1A_lt
      have hnt_limbs : ∀ idx < 2 * mNt + 1,
          |biasedLimbOuter (unbiasTwosOuter mNt nt) idx| < (2 ^ 253 : ℤ) :=
        limbs_lt_of_sumAbsTwosOuter mNt nt (by omega_safe) (by omega_safe) w1N hnSum hw1N_lt
      have hadd_eval := addCenteredTwosOuter_eval 720 mNt acc nt hmNt_le_pre (by decide) (by omega_safe)
        (true, acc') haddRes rfl
        (fun i hi => by
          have h1 := hacc_limbs (720 - mNt + i) (by omega_safe)
          have h2 := hnt_limbs i hi
          calc |biasedLimbOuter (unbiasTwosOuter 720 acc) (720 - mNt + i) +
                  biasedLimbOuter (unbiasTwosOuter mNt nt) i|
              ≤ |biasedLimbOuter (unbiasTwosOuter 720 acc) (720 - mNt + i)| +
                  |biasedLimbOuter (unbiasTwosOuter mNt nt) i| := abs_add_le _ _
            _ < (2 ^ 253 : ℤ) + (2 ^ 253 : ℤ) := add_lt_add h1 h2
            _ = (2 ^ 254 : ℤ) := by norm_num)
        (fun idx hidx => by
          have h1 := (abs_lt.mp (hacc_limbs idx hidx)).2
          unfold biasedLimbOuter at h1
          have h3 : (natLimb 256 (unbiasTwosOuter 720 acc) idx : ℤ) < ((2 ^ 255 : ℕ) : ℤ) := by
            push_cast at h1 ⊢
            calc (natLimb 256 (unbiasTwosOuter 720 acc) idx : ℤ)
                = ((natLimb 256 (unbiasTwosOuter 720 acc) idx : ℤ) - (2 ^ 254 : ℤ)) +
                    (2 ^ 254 : ℤ) := by ring
              _ < (2 ^ 253 : ℤ) + (2 ^ 254 : ℤ) := Int.add_lt_add_right h1 (2 ^ 254 : ℤ)
              _ < (2 ^ 255 : ℤ) := by norm_num
          exact_mod_cast h3)
        s
      have hacc'_err : ‖evalLaurentOuterC 720 (unbiasTwosOuter 720 acc') s -
          ∑ j ∈ Finset.range (m + 1), W0 ^ j / (j.factorial : ℂ)‖ ≤
          ((sumErrT + errT' : ℕ) : ℝ) / (2 : ℝ) ^ 112 := by
        rw [show acc' = (true, acc').2 from rfl, hadd_eval, Finset.sum_range_succ]
        have hsub_eq : (evalLaurentOuterC 720 (unbiasTwosOuter 720 acc) s +
            evalLaurentOuterC mNt (unbiasTwosOuter mNt nt) s) -
            (∑ j ∈ Finset.range m, W0 ^ j / (j.factorial : ℂ) + W0 ^ m / (m.factorial : ℂ)) =
            (evalLaurentOuterC 720 (unbiasTwosOuter 720 acc) s - ∑ j ∈ Finset.range m, W0 ^ j / (j.factorial : ℂ)) +
            (evalLaurentOuterC mNt (unbiasTwosOuter mNt nt) s - W0 ^ m / (m.factorial : ℂ)) := by ring
        rw [hsub_eq]
        refine (norm_add_le _ _).trans ?_
        push_cast
        rw [add_div]
        exact add_le_add hacc hnt_err
      exact ih (m + 1) nt mNt acc' errT' (sumErrT + errT') _ (gRun && true && true)
        (by omega_safe) (by omega_safe) hmNt_le_pre hchk
        (by simpa [Nat.add_sub_cancel] using hnt_err) hacc'_err res hres_eq

lemma computeOuterSeedPhi_sound (s : ℝ) :
    let ctx := mkOuterRecContext
    let ps := computeOuterSeedPhi ctx
    ps.guardOk = true ∧
    ‖evalLaurentOuterC 720 (unbiasTwosOuter 720 ps.phi0Twos) s -
      (Real.exp (-(outerPeriodicShift s) ^ 2 / 2) : ℂ)‖ ≤
      (ps.errPhi0 : ℝ) / (2 : ℝ) ^ 112 ∧
    ‖evalLaurentOuterC 64 (unbiasTwosOuter 64 ps.u2Twos) s -
      ((outerPeriodicShift s) ^ 2 : ℂ)‖ ≤
      (ps.errU2 : ℝ) / (2 : ℝ) ^ 112 ∧
    ‖evalLaurentOuterC 64 (unbiasTwosOuter 64 ps.u2Twos) s‖ ≤
      (ps.w1U2 : ℝ) / (2 : ℝ) ^ 112 := by
  have hps_eq : computeOuterSeedPhi mkOuterRecContext = outerSeedPhiCheckpoint := by
    have h := outerSeedPhi_ok
    simp only [checkOuterSeedPhi, withStrictOuterRecContext_eq, beq_iff_eq] at h
    exact h
  have hguard : outerSeedPhiCheckpoint.guardOk = true := rfl
  have hdu := outerDUSpec_eval s
  dsimp (config := { proj := false, iota := false }) only at hdu
  have hsteps : checkOuterSeedPhiStepsGen 32 64 720 10 mkOuterRecContext = true := by
    rw [← checkOuterSeedPhiSteps_eq_gen]; exact outerSeedPhiSteps_ok
  dsimp (config := { proj := false, iota := false }) only
  generalize hctx_mk : mkOuterRecContext = ctx at hps_eq hdu hsteps ⊢
  rw [checkOuterSeedPhiStepsGen_eq 32 64 720 10 ctx] at hsteps
  have hps_ctx_eq : computeOuterSeedPhi ctx = outerSeedPhiCheckpoint := hps_eq
  have hdU65_def : ctx.dU65 = packIntListPow2 256 (1 <<< 254) buildOuterDUSpec.1 := by
    rw [← hctx_mk, mkOuterRecContext_dU65]
  have hdu_unbias : unbiasTwosOuter 32 ctx.dU65 =
      (ctx.dU65 + repLimbMaskStrict 65 256 (1 <<< 254)) &&& ((1 <<< (65 * 256)) - 1) := rfl
  rw [← hdu_unbias] at hdu
  have hu2_l1 : swarGuardOk (mkSwarSumSpec (2 * 32 + 1) 256 254 11) (unbiasTwosOuter 32 ctx.dU65) = true ∧
      swarSumAbs (mkSwarSumSpec (2 * 32 + 1) 256 254 11) (unbiasTwosOuter 32 ctx.dU65) ≤ 2 ^ 120 := by
    change swarGuardOk (mkSwarSumSpec 65 256 254 11) (unbiasTwosOuter 32 ctx.dU65) = true ∧
      swarSumAbs (mkSwarSumSpec 65 256 254 11) (unbiasTwosOuter 32 ctx.dU65) ≤ 2 ^ 120
    rw [hdu_unbias, hdU65_def]; exact ⟨outerDU_swar_ok.1, outerDU_swar_ok.2.2⟩
  have hu2_conv := convOuterSeed_eval_bound ctx.dU65 32 ctx.dU65 32 64 true 1
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (ca_bd_of_swar_sum ctx.dU65 32 ctx.dU65 32 true (by decide) (by decide) hu2_l1.1 hu2_l1.1
      (by have := hu2_l1.2; nlinarith))
    (by rw [hdU65_def]; exact outerDU_u2Conv_ok) s
  simp only [Nat.reduceAdd, Nat.reduceLeDiff, Bool.false_eq_true, ↓reduceIte, Nat.cast_one, Nat.cast_ofNat] at hu2_conv
  have hu2_err : ‖evalLaurentOuterC 64 (unbiasTwosOuter 64 outerSeedPhiCheckpoint.u2Twos) s -
      ((outerPeriodicShift s) ^ 2 : ℂ)‖ ≤
      (outerSeedPhiCheckpoint.errU2 : ℝ) / (2 : ℝ) ^ 112 := by
    set E := evalLaurentOuterC 32 (unbiasTwosOuter 32 ctx.dU65) s
    set Iu : ℂ := Complex.I * (outerPeriodicShift s : ℂ)
    have hmul_id : ((-1 : ℂ) * E * E) / (1 : ℂ) - ((outerPeriodicShift s) ^ 2 : ℂ) =
        -(E - Iu) * (E + Iu) := by
      dsimp only [Iu]; ring_nf; simp [Complex.I_sq]; ring
    have hprod_bd : ‖-(E - Iu) * (E + Iu)‖ ≤
        ((ctx.uQErr : ℝ) * (2 * (ctx.w1DU : ℝ) + (ctx.uQErr : ℝ)) / (2 : ℝ) ^ 112) / (2 : ℝ) ^ 112 := by
      rw [norm_mul, norm_neg]
      have h1 : ‖E - Iu‖ ≤ (ctx.uQErr : ℝ) / (2 : ℝ) ^ 112 := hdu.1
      have h2 : ‖E + Iu‖ ≤ (2 * (ctx.w1DU : ℝ) + (ctx.uQErr : ℝ)) / (2 : ℝ) ^ 112 := by
        calc ‖E + Iu‖ = ‖(2 : ℂ) * E - (E - Iu)‖ := by congr 1; ring
          _ ≤ ‖(2 : ℂ) * E‖ + ‖E - Iu‖ := norm_sub_le _ _
          _ = 2 * ‖E‖ + ‖E - Iu‖ := by rw [norm_mul, Complex.norm_ofNat]
          _ ≤ 2 * ((ctx.w1DU : ℝ) / (2 : ℝ) ^ 112) + (ctx.uQErr : ℝ) / (2 : ℝ) ^ 112 := by
              linarith [hdu.2, hdu.1]
          _ = _ := by ring
      calc ‖E - Iu‖ * ‖E + Iu‖
          ≤ ((ctx.uQErr : ℝ) / (2 : ℝ) ^ 112) * ((2 * (ctx.w1DU : ℝ) + (ctx.uQErr : ℝ)) / (2 : ℝ) ^ 112) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have hunwrap := computeOuterSeedPhiGen_unwrap 32 64 720 10 10 ctx
    rw [← computeOuterSeedPhi_eq_gen ctx] at hunwrap
    have hu2_eq : outerSeedPhiCheckpoint.u2Twos =
        (convOuterSeedCPS ctx.dU65 32 ctx.dU65 32 64 true 1 (fun g out _ err => (g, out, err))).2.1 := by
      rw [← hps_ctx_eq]; exact hunwrap.1.1
    have heu2_eq : outerSeedPhiCheckpoint.errU2 =
        (ctx.uQErr * (2 * ctx.w1DU + ctx.uQErr) + (1 <<< 112) - 1) / (1 <<< 112) +
          (convOuterSeedCPS ctx.dU65 32 ctx.dU65 32 64 true 1 (fun g out _ err => (g, out, err))).2.2 := by
      rw [← hps_ctx_eq]; exact hunwrap.1.2
    rw [hu2_eq, heu2_eq]
    have hsub_eq : evalLaurentOuterC 64 (unbiasTwosOuter 64 (convOuterSeedCPS ctx.dU65 32 ctx.dU65 32 64 true 1 (fun g out _ err => (g, out, err))).2.1) s -
        ((outerPeriodicShift s) ^ 2 : ℂ) =
        (evalLaurentOuterC 64 (unbiasTwosOuter 64 (convOuterSeedCPS ctx.dU65 32 ctx.dU65 32 64 true 1 (fun g out _ err => (g, out, err))).2.1) s -
          ((-1 : ℂ) * E * E) / (1 : ℂ)) +
        (((-1 : ℂ) * E * E) / (1 : ℂ) - ((outerPeriodicShift s) ^ 2 : ℂ)) := by ring
    rw [hsub_eq]
    have hprod_bd' : ‖((-1 : ℂ) * E * E) / (1 : ℂ) - ((outerPeriodicShift s) ^ 2 : ℂ)‖ ≤ ((ctx.uQErr : ℝ) * (2 * (ctx.w1DU : ℝ) + (ctx.uQErr : ℝ)) / (2 : ℝ) ^ 112) / (2 : ℝ) ^ 112 := by
      rw [hmul_id]; exact hprod_bd
    refine ((norm_add_le _ _).trans (add_le_add hu2_conv hprod_bd')).trans ?_
    rw [Nat.cast_add, add_div, add_comm]
    refine add_le_add_left ?_ _
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [div_le_iff₀ (by positivity)]
    have hle := le_div_ceil_mul (ctx.uQErr * (2 * ctx.w1DU + ctx.uQErr)) (1 <<< 112) (by decide)
    have h2 : ((1 <<< 112 : ℕ) : ℝ) = (2 : ℝ) ^ 112 := by norm_num [Nat.shiftLeft_eq]
    rw [← h2]
    exact_mod_cast hle
  have hw1U2_le : ‖evalLaurentOuterC 64 (unbiasTwosOuter 64 outerSeedPhiCheckpoint.u2Twos) s‖ ≤
      (outerSeedPhiCheckpoint.w1U2 : ℝ) / (2 : ℝ) ^ 112 := by
    have hsum_eq :
        sumAbsTwos256CPS 64 outerSeedPhiCheckpoint.u2Twos (fun g w => (g, w)) =
          (true, outerSeedPhiCheckpoint.w1U2) := outerSeedPhiU2Sum_ok
    rw [sumAbsTwosOuter_sound 64 _ (by decide) (by decide)] at hsum_eq
    simp only [Prod.mk.injEq] at hsum_eq
    simpa [hsum_eq.2] using sumAbsTwosOuter_norm_le (m := 64) (polyTwos := outerSeedPhiCheckpoint.u2Twos)
      (by decide) (by decide) hsum_eq.1 s
  refine ⟨by rw [hps_eq]; exact hguard, ?_, by rw [hps_eq]; exact hu2_err, by rw [hps_eq]; exact hw1U2_le⟩
  -- `phi0Twos`: degree-10 Taylor + 10 iterated squarings of `exp(-(outerPeriodicShift s)^2 / 2048)`
  dsimp (config := { proj := false, iota := false }) only at hsteps
  set sf : ℕ := 1 <<< 112
  have hsf_eq : (sf : ℝ) = (2 : ℝ) ^ 112 := by norm_num [sf, Nat.shiftLeft_eq]
  set w0Res := convOuterSeedCPS ctx.dU65 32 ctx.dU65 32 64 false 2048 (fun g out m e => (g, out, m, e))
  set gW0 := w0Res.1
  set w0Twos := w0Res.2.1
  set mw0 := w0Res.2.2.1
  set ew0c := w0Res.2.2.2
  set errU2In := (ctx.uQErr * (2 * ctx.w1DU + ctx.uQErr) + sf - 1) / sf
  set errW0 := (errU2In + 2047) / 2048 + ew0c
  set w0Abs := sumAbsTwos256CPS mw0 w0Twos (fun g w => (g, w))
  set gW0Abs := w0Abs.1
  set w1W0 := w0Abs.2
  set tayRem := (sf + 1000000000000000000000000 - 1) / 1000000000000000000000000
  set acc0Twos := (addCenteredTwos256CPS 720 0 0 sf (fun g r => (g, r))).2
  have hw0_facts : mw0 = 64 ∧ gW0 = true ∧ gW0Abs = true ∧ w1W0 * 100 ≤ 2 * sf := by
    dsimp (config := { proj := false }) only [mw0, gW0, gW0Abs, w1W0, w0Abs, w0Twos, w0Res, sf]
    rw [hdU65_def]; exact outerDU_w0_ok
  rcases hw0_facts with ⟨hmw0, hgW0_ok, hgW0Abs_ok, hw1W0_le⟩
  have hw0_conv := convOuterSeed_eval_bound ctx.dU65 32 ctx.dU65 32 64 false 2048
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (ca_bd_of_swar_sum ctx.dU65 32 ctx.dU65 32 false (by decide) (by decide) hu2_l1.1 hu2_l1.1
      (by have := hu2_l1.2; nlinarith))
    (by
      have hg : gW0 = (convOuterSeedCPS ctx.dU65 32 ctx.dU65 32 64 false 2048
        (fun g out _ e => (g, out, e))).1 :=
        convOuterSeedCPS_proj1 ctx.dU65 32 ctx.dU65 32 64 false 2048
      rwa [← hg]) s
  simp only [Nat.reduceAdd, Nat.reduceLeDiff, Bool.false_eq_true, ↓reduceIte, Nat.cast_one, Nat.cast_ofNat] at hw0_conv
  have hw0_norm : ‖evalLaurentOuterC 64 (unbiasTwosOuter 64 w0Twos) s‖ ≤ (w1W0 : ℝ) / (2 : ℝ) ^ 112 := by
    have hsum : sumAbsTwos256CPS 64 w0Twos (fun g w => (g, w)) = (true, w1W0) := by
      have : sumAbsTwos256CPS mw0 w0Twos (fun g w => (g, w)) = (gW0Abs, w1W0) := Prod.mk.eta.symm
      rw [hmw0, hgW0Abs_ok] at this
      exact this
    rw [sumAbsTwosOuter_sound 64 _ (by decide) (by decide)] at hsum
    simp only [Prod.mk.injEq] at hsum
    simpa [hsum.2] using sumAbsTwosOuter_norm_le (m := 64) (polyTwos := w0Twos)
      (by decide) (by decide) hsum.1 s
  have hw0_err : ‖evalLaurentOuterC 64 (unbiasTwosOuter 64 w0Twos) s -
      (-(outerPeriodicShift s) ^ 2 / 2048 : ℂ)‖ ≤ (errW0 : ℝ) / (2 : ℝ) ^ 112 := by
    set E := evalLaurentOuterC 32 (unbiasTwosOuter 32 ctx.dU65) s
    set Iu : ℂ := Complex.I * (outerPeriodicShift s : ℂ)
    have hmul_id : ((1 : ℂ) * E * E) / (2048 : ℂ) - (-(outerPeriodicShift s) ^ 2 / 2048 : ℂ) =
        ((E - Iu) * (E + Iu)) / (2048 : ℂ) := by
      dsimp only [Iu]; ring_nf; simp [Complex.I_sq]; ring
    have hprod_bd : ‖((E - Iu) * (E + Iu)) / (2048 : ℂ)‖ ≤
        (((errU2In + 2047) / 2048 : ℕ) : ℝ) / (2 : ℝ) ^ 112 := by
      rw [norm_div, norm_mul, show ‖(2048 : ℂ)‖ = (2048 : ℝ) by norm_num]
      have h1 : ‖E - Iu‖ ≤ (ctx.uQErr : ℝ) / (2 : ℝ) ^ 112 := hdu.1
      have h2 : ‖E + Iu‖ ≤ (2 * (ctx.w1DU : ℝ) + (ctx.uQErr : ℝ)) / (2 : ℝ) ^ 112 := by
        calc ‖E + Iu‖ = ‖(2 : ℂ) * E - (E - Iu)‖ := by congr 1; ring
          _ ≤ ‖(2 : ℂ) * E‖ + ‖E - Iu‖ := norm_sub_le _ _
          _ = 2 * ‖E‖ + ‖E - Iu‖ := by rw [norm_mul, Complex.norm_ofNat]
          _ ≤ 2 * ((ctx.w1DU : ℝ) / (2 : ℝ) ^ 112) + (ctx.uQErr : ℝ) / (2 : ℝ) ^ 112 := by
              linarith [hdu.2, hdu.1]
          _ = _ := by ring
      have hnum : ‖E - Iu‖ * ‖E + Iu‖ ≤ (errU2In : ℝ) / (2 : ℝ) ^ 112 := by
        calc ‖E - Iu‖ * ‖E + Iu‖
            ≤ ((ctx.uQErr : ℝ) / (2 : ℝ) ^ 112) * ((2 * (ctx.w1DU : ℝ) + (ctx.uQErr : ℝ)) / (2 : ℝ) ^ 112) :=
              mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
          _ = ((ctx.uQErr * (2 * ctx.w1DU + ctx.uQErr) : ℕ) : ℝ) / (2 : ℝ) ^ 112 / (2 : ℝ) ^ 112 := by
              push_cast; ring
          _ ≤ (errU2In : ℝ) / (2 : ℝ) ^ 112 := by
              gcongr
              dsimp only [errU2In]
              rw [div_le_iff₀ (by positivity)]
              have hle := le_div_ceil_mul (ctx.uQErr * (2 * ctx.w1DU + ctx.uQErr)) sf (by dsimp only [sf]; decide : 0 < sf)
              rw [← hsf_eq]
              exact_mod_cast hle
      calc ‖E - Iu‖ * ‖E + Iu‖ / 2048
          ≤ ((errU2In : ℝ) / (2 : ℝ) ^ 112) / 2048 := by gcongr
        _ = (errU2In : ℝ) / 2048 / (2 : ℝ) ^ 112 := by ring
        _ ≤ (((errU2In + 2047) / 2048 : ℕ) : ℝ) / (2 : ℝ) ^ 112 := by
            gcongr
            rw [div_le_iff₀ (by positivity)]
            have hle : errU2In ≤ ((errU2In + 2047) / 2048) * 2048 := by omega_safe
            exact_mod_cast hle
    have hw0_conv' :
        ‖evalLaurentOuterC 64 (unbiasTwosOuter 64 w0Twos) s - ((1 : ℂ) * E * E) / (2048 : ℂ)‖ ≤
          (ew0c : ℝ) / (2 : ℝ) ^ 112 := by
      have ho : w0Twos = (convOuterSeedCPS ctx.dU65 32 ctx.dU65 32 64 false 2048
          (fun g out _ e => (g, out, e))).2.1 :=
        convOuterSeedCPS_proj21 ctx.dU65 32 ctx.dU65 32 64 false 2048
      have he : ew0c = (convOuterSeedCPS ctx.dU65 32 ctx.dU65 32 64 false 2048
          (fun g out _ e => (g, out, e))).2.2 :=
        convOuterSeedCPS_proj222 ctx.dU65 32 ctx.dU65 32 64 false 2048
      rw [ho, he]; exact hw0_conv
    have hprod_bd' : ‖((1 : ℂ) * E * E) / (2048 : ℂ) - (-(outerPeriodicShift s) ^ 2 / 2048 : ℂ)‖ ≤
        (((errU2In + 2047) / 2048 : ℕ) : ℝ) / (2 : ℝ) ^ 112 := by
      rw [hmul_id]; exact hprod_bd
    have htri := (norm_add_le
      (evalLaurentOuterC 64 (unbiasTwosOuter 64 w0Twos) s - ((1 : ℂ) * E * E) / (2048 : ℂ))
      (((1 : ℂ) * E * E) / (2048 : ℂ) - (-(outerPeriodicShift s) ^ 2 / 2048 : ℂ))).trans
      (add_le_add hw0_conv' hprod_bd')
    have hsub : evalLaurentOuterC 64 (unbiasTwosOuter 64 w0Twos) s - (-(outerPeriodicShift s) ^ 2 / 2048 : ℂ) =
        (evalLaurentOuterC 64 (unbiasTwosOuter 64 w0Twos) s - ((1 : ℂ) * E * E) / (2048 : ℂ)) +
        (((1 : ℂ) * E * E) / (2048 : ℂ) - (-(outerPeriodicShift s) ^ 2 / 2048 : ℂ)) := by ring
    rw [← hsub] at htri
    refine htri.trans ?_
    dsimp only [errW0]
    push_cast
    rw [add_div, add_comm]
  set W0 : ℂ := evalLaurentOuterC 64 (unbiasTwosOuter 64 w0Twos) s
  have hw0_sum_pair : sumAbsTwos256CPS mw0 w0Twos (fun g w => (g, w)) = (true, w1W0) := by
    have : w0Abs = (gW0Abs, w1W0) := Prod.mk.eta.symm
    rw [hgW0Abs_ok] at this; exact this
  have htay_ge_nat : 5192296858 ≤ tayRem := by decide
  have htay_inv := outerSeedTaylorLoop_sound s w0Twos mw0 w1W0 errW0 tayRem
    hmw0 htay_ge_nat hw1W0_le hw0_sum_pair hw0_norm hw0_err
  -- Instantiate `htay_inv` at `rem = 10, m = 1, term = sf, mTerm = 0, acc = acc0Twos, errT = 0, sumErrT = 0`!
  have hterm0 : ‖evalLaurentOuterC 0 (unbiasTwosOuter 0 sf) s - W0 ^ (1 - 1) / (((1 - 1).factorial : ℕ) : ℂ)‖ ≤
      ((0 : ℕ) : ℝ) / (2 : ℝ) ^ 112 := by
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
    rw [h1]; simp
  have hacc0 : ‖evalLaurentOuterC 720 (unbiasTwosOuter 720 acc0Twos) s -
      ∑ j ∈ Finset.range 1, W0 ^ j / (j.factorial : ℂ)‖ ≤ ((0 : ℕ) : ℝ) / (2 : ℝ) ^ 112 := by
    have hu0_gen : ∀ (m : ℕ), 2 * m + 1 < 65536 → ∀ j < 2 * m + 1, natLimb 256 (unbiasTwosOuter m 0) j = 2 ^ 254 := by
      intro m hmL j hj
      set L := 2 * m + 1
      have hrep : repLimbMaskStrict L 256 (1 <<< 254) =
          ∑ k ∈ Finset.range L, (2 ^ 254 : ℕ) * (2 ^ 256) ^ k := by
        simpa [Nat.shiftLeft_eq, one_mul] using repLimbMaskStrict_eq_sum L 256 (1 <<< 254)
          hmL (by rw [Nat.shiftLeft_eq, one_mul]; decide)
      have hlt_pow : repLimbMaskStrict L 256 (1 <<< 254) < 2 ^ (L * 256) := by
        rw [hrep]; exact sum_lt_pow_mul 256 L _ (fun _ _ => by decide)
      have hu0_eq : unbiasTwosOuter m 0 =
          ∑ k ∈ Finset.range L, (2 ^ 254 : ℕ) * (2 ^ 256) ^ k := by
        unfold unbiasTwosOuter
        change (0 + repLimbMaskStrict L 256 (1 <<< 254)) &&& ((1 <<< (L * 256)) - 1) = _
        rw [zero_add, Nat.shiftLeft_eq (1 : ℕ) (L * 256), one_mul, nat_and_two_pow_sub_one,
            Nat.mod_eq_of_lt hlt_pow, hrep]
      rw [hu0_eq]
      exact natLimb_sum_of_lt 256 L (fun _ => 2 ^ 254) (fun _ _ => by decide) j hj
    have hu0_limb : ∀ j < 2 * 720 + 1, natLimb 256 (unbiasTwosOuter 720 0) j = 2 ^ 254 :=
      hu0_gen 720 (by decide)
    have hadd0 := addCenteredTwosOuter_eval 720 0 0 sf (by decide) (by decide) (by decide)
      (addCenteredTwos256CPS 720 0 0 sf (fun g r => (g, r))) rfl outerSeedAcc0Guard_ok
      (fun i hi => by
        have hi0 : i = 0 := by omega_safe
        subst hi0
        have hb0 : biasedLimbOuter (unbiasTwosOuter 720 0) 720 = 0 := by
          simp [biasedLimbOuter, hu0_limb 720 (by decide)]
        rw [hb0, zero_add]
        decide)
      (fun idx hidx => by rw [hu0_limb idx hidx]; decide)
      s
    have h0_zero : evalLaurentOuterC 720 (unbiasTwosOuter 720 0) s = 0 := by
      unfold evalLaurentOuterC
      refine Finset.sum_eq_zero fun idx hidx => ?_
      rw [Finset.mem_range] at hidx
      have hb0 : biasedLimbOuter (unbiasTwosOuter 720 0) idx = 0 := by
        simp [biasedLimbOuter, hu0_limb idx hidx]
      simp [hb0]
    rw [hadd0, h0_zero, zero_add]
    simpa using hterm0
  have hunwrap2 := (computeOuterSeedPhiGen_unwrap 32 64 720 10 10 ctx).2
  rw [← computeOuterSeedPhi_eq_gen ctx] at hunwrap2
  obtain ⟨phiRes, hphiRes_eq, hphi0_eq, herrPhi0_eq⟩ := hunwrap2
  rw [hphi0_eq, herrPhi0_eq]
  exact htay_inv 10 1 sf 0 acc0Twos 0 0
    ((mw0 == 64) && gW0 && gW0Abs && decide (w1W0 * 100 ≤ 2 * sf)) (gW0 && gW0Abs)
    (by decide) (by decide) (by decide) hsteps hterm0 hacc0 phiRes hphiRes_eq

end

end TruthMines.RealGrothendieckConstant
