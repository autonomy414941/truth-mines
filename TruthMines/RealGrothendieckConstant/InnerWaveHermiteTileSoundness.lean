import TruthMines.RealGrothendieckConstant.InnerWaveHermiteTilePeel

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

lemma expandAlt_sound (st : InnerPowerStage)
    (hexp : st.exp36To192 = mkExpandStrideSteps 11 36 192)
    (heven : st.evenComb192 = repLimbMaskStrict 736 384 ((1 <<< 192) - 1))
    (hodd : st.oddTwo36_192 = (repLimbMaskStrict 736 384 (1 <<< 36)) <<< 192)
    (hrep131 : st.rep1472_192_131 = repLimbMaskStrict 1472 192 (1 <<< 131))
    (hmod : st.mod192Full = 2 ^ (1472 * 192))
    (hmask : st.mask192Full = 2 ^ (1472 * 192) - 1)
    (row36 : ℕ) (hrow : row36 < 2 ^ (1472 * 36)) :
    (((2 ^ (1472 * 192) : ℕ) : ℤ)) ∣
      ((expandAlt36To192 st row36 : ℤ) -
        ∑ r ∈ Finset.range 1472,
          ((-1 : ℤ) ^ r * packed36Coeff row36 r * (2 ^ 96 : ℤ)) *
            ((2 ^ 192 : ℕ) : ℤ) ^ r) := by
  simp (config := { dsimp := false }) only [expandAlt36To192]
  simp (config := { dsimp := false }) only [withStrictNat_eq, hexp, heven, hodd, hrep131, hmod, hmask]
  have hrow2048 : row36 < 2 ^ (2 ^ 11 * 36) :=
    lt_of_lt_of_le hrow (Nat.pow_le_pow_right (by decide) (by decide))
  have hrow_sum := nat_eq_sum_natLimb 36 (2 ^ 11) row36 hrow2048
  have hu192_eq : applyStrideSteps (mkExpandStrideSteps 11 36 192) row36 =
      ∑ r ∈ Finset.range 1472, natLimb 36 row36 r * (2 ^ 192) ^ r := by
    conv_lhs => rw [hrow_sum]
    rw [applyStrideSteps_mkExpandStrideSteps_eq 11 36 192 (by decide) (by decide) (by decide)
      (natLimb 36 row36) (fun i _ => natLimb_lt 36 row36 i)]
    have hsplit : 2 ^ 11 = 1472 + 576 := by decide
    rw [hsplit, Finset.sum_range_add]
    have hz_hi : ∑ x ∈ Finset.range 576,
        natLimb 36 row36 (1472 + x) * (2 ^ 192) ^ (1472 + x) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      have hlt_x : row36 < 2 ^ ((1472 + x) * 36) :=
        lt_of_lt_of_le hrow (Nat.pow_le_pow_right (by decide) (by omega_safe))
      unfold natLimb; rw [Nat.div_eq_of_lt hlt_x, Nat.zero_mod, zero_mul]
    rw [hz_hi, add_zero]
  rw [hu192_eq]
  set u192 := ∑ r ∈ Finset.range 1472, natLimb 36 row36 r * (2 ^ 192) ^ r
  have heven_eq : (u192 &&& repLimbMaskStrict 736 384 ((1 <<< 192) - 1)) =
      ∑ r ∈ Finset.range 1472, (if r % 2 = 0 then natLimb 36 row36 r else 0) * (2 ^ 192) ^ r := by
    rw [repLimbMaskStrict_eq, show (1 <<< 192) - 1 = 2 ^ 192 - 1 by simp [Nat.shiftLeft_eq],
      repLimbMask_eq_sum 736 384 (2 ^ 192 - 1) (by decide) (by decide)]
    have hd_lt : ∀ r < 1472, natLimb 36 row36 r < 2 ^ 192 :=
      fun r _ => lt_of_lt_of_le (natLimb_lt 36 row36 r) (Nat.pow_le_pow_right (by decide) (by decide))
    have hd_ev_lt : ∀ r < 1472, (if r % 2 = 0 then natLimb 36 row36 r else 0) < 2 ^ 192 := by
      intro r hr; by_cases hm : r % 2 = 0
      · simp only [hm, ↓reduceIte]; exact hd_lt r hr
      · simp only [hm, ↓reduceIte]; exact Nat.two_pow_pos 192
    apply Nat.eq_of_testBit_eq
    intro b
    rw [Nat.testBit_and]
    by_cases hb : b < 1472 * 192
    · let r := b / 192
      let k := b % 192
      have hr_lt : r < 1472 := (Nat.div_lt_iff_lt_mul (by decide)).mpr hb
      have hk_lt : k < 192 := Nat.mod_lt b (by decide)
      have hb_eq : b = r * 192 + k := by
        dsimp only [r, k]; rw [Nat.mul_comm]; exact (Nat.div_add_mod b 192).symm
      have hb_384 : r * 192 + k = (r / 2) * 384 + ((r % 2) * 192 + k) := by
        have := Nat.div_add_mod r 2; omega_safe
      rw [hb_eq,
        sum_mul_pow_testBit 192 (by decide) 1472 _ hd_lt r k hk_lt,
        sum_mul_pow_testBit 192 (by decide) 1472 _ hd_ev_lt r k hk_lt]
      rw [hb_384, sum_mul_pow_testBit 384 (by decide) 736 _ (fun _ _ => by decide)
        (r / 2) ((r % 2) * 192 + k) (by omega_safe)]
      have hr2_lt : r / 2 < 736 := by omega_safe
      simp only [hr_lt, hr2_lt, ↓reduceIte, Nat.testBit_two_pow_sub_one]
      rcases Nat.mod_two_eq_zero_or_one r with hm | hm <;> simp [hm, hk_lt]
    · have hge : 1472 * 192 ≤ b := Nat.le_of_not_lt hb
      have hm_lt : (∑ i ∈ Finset.range 736, (2 ^ 192 - 1) * (2 ^ 384) ^ i) < 2 ^ b := by
        have hs736 := sum_lt_pow_mul 384 736 (fun _ => 2 ^ 192 - 1) (fun _ _ => by decide)
        exact lt_of_lt_of_le hs736 (Nat.pow_le_pow_right (by decide) (by omega_safe))
      have hrhs_lt : (∑ r ∈ Finset.range 1472,
          (if r % 2 = 0 then natLimb 36 row36 r else 0) * (2 ^ 192) ^ r) < 2 ^ b :=
        lt_of_lt_of_le (sum_lt_pow_mul 192 1472 _ hd_ev_lt)
          (Nat.pow_le_pow_right (by decide) hge)
      rw [Nat.testBit_lt_two_pow hm_lt, Bool.and_false, Nat.testBit_lt_two_pow hrhs_lt]
  rw [heven_eq]
  set uEven := ∑ r ∈ Finset.range 1472, (if r % 2 = 0 then natLimb 36 row36 r else 0) * (2 ^ 192) ^ r
  have huOdd_eq : u192 - uEven =
      ∑ r ∈ Finset.range 1472, (if r % 2 = 0 then 0 else natLimb 36 row36 r) * (2 ^ 192) ^ r := by
    have hsplit_u : u192 =
        (∑ r ∈ Finset.range 1472, (if r % 2 = 0 then 0 else natLimb 36 row36 r) * (2 ^ 192) ^ r) + uEven := by
      dsimp only [u192, uEven]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => by split_ifs <;> ring
    rw [hsplit_u, Nat.add_sub_cancel]
  have hodd36_eq : ((repLimbMaskStrict 736 384 (1 <<< 36)) <<< 192) =
      ∑ r ∈ Finset.range 1472, (if r % 2 = 0 then 0 else 2 ^ 36) * (2 ^ 192) ^ r := by
    rw [repLimbMaskStrict_eq, show (1 <<< 36 : ℕ) = 2 ^ 36 by simp [Nat.shiftLeft_eq],
      repLimbMask_eq_sum 736 384 (2 ^ 36) (by decide) (by decide), Nat.shiftLeft_eq,
      Finset.sum_mul]
    have hind : ∀ n : ℕ,
        (∑ r ∈ Finset.range (2 * n), (if r % 2 = 0 then 0 else 2 ^ 36) * (2 ^ 192) ^ r) =
        ∑ j ∈ Finset.range n, 2 ^ 36 * (2 ^ 384) ^ j * 2 ^ 192 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
          rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ,
            Finset.sum_range_succ, ih, Finset.sum_range_succ]
          have hev : (2 * n) % 2 = 0 := by omega_safe
          have hod : (2 * n + 1) % 2 = 1 := by omega_safe
          simp only [hev, hod, ↓reduceIte, zero_mul, add_zero, show ¬(1 = 0) by decide]
          refine congrArg (_ + ·) ?_
          calc 2 ^ 36 * (2 ^ 192) ^ (2 * n + 1)
              = 2 ^ 36 * ((2 ^ 192) ^ (2 * n) * 2 ^ 192) := by rw [pow_succ (2 ^ 192) (2 * n)]
            _ = 2 ^ 36 * (2 ^ 384) ^ n * 2 ^ 192 := by
                  rw [pow_mul, ← pow_mul 2 192 2, show 192 * 2 = 384 by rfl, ← mul_assoc]
    exact (hind 736).symm
  have huAlt_eq : uEven + (((repLimbMaskStrict 736 384 (1 <<< 36)) <<< 192) - (u192 - uEven)) =
      ∑ r ∈ Finset.range 1472,
        (if r % 2 = 0 then natLimb 36 row36 r else 2 ^ 36 - natLimb 36 row36 r) * (2 ^ 192) ^ r := by
    rw [huOdd_eq, hodd36_eq]
    have hdiff_sum :
        (∑ r ∈ Finset.range 1472, (if r % 2 = 0 then 0 else 2 ^ 36) * (2 ^ 192) ^ r) =
        (∑ r ∈ Finset.range 1472, (if r % 2 = 0 then 0 else 2 ^ 36 - natLimb 36 row36 r) * (2 ^ 192) ^ r) +
        (∑ r ∈ Finset.range 1472, (if r % 2 = 0 then 0 else natLimb 36 row36 r) * (2 ^ 192) ^ r) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hlt := natLimb_lt 36 row36 r
      split_ifs <;> [ring; (rw [← add_mul, Nat.sub_add_cancel (le_of_lt hlt)])]
    rw [hdiff_sum, Nat.add_sub_cancel]
    dsimp only [uEven]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => by split_ifs <;> ring
  rw [huAlt_eq, nat_and_two_pow_sub_one]
  set uAlt := ∑ r ∈ Finset.range 1472,
    (if r % 2 = 0 then natLimb 36 row36 r else 2 ^ 36 - natLimb 36 row36 r) * (2 ^ 192) ^ r
  have hrep131_sum : repLimbMaskStrict 1472 192 (1 <<< 131) =
      ∑ r ∈ Finset.range 1472, 2 ^ 131 * (2 ^ 192) ^ r := by
    rw [repLimbMaskStrict_eq, show (1 <<< 131 : ℕ) = 2 ^ 131 by simp [Nat.shiftLeft_eq],
      repLimbMask_eq_sum 1472 192 (2 ^ 131) (by decide) (by decide)]
  have hrep_le : repLimbMaskStrict 1472 192 (1 <<< 131) ≤ (uAlt <<< 96) + 2 ^ (1472 * 192) := by
    rw [hrep131_sum]
    exact le_trans (le_of_lt (sum_lt_pow_mul 192 1472 _ (fun _ _ => by decide)))
      (Nat.le_add_left _ _)
  set raw := (uAlt <<< 96) + 2 ^ (1472 * 192) - repLimbMaskStrict 1472 192 (1 <<< 131)
  have hraw_z :
      (raw : ℤ) - ((2 ^ (1472 * 192) : ℕ) : ℤ) =
        ∑ r ∈ Finset.range 1472,
          ((-1 : ℤ) ^ r * packed36Coeff row36 r * (2 ^ 96 : ℤ)) * ((2 ^ 192 : ℕ) : ℤ) ^ r := by
    dsimp only [raw, uAlt]
    rw [Nat.cast_sub hrep_le, Nat.cast_add, Nat.shiftLeft_eq, Finset.sum_mul, hrep131_sum]
    have hcancel : ∀ a b c d : ℤ, a + b - c - d = (a - c) + (b - d) := fun _ _ _ _ => by ring
    rw [hcancel, sub_self, add_zero]
    simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [show ((if r % 2 = 0 then natLimb 36 row36 r else 2 ^ 36 - natLimb 36 row36 r : ℕ) : ℤ) *
        ((2 : ℤ) ^ 192) ^ r * (2 : ℤ) ^ 96 - (2 : ℤ) ^ 131 * ((2 : ℤ) ^ 192) ^ r =
      (((if r % 2 = 0 then natLimb 36 row36 r else 2 ^ 36 - natLimb 36 row36 r : ℕ) : ℤ) * (2 : ℤ) ^ 96 -
        (2 : ℤ) ^ 131) * ((2 : ℤ) ^ 192) ^ r by ring]
    refine congrArg (· * ((2 : ℤ) ^ 192) ^ r) ?_
    rw [packedCoeff_eq_natLimb_inner]
    have hlt := natLimb_lt 36 row36 r
    have hdiv2 : r = 2 * (r / 2) + r % 2 := (Nat.div_add_mod r 2).symm
    rcases Nat.mod_two_eq_zero_or_one r with hm | hm
    · have hneg : (-1 : ℤ) ^ r = 1 := by
        rw [hdiv2, hm, add_zero, pow_mul, neg_one_sq, one_pow]
      rw [hneg]; simp only [hm, ↓reduceIte]; push_cast; ring
    · have hneg : (-1 : ℤ) ^ r = -1 := by
        rw [hdiv2, hm, pow_add, pow_one, pow_mul, neg_one_sq, one_pow, one_mul]
      rw [hneg]; simp only [hm, show ¬(1 = 0) by decide, ↓reduceIte, Nat.cast_sub (le_of_lt hlt)]
      push_cast; ring
  have hmod_def := Int.emod_def (raw : ℤ) ((2 ^ (1472 * 192) : ℕ) : ℤ)
  rw [← hraw_z, Int.natCast_emod]
  refine ⟨1 - (raw : ℤ) / ((2 ^ (1472 * 192) : ℕ) : ℤ), ?_⟩
  linarith

lemma sumSqCeilDiffFast_sound (fst : InnerFastStage)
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
    let res := sumSqCeilDiff192FastCPS fst radCoord64 diffMod (fun g s => (g, s))
    res.1 = true →
      ∑ r ∈ Finset.range 1472,
        (|(D r : ℝ)| / (2 : ℝ) ^ 128 + (radCoord64 : ℝ) / (2 : ℝ) ^ 64) ^ 2 ≤
      (res.2 : ℝ) / (2 : ℝ) ^ 128 := by
  have hst_props :
      fst.base.mod192Full = 2 ^ (1472 * 192) ∧
      fst.base.mask192Full = 2 ^ (1472 * 192) - 1 ∧
      fst.base.bias192Full = repLimbMaskStrict 1472 192 (1 <<< 190) ∧
      fst.base.spec192 = mkSwarSumSpec 1472 192 190 11 ∧
      fst.base.rep1472_192_sfMinus1 = repLimbMaskStrict 1472 192 ((1 <<< 64) - 1) ∧
      fst.base.rep1472_192_mask120 = repLimbMaskStrict 1472 192 ((1 <<< 120) - 1) ∧
      fst.base.rep1472_192_1 = repLimbMaskStrict 1472 192 1 := by
    rcases hbase with h1 | h2
    · rw [h1]; simp (config := { dsimp := false }) only [mkInnerPowerStageCPS, id_eq]
      simp (config := { dsimp := false }) [withStrictNat_eq, mkSwarSumSpecStrict_eq, Nat.shiftLeft_eq]
    · exact h2
  rcases hst_props with ⟨hmod, hmask, hbias, hspec, hsfM1, hmask120, hrep1⟩
  intro res hgOk
  dsimp (config := { iota := false }) only [res] at hgOk ⊢
  simp (config := { dsimp := false }) only [sumSqCeilDiff192FastCPS] at hgOk ⊢
  simp (config := { dsimp := false }) only [withStrictNat_eq, withStrictBool_eq, swarAbsPackedStrict_eq,
    hmask, hbias, hspec, hsfM1, hmask120, hrep1, hrev, hlm, hm40] at hgOk ⊢
  simp (config := { dsimp := false }) only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hgOk
  rcases hgOk with ⟨⟨⟨_, _⟩, hrad_lt⟩, hd64_mask⟩
  have h38 : (1 <<< 38 : ℕ) = 2 ^ 38 := by decide
  rw [h38] at hrad_lt
  have huDiff_eq :
      ((diffMod + repLimbMaskStrict 1472 192 (1 <<< 190)) &&& (2 ^ (1472 * 192) - 1)) =
        ∑ r ∈ Finset.range 1472, (D r + 2 ^ 190).toNat * (2 ^ 192) ^ r := by
    rw [nat_and_two_pow_sub_one]
    have hbias_sum : repLimbMaskStrict 1472 192 (1 <<< 190) =
        ∑ r ∈ Finset.range 1472, 2 ^ 190 * (2 ^ 192) ^ r := by
      rw [repLimbMaskStrict_eq, show (1 <<< 190 : ℕ) = 2 ^ 190 by simp [Nat.shiftLeft_eq],
        repLimbMask_eq_sum 1472 192 (2 ^ 190) (by decide) (by decide)]
    set target := ∑ r ∈ Finset.range 1472, (D r + 2 ^ 190).toNat * (2 ^ 192) ^ r
    have htarget_lt : target < 2 ^ (1472 * 192) := by
      refine sum_lt_pow_mul 192 1472 _ fun r hr => ?_
      have hd := hD_bd r hr
      have := le_abs_self (D r)
      have hlt_z : D r + 2 ^ 190 < (2 ^ 192 : ℤ) := by linarith
      omega_safe
    have hdvd_target : (((2 ^ (1472 * 192) : ℕ) : ℤ)) ∣
        (((diffMod + repLimbMaskStrict 1472 192 (1 <<< 190) : ℕ) : ℤ) - (target : ℤ)) := by
      have htarget_z :
          (target : ℤ) =
            (∑ r ∈ Finset.range 1472, D r * ((2 ^ 192 : ℕ) : ℤ) ^ r) +
              (repLimbMaskStrict 1472 192 (1 <<< 190) : ℤ) := by
        dsimp only [target]; rw [hbias_sum]; push_cast; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hd := hD_bd r (Finset.mem_range.mp hr)
        have := neg_abs_le (D r)
        rw [Int.toNat_of_nonneg (by linarith), add_mul]
      rw [Nat.cast_add, htarget_z, add_sub_add_right_eq_sub]
      exact hD_mod
    have hmod_eq_z :
        (((diffMod + repLimbMaskStrict 1472 192 (1 <<< 190) : ℕ) : ℤ) %
          ((2 ^ (1472 * 192) : ℕ) : ℤ)) = (target : ℤ) := by
      obtain ⟨q, hq⟩ := hdvd_target
      have heq_z : ((diffMod + repLimbMaskStrict 1472 192 (1 <<< 190) : ℕ) : ℤ) =
          (target : ℤ) + ((2 ^ (1472 * 192) : ℕ) : ℤ) * q := by linarith
      rw [heq_z, Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast htarget_lt)]
    rw [← Int.natCast_mod] at hmod_eq_z
    exact_mod_cast hmod_eq_z
  rw [huDiff_eq] at hd64_mask ⊢
  set uDiff := ∑ r ∈ Finset.range 1472, (D r + 2 ^ 190).toNat * (2 ^ 192) ^ r
  have huDiff_limb : ∀ r < 1472, natLimb 192 uDiff r = (D r + 2 ^ 190).toNat := by
    refine natLimb_sum_pow_eq 192 1472 (by decide) _ fun i hi => ?_
    have hd := hD_bd i hi; have := le_abs_self (D i)
    have hlt_z : D i + 2 ^ 190 < (2 ^ 192 : ℤ) := by linarith
    omega_safe
  have huDiff_lt : uDiff < 2 ^ (1472 * 192) := by
    refine sum_lt_pow_mul 192 1472 _ fun i hi => ?_
    have hd := hD_bd i hi; have := le_abs_self (D i)
    have hlt_z : D i + 2 ^ 190 < (2 ^ 192 : ℤ) := by linarith
    omega_safe
  have habsP_eq : swarAbsPacked (mkSwarSumSpec 1472 192 190 11) uDiff =
      ∑ r ∈ Finset.range 1472, (D r).natAbs * (2 ^ 192) ^ r := by
    rw [swarAbsPacked_eq_sum 1472 192 190 11 uDiff (by decide) (by decide) (by decide) huDiff_lt
      (fun i hi => by
        rw [huDiff_limb i hi]
        have hd := hD_bd i hi; have := le_abs_self (D i)
        have hlt_z : D i + 2 ^ 190 < (2 ^ 191 : ℤ) := by linarith
        omega_safe)]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [huDiff_limb r (Finset.mem_range.mp hr)]
    have hd := hD_bd r (Finset.mem_range.mp hr); have := neg_abs_le (D r)
    rw [Int.toNat_of_nonneg (by linarith)]; push_cast; rw [add_sub_cancel_right]
  rw [habsP_eq] at hd64_mask ⊢
  let d64 : ℕ → ℕ := fun r => ((D r).natAbs + (2 ^ 64 - 1)) / 2 ^ 64 + radCoord64
  have hd64P_eq :
      (((((∑ r ∈ Finset.range 1472, (D r).natAbs * (2 ^ 192) ^ r) +
          repLimbMaskStrict 1472 192 ((1 <<< 64) - 1)) >>> 64) &&&
          repLimbMaskStrict 1472 192 ((1 <<< 120) - 1)) +
        repLimbMaskStrict 1472 192 1 * radCoord64) =
      ∑ r ∈ Finset.range 1472, d64 r * (2 ^ 192) ^ r := by
    have hsf_sum : repLimbMaskStrict 1472 192 ((1 <<< 64) - 1) =
        ∑ r ∈ Finset.range 1472, (2 ^ 64 - 1) * (2 ^ 192) ^ r := by
      rw [repLimbMaskStrict_eq, show (1 <<< 64) - 1 = 2 ^ 64 - 1 by decide,
        repLimbMask_eq_sum 1472 192 (2 ^ 64 - 1) (by decide) (by decide)]
    have h1_sum : repLimbMaskStrict 1472 192 1 * radCoord64 =
        ∑ r ∈ Finset.range 1472, radCoord64 * (2 ^ 192) ^ r := by
      rw [repLimbMaskStrict_eq, repLimbMask_eq_sum 1472 192 1 (by decide) (by decide),
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => by ring
    have hadd_sf :
        (∑ r ∈ Finset.range 1472, (D r).natAbs * (2 ^ 192) ^ r) +
          repLimbMaskStrict 1472 192 ((1 <<< 64) - 1) =
        ∑ r ∈ Finset.range 1472, ((D r).natAbs + (2 ^ 64 - 1)) * (2 ^ 192) ^ r := by
      rw [hsf_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => (add_mul _ _ _).symm
    have hlimb_180 : ∀ r < 1472, (D r).natAbs + (2 ^ 64 - 1) < 2 ^ 181 := by
      intro r hr
      have hd := hD_bd r hr
      rw [← Int.natCast_natAbs] at hd
      have hna : (D r).natAbs < 2 ^ 180 := by exact_mod_cast hd
      omega_safe
    have hshr_mask :
        (((∑ r ∈ Finset.range 1472, ((D r).natAbs + (2 ^ 64 - 1)) * (2 ^ 192) ^ r) >>> 64) &&&
          repLimbMaskStrict 1472 192 ((1 <<< 120) - 1)) =
        ∑ r ∈ Finset.range 1472, (((D r).natAbs + (2 ^ 64 - 1)) / 2 ^ 64) * (2 ^ 192) ^ r := by
      -- Notice `mask120 = mask128 &&& mask120`, and `q_r < 2^117 < 2^120`!
      have h128 := swarParallelShr_eq_sum 1472 192 64 (by decide) (by decide)
        (fun r => (D r).natAbs + (2 ^ 64 - 1))
        (fun r hr => lt_of_lt_of_le (hlimb_180 r hr) (Nat.pow_le_pow_right (by decide) (by decide)))
      dsimp only at h128
      have hmask_sub : repLimbMaskStrict 1472 192 ((1 <<< 120) - 1) =
          repLimbMask 1472 192 (2 ^ (192 - 64) - 1) &&&
            repLimbMaskStrict 1472 192 ((1 <<< 120) - 1) := by
        rw [repLimbMaskStrict_eq, show (1 <<< 120) - 1 = 2 ^ 120 - 1 by simp [Nat.shiftLeft_eq],
          repLimbMask_eq_sum 1472 192 (2 ^ 120 - 1) (by decide) (by decide),
          repLimbMask_eq_sum 1472 192 (2 ^ (192 - 64) - 1) (by decide) (by decide)]
        apply Nat.eq_of_testBit_eq
        intro b
        rw [Nat.testBit_and]
        by_cases hb : b < 1472 * 192
        · let r := b / 192; let k := b % 192
          have hr_lt : r < 1472 := (Nat.div_lt_iff_lt_mul (by decide)).mpr hb
          have hk_lt : k < 192 := Nat.mod_lt b (by decide)
          have hb_eq : b = r * 192 + k := by
            dsimp only [r, k]; rw [Nat.mul_comm]; exact (Nat.div_add_mod b 192).symm
          rw [hb_eq,
            sum_mul_pow_testBit 192 (by decide) 1472 _ (fun _ _ => by decide) r k hk_lt,
            sum_mul_pow_testBit 192 (by decide) 1472 _ (fun _ _ => by decide) r k hk_lt]
          simp only [hr_lt, ↓reduceIte, Nat.testBit_two_pow_sub_one]
          by_cases hk120 : k < 120
          · have hk128 : k < 192 - 64 := by omega_safe
            simp [hk120, hk128]
          · simp [hk120]
        · have hge := Nat.le_of_not_lt hb
          have hlt2 : (∑ i ∈ Finset.range 1472, (2 ^ 120 - 1) * (2 ^ 192) ^ i) < 2 ^ b :=
            lt_of_lt_of_le (sum_lt_pow_mul 192 1472 _ (fun _ _ => by decide))
              (Nat.pow_le_pow_right (by decide) hge)
          rw [Nat.testBit_lt_two_pow hlt2, Bool.and_false]
      conv_lhs => rw [hmask_sub, ← Nat.and_assoc, h128]
      rw [repLimbMaskStrict_eq, show (1 <<< 120) - 1 = 2 ^ 120 - 1 by simp [Nat.shiftLeft_eq],
        repLimbMask_eq_sum 1472 192 (2 ^ 120 - 1) (by decide) (by decide)]
      have hq_120 : ∀ r < 1472, ((D r).natAbs + (2 ^ 64 - 1)) / 2 ^ 64 < 2 ^ 120 := by
        intro r hr
        rw [Nat.div_lt_iff_lt_mul (by positivity)]
        exact lt_of_lt_of_le (hlimb_180 r hr) (by norm_num)
      have hq_192 : ∀ r < 1472, ((D r).natAbs + (2 ^ 64 - 1)) / 2 ^ 64 < 2 ^ 192 :=
        fun r hr => lt_of_lt_of_le (hq_120 r hr) (Nat.pow_le_pow_right (by decide) (by decide))
      apply Nat.eq_of_testBit_eq
      intro b
      rw [Nat.testBit_and]
      by_cases hb : b < 1472 * 192
      · let r := b / 192; let k := b % 192
        have hr_lt : r < 1472 := (Nat.div_lt_iff_lt_mul (by decide)).mpr hb
        have hk_lt : k < 192 := Nat.mod_lt b (by decide)
        have hb_eq : b = r * 192 + k := by
          dsimp only [r, k]; rw [Nat.mul_comm]; exact (Nat.div_add_mod b 192).symm
        rw [hb_eq,
          sum_mul_pow_testBit 192 (by decide) 1472 _ hq_192 r k hk_lt,
          sum_mul_pow_testBit 192 (by decide) 1472 _ (fun _ _ => by decide) r k hk_lt]
        simp only [hr_lt, ↓reduceIte, Nat.testBit_two_pow_sub_one]
        by_cases hk120 : k < 120
        · simp [hk120]
        · simp only [hk120, decide_false, Bool.and_false]
          exact (Nat.testBit_lt_two_pow
            (lt_of_lt_of_le (hq_120 r hr_lt)
              (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hk120)))).symm
      · have hge := Nat.le_of_not_lt hb
        have hlt1 : (∑ r ∈ Finset.range 1472,
            (((D r).natAbs + (2 ^ 64 - 1)) / 2 ^ 64) * (2 ^ 192) ^ r) < 2 ^ b :=
          lt_of_lt_of_le (sum_lt_pow_mul 192 1472 _ hq_192)
            (Nat.pow_le_pow_right (by decide) hge)
        rw [Nat.testBit_lt_two_pow hlt1, Bool.false_and]
    rw [hadd_sf, hshr_mask, h1_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => (add_mul _ _ _).symm
  rw [hd64P_eq] at hd64_mask ⊢
  set d64P := ∑ r ∈ Finset.range 1472, d64 r * (2 ^ 192) ^ r
  have hd64_lt192 : ∀ r < 1472, d64 r < 2 ^ 192 := by
    intro r hr
    dsimp only [d64]
    have hd := hD_bd r hr
    rw [← Int.natCast_natAbs] at hd
    have hna : (D r).natAbs < 2 ^ 180 := by exact_mod_cast hd
    have hq : ((D r).natAbs + (2 ^ 64 - 1)) / 2 ^ 64 < 2 ^ 120 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      have h180 : (2 : ℕ) ^ 180 + (2 ^ 64 - 1) ≤ 2 ^ 120 * 2 ^ 64 := by norm_num
      linarith
    have hrad38 : radCoord64 < 2 ^ 38 := hrad_lt
    have h192 : (2 : ℕ) ^ 120 + 2 ^ 38 < 2 ^ 192 := by norm_num
    linarith
  have hd64P_lt : d64P < 2 ^ (1472 * 192) := sum_lt_pow_mul 192 1472 d64 hd64_lt192
  have hd64_lt40 : ∀ r < 1472, d64 r < 2 ^ 40 := by
    intro r hr
    have hlimb := natLimb_sum_pow_eq 192 1472 (by decide) d64 hd64_lt192 r hr
    rw [← hlimb]
    by_contra hge
    have hge' : 2 ^ 40 ≤ natLimb 192 d64P r := Nat.le_of_not_lt hge
    -- Look at the highest set bit `k := Nat.log2 (natLimb 192 d64P r) ∈ [40, 192)`:
    let k := Nat.log2 (natLimb 192 d64P r)
    have hne : natLimb 192 d64P r ≠ 0 := by omega_safe
    have hk_ge : 40 ≤ k := by
      dsimp only [k]; rw [Nat.le_log2 hne]; exact hge'
    have hk_lt : k < 192 := by
      dsimp only [k]
      by_contra hk192
      have h192 : 2 ^ 192 ≤ natLimb 192 d64P r :=
        le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hk192)) (Nat.log2_self_le hne)
      exact not_lt.mpr h192 (natLimb_lt 192 d64P r)
    have htb_true : (natLimb 192 d64P r).testBit k = true := Nat.testBit_log2 hne
    rw [natLimb_testBit_gen 192 d64P r k hk_lt] at htb_true
    have htb_lhs := congrArg (fun x => x.testBit (r * 192 + k)) hd64_mask
    rw [Nat.testBit_and, htb_true, Bool.true_and, repLimbMaskStrict_eq,
      show (1 <<< 40) - 1 = 2 ^ 40 - 1 by decide,
      repLimbMask_eq_sum 1472 192 (2 ^ 40 - 1) (by decide) (by decide),
      sum_mul_pow_testBit 192 (by decide) 1472 _ (fun _ _ => by decide) r k hk_lt] at htb_lhs
    simp only [hr, ↓reduceIte] at htb_lhs
    rw [Nat.testBit_two_pow_sub_one] at htb_lhs
    simp [show ¬(k < 40) by omega_safe] at htb_lhs
  -- Reversed word `d64Rev = ∑ i < 1472, d64 (1471 - i) * (2^192)^i`:
  set d64Rev := applyRev2048To1472_192 mkRev2048Steps192 d64P
  have hd64Rev_eq : d64Rev = ∑ i ∈ Finset.range 1472, d64 (1471 - i) * (2 ^ 192) ^ i := by
    have hd64Rev_lt : d64Rev < 2 ^ (1472 * 192) := by
      -- Each of the 11 butterfly steps preserves `< 2^(2048 * 192)`, then `>>> (576 * 192)` gives `< 2^(1472 * 192)`!
      have hgo_lt : ∀ (k v : ℕ), k ≤ 11 → v < 2 ^ (2048 * 192) →
          applyRev2048To1472_192 (mkRev2048Steps192.go k) v < 2 ^ (1472 * 192) := by
        intro k
        induction k with
        | zero =>
            intro v _ hv
            simp only [mkRev2048Steps192.go, applyRev2048To1472_192, nat_shiftRight_eq_div_pow]
            rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add]
            exact hv
        | succ rem ih =>
            intro v hrem hv
            have h2048_eq : 2 ^ (10 + 1) * 192 = 2048 * 192 := by decide
            have hstep := revButterflyOne_sound 10 192 rem v (by decide) (by decide) (by omega_safe)
              (by rw [h2048_eq]; exact hv)
            dsimp (config := { iota := false }) only at hstep
            have hdef : mkRev2048Steps192.go (rem + 1) =
                (repLimbMaskStrict (1 <<< (10 - rem)) (2 * ((1 <<< rem) * 192))
                  ((1 <<< ((1 <<< rem) * 192)) - 1), (1 <<< rem) * 192) ::
                  mkRev2048Steps192.go rem := by
              simp (config := { dsimp := false }) only [mkRev2048Steps192.go, withStrictNat_eq]
            rw [hdef, applyRev2048To1472_192]
            simp (config := { dsimp := false }) only [withStrictNat_eq]
            exact ih _ (by omega_safe) (by rw [← h2048_eq]; exact hstep.1)
      exact hgo_lt 11 d64P (le_refl 11)
        (lt_of_lt_of_le hd64P_lt (Nat.pow_le_pow_right (by decide) (by decide)))
    rw [nat_eq_sum_natLimb 192 1472 d64Rev hd64Rev_lt]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_lt := Finset.mem_range.mp hi
    rw [applyRevInnerHermite_eq d64P i hd64P_lt hi_lt,
      natLimb_sum_pow_eq 192 1472 (by decide) d64 hd64_lt192 (1471 - i) (by omega_safe)]
  have hdot_eq :
      (((d64P * d64Rev) >>> (1471 * 192)) &&& (2 ^ 192 - 1)) =
        ∑ r ∈ Finset.range 1472, (d64 r) ^ 2 := by
    have hlimb : (((d64P * d64Rev) >>> (1471 * 192)) &&& (2 ^ 192 - 1)) =
        natLimb 192 (d64Rev * d64P) 1471 := by
      unfold natLimb
      rw [mul_comm d64P d64Rev, nat_and_two_pow_sub_one, nat_shiftRight_eq_div_pow]
    rw [hlimb, hd64Rev_eq]
    have hAB : ∀ i < 1472, ∀ j < 1472, d64 i * d64 j < 2 ^ (192 - 11) := by
      intro i hi j hj
      calc d64 i * d64 j < 2 ^ 40 * 2 ^ 40 := Nat.mul_lt_mul'' (hd64_lt40 i hi) (hd64_lt40 j hj)
        _ < 2 ^ (192 - 11) := by decide
    rw [kroneckerRevDot_eq 1472 11 192 (by decide) (by decide) (by decide) d64 d64 hAB]
    refine Finset.sum_congr rfl fun r _ => (sq (d64 r)).symm
  rw [hdot_eq, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_le_sum fun r hr => ?_
  have hceil_le : |(D r : ℝ)| / (2 : ℝ) ^ 128 + (radCoord64 : ℝ) / (2 : ℝ) ^ 64 ≤
      (d64 r : ℝ) / (2 : ℝ) ^ 64 := by
    dsimp only [d64]
    have hna_eq : |(D r : ℝ)| = ((D r).natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hdiv_ceil : (D r).natAbs ≤ (((D r).natAbs + (2 ^ 64 - 1)) / 2 ^ 64) * 2 ^ 64 := by
      have hrem := Nat.mod_lt ((D r).natAbs + (2 ^ 64 - 1)) (by positivity : 0 < 2 ^ 64)
      have hdm := Nat.div_add_mod ((D r).natAbs + (2 ^ 64 - 1)) (2 ^ 64)
      omega_safe
    have hdiv_real : ((D r).natAbs : ℝ) ≤
        ((((D r).natAbs + (2 ^ 64 - 1)) / 2 ^ 64 : ℕ) : ℝ) * (2 : ℝ) ^ 64 := by
      have hcast : ((D r).natAbs : ℝ) ≤
          (((((D r).natAbs + (2 ^ 64 - 1)) / 2 ^ 64) * 2 ^ 64 : ℕ) : ℝ) :=
        Nat.cast_le.mpr hdiv_ceil
      rwa [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hcast
    rw [hna_eq, Nat.cast_add, add_div]
    refine add_le_add ?_ le_rfl
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hpow : (2 : ℝ) ^ 64 * (2 : ℝ) ^ 64 = (2 : ℝ) ^ 128 := by norm_num
    calc ((D r).natAbs : ℝ) * (2 : ℝ) ^ 64
        ≤ ((((D r).natAbs + (2 ^ 64 - 1)) / 2 ^ 64 : ℕ) : ℝ) * (2 : ℝ) ^ 64 * (2 : ℝ) ^ 64 :=
          mul_le_mul_of_nonneg_right hdiv_real (by positivity)
      _ = ((((D r).natAbs + (2 ^ 64 - 1)) / 2 ^ 64 : ℕ) : ℝ) * (2 : ℝ) ^ 128 := by
          rw [mul_assoc, hpow]
  have hsq : (|(D r : ℝ)| / (2 : ℝ) ^ 128 + (radCoord64 : ℝ) / (2 : ℝ) ^ 64) ^ 2 ≤
      ((d64 r : ℝ) / (2 : ℝ) ^ 64) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hceil_le 2
  refine hsq.trans (le_of_eq ?_)
  push_cast; ring

lemma headD_drop_eq_getD (xs : List ℕ) (k : ℕ) :
    (xs.drop k).headD 0 = xs.getD k 0 := by
  induction xs generalizing k with
  | nil => simp [List.getD]
  | cons x xs ih =>
      cases k with
      | zero => simp [List.getD]
      | succ k => simpa [List.getD] using ih k

lemma allInnerRows_lt_pow {n : ℕ} (hn : n < 633) :
    allInnerEvenRows36.getD n 0 < 2 ^ (1472 * 36) ∧
    allInnerOddRows36.getD n 0 < 2 ^ (1472 * 36) := by
  have hsingle : ∀ {evRows odRows : List ℕ},
      checkInnerCarrierNorms evRows odRows = true →
      evRows.length = odRows.length ∧
        ∀ idx < evRows.length,
          evRows.getD idx 0 < 2 ^ (1472 * 36) ∧ odRows.getD idx 0 < 2 ^ (1472 * 36) := by
    intro evRows odRows hok
    simp (config := { dsimp := false }) only [checkInnerCarrierNorms] at hok
    simp (config := { dsimp := false }) only [withStrictNat_eq, Bool.and_eq_true, beq_iff_eq] at hok
    rcases hok with ⟨hlen, hgo⟩
    refine ⟨hlen, ?_⟩
    set absSpec := mkSwarSumSpecStrict 1472 36 35 0
    set cap33Mask := repLimbMaskStrict 1472 36 ((1 <<< 33) - 1)
    set exp36To80 := mkExpandStrideSteps 11 36 80
    set one80 := repLimbMaskStrict 1472 80 1
    set limbMask80 := (1 <<< 80) - 1
    set foldSpec80 := mkSwarSumSpecStrict 1472 80 78 11
    have hlow_lt : ∀ u : ℕ,
        swarSumSqRow36CPS absSpec cap33Mask exp36To80 one80 limbMask80 foldSpec80.folds u
          (fun g _ => g) = true → u < 2 ^ (1472 * 36) := by
      intro u hg
      simp (config := { dsimp := false }) only [swarSumSqRow36CPS] at hg
      simp (config := { dsimp := false }) only [withStrictNat_eq, withStrictBool_eq] at hg
      -- `buildQuads 8 []` simply evaluates its continuation on a concrete 8-element list:
      have hbq : ∀ (mkP : ℕ → ℕ) (j : ℕ) (ac : List (ℕ × ℕ × ℕ × ℕ))
          (kf : List (ℕ × ℕ × ℕ × ℕ) → Bool),
          (∃ qs, swarSumSqRow36CPS.buildQuads mkP j ac kf = kf qs) := by
        intro mkP j; induction j with
        | zero => intro ac kf; exact ⟨ac, rfl⟩
        | succ j ih =>
            intro ac kf; simp (config := { dsimp := false }) only [swarSumSqRow36CPS.buildQuads]
            simp (config := { dsimp := false }) only [withStrictNat_eq]; exact ih _ kf
      obtain ⟨qs, hqs⟩ := hbq _ 8 [] _
      rw [hqs] at hg
      simp (config := { dsimp := false }) only [withStrictNat_eq, Bool.and_eq_true, beq_iff_eq] at hg
      have hmask : absSpec.lowMaskK = 2 ^ (1472 * 36) - 1 := by
        dsimp (config := { iota := false }) only [absSpec]; rw [mkSwarSumSpecStrict_eq]; simp (config := { dsimp := false }) only [mkSwarSumSpec]
        rw [repLimbMask_eq_sum 1472 36 ((1 <<< 36) - 1) (by decide) (by decide)]
        have h36 : (1 <<< 36) - 1 = 2 ^ 36 - 1 := by decide
        rw [h36]
        have hgeom : ∀ K : ℕ,
            ∑ i ∈ Finset.range K, (2 ^ 36 - 1) * (2 ^ 36) ^ i = 2 ^ (K * 36) - 1 := by
          intro K; induction K with
          | zero => simp
          | succ K ih =>
              rw [Finset.sum_range_succ, ih]
              have hp : 1 ≤ 2 ^ (K * 36) := Nat.one_le_pow _ _ (by decide)
              have hpow : (2 ^ 36) ^ K = 2 ^ (K * 36) := by
                rw [← pow_mul, Nat.mul_comm]
              have hstep : 2 ^ ((K + 1) * 36) = 2 ^ (K * 36) * 2 ^ 36 := by
                have h1 : (K + 1) * 36 = K * 36 + 36 := by ring
                rw [h1, pow_add]
              rw [hpow, hstep, Nat.sub_mul, one_mul, Nat.mul_comm (2 ^ 36) (2 ^ (K * 36))]
              have hle : 2 ^ (K * 36) ≤ 2 ^ (K * 36) * 2 ^ 36 :=
                Nat.le_mul_of_pos_right _ (by positivity)
              omega_safe
        exact hgeom 1472
      rw [hmask, nat_and_two_pow_sub_one] at hg
      rw [← hg.1]; exact Nat.mod_lt u (Nat.two_pow_pos _)
    have hwalk : ∀ (es os : List ℕ), es.length = os.length →
        checkInnerCarrierNorms.go (1 <<< 64) absSpec cap33Mask exp36To80 one80 limbMask80
          foldSpec80 es os = true →
        ∀ idx < es.length, es.getD idx 0 < 2 ^ (1472 * 36) ∧ os.getD idx 0 < 2 ^ (1472 * 36) := by
      intro es; induction es with
      | nil => intro _ _ _ idx hidx; simp at hidx
      | cons he hes ih =>
          intro os hlo hchk idx hidx
          rcases os with _ | ⟨ho, hos⟩
          · simp at hlo
          · simp (config := { dsimp := false }) only [checkInnerCarrierNorms.go] at hchk
            rw [swarSumSqRowInnerCPS_eta] at hchk
            set gE := swarSumSqRow36CPS absSpec cap33Mask exp36To80 one80 limbMask80
              foldSpec80.folds he (fun g _ => g)
            set sqE := swarSumSqRow36CPS absSpec cap33Mask exp36To80 one80 limbMask80
              foldSpec80.folds he (fun _ s => s)
            rw [swarSumSqRowInnerCPS_eta] at hchk
            set gO := swarSumSqRow36CPS absSpec cap33Mask exp36To80 one80 limbMask80
              foldSpec80.folds ho (fun g _ => g)
            set sqO := swarSumSqRow36CPS absSpec cap33Mask exp36To80 one80 limbMask80
              foldSpec80.folds ho (fun _ s => s)
            by_cases hcond : (gE && gO && decide (sqE + sqO ≤ 1 <<< 64)) = true
            · simp only [hcond, ↓reduceIte] at hchk
              simp only [Bool.and_eq_true] at hcond
              rcases idx with _ | idx
              · exact ⟨hlow_lt he hcond.1.1, hlow_lt ho hcond.1.2⟩
              · exact ih hos (Nat.succ.inj hlo) hchk idx (Nat.lt_of_succ_lt_succ hidx)
            · simp (config := { dsimp := false }) only [hcond, Bool.false_eq_true, ↓reduceIte] at hchk
    exact hwalk evRows odRows hlen hgo
  let P36 : ℕ → ℕ → Prop := fun a b => a < 2 ^ (1472 * 36) ∧ b < 2 ^ (1472 * 36)
  have hall := pair_list_bound_append (P := P36)
    (pair_list_bound_append (P := P36)
      (pair_list_bound_append (P := P36)
        (pair_list_bound_append (P := P36) (hsingle innerFundamentalNorms_ok)
          (hsingle innerLowerCarrierNorms_ok))
        (hsingle innerCentralCarrierNorms_ok))
      (hsingle innerUpperCarrierNorms_ok))
    (hsingle innerEvanescentNorms_ok)
  rw [hev_append_eq_allInnerEvenRows36, hod_append_eq_allInnerOddRows36] at hall
  have hlen_ev : allInnerEvenRows36.length = 633 := innerStaticHeader_facts.2.2.2.2.1
  exact hall.2 n (hlen_ev.symm ▸ hn)

lemma liftInnerStageMod_sound (curMod mOld mNew depthL : ℕ)
    (hle : mOld ≤ mNew) (hNew : mNew ≤ 5344) (y : ℝ) :
    let stNew := mkInnerPowerStageCPS mNew depthL innerSeedE1Twos321 id
    evalLaurentInnerC mNew
      (unbiasTwosInner mNew (liftInnerStageMod curMod mOld stNew)) y =
    evalLaurentInnerC mOld (unbiasTwosInner mOld curMod) y := by
  intro stNew
  have hst_fields :
      stNew.mBuf = mNew ∧
      stNew.modL = 2 ^ ((2 * mNew + 1) * 160) ∧
      stNew.maskL = 2 ^ ((2 * mNew + 1) * 160) - 1 ∧
      stNew.biasL = repLimbMaskStrict (2 * mNew + 1) 160 (1 <<< 158) := by
    dsimp (config := { iota := false }) only [stNew]; simp (config := { dsimp := false }) only [mkInnerPowerStageCPS, id_eq]
    simp (config := { dsimp := false }) [withStrictNat_eq, Nat.shiftLeft_eq]
  rcases hst_fields with ⟨hmBuf, hmodL, hmaskL, hbiasL⟩
  simp (config := { dsimp := false }) only [liftInnerStageMod]
  rw [hmBuf]
  by_cases heq : mOld = mNew
  · subst heq; simp
  · have hbeq : (mOld == mNew) = false := beq_eq_false_iff_ne.mpr heq
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, withStrictNat_eq, hmodL, hmaskL, hbiasL]
    set lOld := 2 * mOld + 1
    set lNew := 2 * mNew + 1
    set pad := mNew - mOld
    set uOld := unbiasTwosInner mOld curMod
    have huOld_def : ((curMod + repLimbMaskStrict lOld 160 (1 <<< 158)) &&&
        ((1 <<< (lOld * 160)) - 1)) = uOld := rfl
    rw [huOld_def]
    have huOld_lt : uOld < 2 ^ (lOld * 160) := by
      dsimp (config := { iota := false }) only [uOld]; simp (config := { dsimp := false }) only [unbiasTwosInner]
      rw [show (1 <<< ((2 * mOld + 1) * 160)) - 1 = 2 ^ (lOld * 160) - 1 by
        dsimp only [lOld]; simp [Nat.shiftLeft_eq], nat_and_two_pow_sub_one]
      exact Nat.mod_lt _ (Nat.two_pow_pos _)
    set padBias := repLimbMaskStrict pad 160 (1 <<< 158)
    have hpad_sum : padBias = ∑ i ∈ Finset.range pad, 2 ^ 158 * (2 ^ 160) ^ i := by
      dsimp only [padBias]
      rw [repLimbMaskStrict_eq, show (1 <<< 158 : ℕ) = 2 ^ 158 by simp [Nat.shiftLeft_eq],
        repLimbMask_eq_sum pad 160 (2 ^ 158) (by dsimp only [pad]; omega_safe) (by decide)]
    have hpad_lt : padBias < 2 ^ (pad * 160) := by
      rw [hpad_sum]; exact sum_lt_pow_mul 160 pad _ (fun _ _ => by decide)
    set uNew := padBias + (uOld <<< (pad * 160)) + (padBias <<< ((pad + lOld) * 160))
    let fNew : ℕ → ℕ := fun idx =>
      if idx < pad then 2 ^ 158
      else if idx < pad + lOld then natLimb 160 uOld (idx - pad)
      else 2 ^ 158
    have hfNew_lt : ∀ idx < lNew, fNew idx < 2 ^ 160 := by
      intro idx _; dsimp only [fNew]; split_ifs
      · decide
      · exact natLimb_lt 160 uOld _
      · decide
    have huNew_sum : uNew = ∑ idx ∈ Finset.range lNew, fNew idx * (2 ^ 160) ^ idx := by
      have hlNew_split : lNew = (pad + lOld) + pad := by dsimp only [lNew, lOld, pad]; omega_safe
      rw [hlNew_split, Finset.sum_range_add, Finset.sum_range_add]
      dsimp only [uNew]
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, hpad_sum, nat_eq_sum_natLimb 160 lOld uOld huOld_lt]
      have hs_lo : (∑ i ∈ Finset.range pad, 2 ^ 158 * (2 ^ 160) ^ i) =
          ∑ i ∈ Finset.range pad, fNew i * (2 ^ 160) ^ i :=
        Finset.sum_congr rfl fun i hi => by dsimp only [fNew]; simp [Finset.mem_range.mp hi]
      have hs_mid : (∑ i ∈ Finset.range lOld, natLimb 160 uOld i * (2 ^ 160) ^ i) * 2 ^ (pad * 160) =
          ∑ i ∈ Finset.range lOld, fNew (pad + i) * (2 ^ 160) ^ (pad + i) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi_lt := Finset.mem_range.mp hi
        dsimp only [fNew]
        simp only [show ¬(pad + i < pad) by omega_safe, show pad + i < pad + lOld by omega_safe,
          ↓reduceIte, Nat.add_sub_cancel_left]
        rw [mul_assoc, mul_comm pad 160, pow_mul, ← pow_add, add_comm i pad]
      have hs_hi : (∑ i ∈ Finset.range pad, 2 ^ 158 * (2 ^ 160) ^ i) * 2 ^ ((pad + lOld) * 160) =
          ∑ i ∈ Finset.range pad, fNew (pad + lOld + i) * (2 ^ 160) ^ (pad + lOld + i) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [fNew]
        simp only [show ¬(pad + lOld + i < pad) by omega_safe,
          show ¬(pad + lOld + i < pad + lOld) by omega_safe, ↓reduceIte]
        rw [mul_assoc, mul_comm (pad + lOld) 160, pow_mul, ← pow_add, add_comm i (pad + lOld)]
      rw [hs_mid, hs_hi, hs_lo]
    have huNew_lt : uNew < 2 ^ (lNew * 160) := by
      rw [huNew_sum]; exact sum_lt_pow_mul 160 lNew fNew hfNew_lt
    have hunbias_eq :
        unbiasTwosInner mNew
          (((uNew + 2 ^ (lNew * 160) - repLimbMaskStrict lNew 160 (1 <<< 158)) &&&
            (2 ^ (lNew * 160) - 1))) = uNew := by
      simp (config := { dsimp := false }) only [unbiasTwosInner]
      rw [show (1 <<< ((2 * mNew + 1) * 160)) - 1 = 2 ^ (lNew * 160) - 1 by
        dsimp only [lNew]; simp [Nat.shiftLeft_eq]]
      rw [nat_and_two_pow_sub_one, nat_and_two_pow_sub_one]
      have hbias_lt : repLimbMaskStrict lNew 160 (1 <<< 158) < 2 ^ (lNew * 160) := by
        rw [repLimbMaskStrict_eq, show (1 <<< 158 : ℕ) = 2 ^ 158 by simp [Nat.shiftLeft_eq],
          repLimbMask_eq_sum lNew 160 (2 ^ 158) (by dsimp only [lNew]; omega_safe) (by decide)]
        exact sum_lt_pow_mul 160 lNew _ (fun _ _ => by decide)
      have hmod_add :
          ((uNew + 2 ^ (lNew * 160) - repLimbMaskStrict lNew 160 (1 <<< 158)) % 2 ^ (lNew * 160) +
            repLimbMaskStrict lNew 160 (1 <<< 158)) % 2 ^ (lNew * 160) =
          (uNew + 2 ^ (lNew * 160)) % 2 ^ (lNew * 160) := by
        rw [Nat.mod_add_mod, Nat.sub_add_cancel (le_trans (le_of_lt hbias_lt) (Nat.le_add_left _ _))]
      change ((uNew + 2 ^ (lNew * 160) - repLimbMaskStrict lNew 160 (1 <<< 158)) % 2 ^ (lNew * 160) +
        repLimbMaskStrict lNew 160 (1 <<< 158)) % 2 ^ (lNew * 160) = uNew
      rw [hmod_add, Nat.add_mod_right, Nat.mod_eq_of_lt huNew_lt]
    rw [hunbias_eq]
    unfold evalLaurentInnerC
    have hlNew_split : 2 * mNew + 1 = (pad + lOld) + pad := by dsimp only [lOld, pad]; omega_safe
    rw [hlNew_split, Finset.sum_range_add, Finset.sum_range_add]
    have hlimb_uNew : ∀ idx < lNew, natLimb 160 uNew idx = fNew idx := by
      rw [huNew_sum]; exact natLimb_sum_pow_eq 160 lNew (by decide) fNew hfNew_lt
    have hz_lo : ∑ idx ∈ Finset.range pad,
        ((biasedLimbInner uNew idx : ℝ) / (2 : ℝ) ^ 64 : ℂ) *
          Complex.exp ((((((idx : ℤ) - (mNew : ℤ) : ℤ) : ℝ) / 8) * y : ℝ) * Complex.I) = 0 := by
      refine Finset.sum_eq_zero fun idx hidx => ?_
      have hi := Finset.mem_range.mp hidx
      dsimp only [biasedLimbInner]
      rw [hlimb_uNew idx (by dsimp only [lNew, pad] at hi ⊢; omega_safe)]
      dsimp only [fNew]; simp [hi]
    have hz_hi : ∑ i ∈ Finset.range pad,
        ((biasedLimbInner uNew (pad + lOld + i) : ℝ) / (2 : ℝ) ^ 64 : ℂ) *
          Complex.exp (((((((pad + lOld + i : ℕ) : ℤ) - (mNew : ℤ) : ℤ) : ℝ) / 8) * y : ℝ) * Complex.I) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi_lt := Finset.mem_range.mp hi
      dsimp only [biasedLimbInner]
      rw [hlimb_uNew (pad + lOld + i) (by dsimp only [lNew, lOld, pad] at hi_lt ⊢; omega_safe)]
      dsimp only [fNew]
      simp [show ¬(pad + lOld + i < pad) by omega_safe, show ¬(pad + lOld + i < pad + lOld) by omega_safe]
    rw [hz_lo, zero_add, hz_hi, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_lt := Finset.mem_range.mp hi
    have hlimb_mid : biasedLimbInner uNew (pad + i) = biasedLimbInner uOld i := by
      dsimp only [biasedLimbInner]
      rw [hlimb_uNew (pad + i) (by dsimp only [lNew, lOld, pad] at hi_lt ⊢; omega_safe)]
      dsimp only [fNew]
      simp [show ¬(pad + i < pad) by omega_safe, show pad + i < pad + lOld by omega_safe]
    have hmode_eq : (((pad + i : ℕ) : ℤ) - (mNew : ℤ)) = ((i : ℤ) - (mOld : ℤ)) := by
      dsimp only [pad]; omega_safe
    rw [hlimb_mid, hmode_eq]

lemma finset_complex_sq_triangle {ι : Type*} (S : Finset ι) (F G H : ι → ℂ)
    {e₁ e₂ : ℝ} (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂)
    (h1 : (∑ i ∈ S, ‖F i - G i‖ ^ 2) ≤ e₁ ^ 2)
    (h2 : (∑ i ∈ S, ‖G i - H i‖ ^ 2) ≤ e₂ ^ 2) :
    (∑ i ∈ S, ‖F i - H i‖ ^ 2) ≤ (e₁ + e₂) ^ 2 := by
  have htri : ∀ i ∈ S, ‖F i - H i‖ ^ 2 ≤ (‖F i - G i‖ + ‖G i - H i‖) ^ 2 := by
    intro i _
    have h : ‖F i - H i‖ ≤ ‖F i - G i‖ + ‖G i - H i‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (F i - G i) (G i - H i)
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  refine (Finset.sum_le_sum htri).trans ?_
  have hrew : ∀ i, (‖F i - G i‖ + ‖G i - H i‖) ^ 2 =
      (‖F i - G i‖ - 0) ^ 2 + 2 * ((‖F i - G i‖ - 0) * (0 - (-‖G i - H i‖))) +
        (0 - (-‖G i - H i‖)) ^ 2 := fun _ => by ring
  have hlin := finset_l2_triangle S (fun i => ‖F i - G i‖) (fun _ => 0) (fun i => -‖G i - H i‖)
    he₁ he₂ (by simpa using h1) (by simpa using h2)
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) hlin
  ring

lemma finset_sum_sq_triangle {τ ι : Type*} [DecidableEq τ]
    (T : Finset τ) (S : Finset ι) (X : τ → ι → ℝ) (b : τ → ℝ)
    (hb_nn : ∀ t ∈ T, 0 ≤ b t)
    (hX : ∀ t ∈ T, (∑ i ∈ S, (X t i) ^ 2) ≤ (b t) ^ 2) :
    (∑ i ∈ S, (∑ t ∈ T, X t i) ^ 2) ≤ (∑ t ∈ T, b t) ^ 2 := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T' ha ih =>
      have hb_a : 0 ≤ b a := hb_nn a (Finset.mem_insert_self a T')
      have hb_T' : 0 ≤ ∑ t ∈ T', b t :=
        Finset.sum_nonneg fun t ht => hb_nn t (Finset.mem_insert_of_mem ht)
      have hX_a : (∑ i ∈ S, (X a i - 0) ^ 2) ≤ (b a) ^ 2 := by
        simpa using hX a (Finset.mem_insert_self a T')
      have hX_T' : (∑ i ∈ S, (0 - (-∑ t ∈ T', X t i)) ^ 2) ≤ (∑ t ∈ T', b t) ^ 2 := by
        simpa using ih (fun t ht => hb_nn t (Finset.mem_insert_of_mem ht))
          (fun t ht => hX t (Finset.mem_insert_of_mem ht))
      have htri := finset_l2_triangle S (X a) (fun _ => 0) (fun i => -∑ t ∈ T', X t i)
        hb_a hb_T' hX_a hX_T'
      simpa [Finset.sum_insert ha, sub_neg_eq_add] using htri

lemma innerSeedBase_swar_bound :
    swarGuardOk (mkSwarSumSpec 321 160 158 9) (unbiasTwosInner 160 innerSeedE1Twos321) = true ∧
    swarSumAbs (mkSwarSumSpec 321 160 158 9) (unbiasTwosInner 160 innerSeedE1Twos321) < 2 ^ 66 := by
  decide +kernel


end

end TruthMines.RealGrothendieckConstant
