import TruthMines.RealGrothendieckConstant.InnerWaveHermiteModDiff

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

private lemma sum_range_two_mul {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    ∀ m : ℕ,
      (∑ k ∈ Finset.range (2 * m), f k) =
      (∑ r ∈ Finset.range m, f (2 * r)) + (∑ r ∈ Finset.range m, f (2 * r + 1))
  | 0 => by simp
  | m + 1 => by
      have hm : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [hm, Finset.sum_range_succ, Finset.sum_range_succ, sum_range_two_mul f m,
        Finset.sum_range_succ, Finset.sum_range_succ]
      abel

lemma innerFast_l2_step_bound
    (mBuf n errCur etaWit w1N c0Abs treeCS radCoord64 sqEv sqOd uAll uHi512 uLoFwd512 : ℕ)
    (hm_lo : 512 ≤ mBuf)
    (heta_ge : errCur + 1 ≤ etaWit)
    (hw1N_lt : w1N < 2 ^ 71)
    (hw1N_eq : w1N = ∑ i ∈ Finset.range (2 * mBuf + 1), (biasedLimbInner uAll i).natAbs)
    (hcur : ∀ y : ℝ,
      ‖evalLaurentInnerC mBuf uAll y -
        Complex.exp (((((n : ℝ) / 4) * innerPeriodicWave y : ℝ) : ℂ) * Complex.I)‖ ≤
      (errCur : ℝ) / (2 : ℝ) ^ 64)
    (hmodes511 : ∀ idx < 511,
      biasedLimbInner uHi512 idx = biasedLimbInner uAll (mBuf + 1 + idx) ∧
      biasedLimbInner uLoFwd512 idx = biasedLimbInner uAll (mBuf - 1 - idx))
    (htreeCS_eq : treeCS =
      ∑ x ∈ Finset.range 512,
        ((biasedLimbInner uHi512 x + biasedLimbInner uLoFwd512 x).natAbs +
          (biasedLimbInner uHi512 x - biasedLimbInner uLoFwd512 x).natAbs))
    (hrad_def : radCoord64 = ((c0Abs + treeCS) * 65536 + (1 <<< 64) - 1) >>> 64)
    (hsqEv_sound :
      ∑ r ∈ Finset.range 1472,
        (|(innerDiffEv mBuf n uAll uHi512 uLoFwd512 r : ℝ)| / (2 : ℝ) ^ 128 +
          (radCoord64 : ℝ) / (2 : ℝ) ^ 64) ^ 2 ≤
      (sqEv : ℝ) / (2 : ℝ) ^ 128)
    (hsqOd_sound :
      ∑ r ∈ Finset.range 1472,
        (|(innerDiffOd n uHi512 uLoFwd512 r : ℝ)| / (2 : ℝ) ^ 128 +
          (radCoord64 : ℝ) / (2 : ℝ) ^ 64) ^ 2 ≤
      (sqOd : ℝ) / (2 : ℝ) ^ 128)
    (hsqDisc_le : sqEv + sqOd ≤ (etaWit - errCur - 1) ^ 2) :
    (∑ k ∈ Finset.range 2944, ‖innerExactComplex n k - innerQuantComplex n k‖ ^ 2) ≤
      ((etaWit : ℝ) / (2 : ℝ) ^ 64) ^ 2 := by
  obtain ⟨_, _, hgauss_all⟩ := lookupCarrier_certified
  let Wev : ℕ → ℤ := fun idx => biasedLimbInner uHi512 idx + biasedLimbInner uLoFwd512 idx
  let Wod : ℕ → ℤ := fun idx => biasedLimbInner uHi512 idx - biasedLimbInner uLoFwd512 idx
  let H_laur : ℕ → ℂ := hermiteComplexCoeff (evalLaurentInnerC mBuf uAll)
  let T_trunc : ℕ → ℂ := fun k =>
    (Complex.I ^ k) *
      ((((if k = 0 then (biasedLimbInner uAll mBuf : ℝ) / (2 : ℝ) ^ 64 else 0) +
        ∑ idx ∈ Finset.range 511,
          (if k % 2 = 0 then (Wev idx : ℝ) / (2 : ℝ) ^ 64
           else (Wod idx : ℝ) / (2 : ℝ) ^ 64) *
            hermiteGaussMode (((idx + 1 : ℕ) : ℝ) / 8) k : ℝ) : ℂ))
  have hbd1 : (∑ k ∈ Finset.range 2944, ‖innerExactComplex n k - H_laur k‖ ^ 2) ≤
      ((errCur : ℝ) / (2 : ℝ) ^ 64) ^ 2 := by
    let F_ex : ℝ → ℂ := fun y =>
      Complex.exp (((((n : ℝ) / 4) * innerPeriodicWave y : ℝ) : ℂ) * Complex.I)
    have hF_meas : Measurable F_ex := by
      refine Complex.continuous_exp.measurable.comp ?_
      exact (Complex.continuous_ofReal.measurable.comp
        (measurable_const.mul measurable_innerPeriodicWave)).mul_const Complex.I
    have hb := sum_sq_normHermite_complex_sub_le hF_meas
      (measurable_evalLaurentInnerC mBuf uAll)
      (M := 1 + (errCur : ℝ) / (2 : ℝ) ^ 64)
      (η := (errCur : ℝ) / (2 : ℝ) ^ 64)
      (fun y => by
        have h2 : ‖F_ex y‖ = 1 := by dsimp only [F_ex]; exact Complex.norm_exp_ofReal_mul_I _
        have hnn : (0 : ℝ) ≤ (errCur : ℝ) / (2 : ℝ) ^ 64 := by positivity
        linarith)
      (fun y => by rw [norm_sub_rev]; exact hcur y)
      (Finset.range 2944)
    simpa only [innerExactComplex, H_laur, hermiteComplexCoeff, F_ex] using hb
  have hbd2 : (∑ k ∈ Finset.range 2944, ‖H_laur k - T_trunc k‖ ^ 2) ≤
      ((1 : ℝ) / (2 : ℝ) ^ 64) ^ 2 := by
    have hcoord : ∀ k ∈ Finset.range 2944, ‖H_laur k - T_trunc k‖ ≤ 128 / 10 ^ 30 := by
      intro k hk
      have hk_le : k ≤ 2943 := by have := Finset.mem_range.mp hk; omega_safe
      dsimp only [H_laur, T_trunc]
      rw [hermiteComplexCoeff_evalLaurentInnerC, ← mul_sub, norm_mul, norm_pow,
        Complex.norm_I, one_pow, one_mul, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
      set S_in : Finset ℕ := Finset.Icc (mBuf - 511) (mBuf + 511)
      have hS_sub : S_in ⊆ Finset.range (2 * mBuf + 1) := by
        intro idx hidx
        have hi := Finset.mem_Icc.mp hidx
        exact Finset.mem_range.mpr (by omega_safe)
      have hin_eq :
          (∑ idx ∈ S_in,
            ((biasedLimbInner uAll idx : ℝ) / (2 : ℝ) ^ 64) *
              hermiteGaussMode ((((idx : ℤ) - (mBuf : ℤ) : ℤ) : ℝ) / 8) k) =
          (if k = 0 then (biasedLimbInner uAll mBuf : ℝ) / (2 : ℝ) ^ 64 else 0) +
            ∑ j ∈ Finset.range 511,
              (if k % 2 = 0 then (Wev j : ℝ) / (2 : ℝ) ^ 64
               else (Wod j : ℝ) / (2 : ℝ) ^ 64) *
                hermiteGaussMode (((j + 1 : ℕ) : ℝ) / 8) k := by
        have hS_part : S_in =
            insert mBuf
              ((Finset.range 511).image (fun j => mBuf - 1 - j) ∪
                (Finset.range 511).image (fun j => mBuf + 1 + j)) := by
          ext idx
          simp only [S_in, Finset.mem_Icc, Finset.mem_insert, Finset.mem_union,
            Finset.mem_image, Finset.mem_range]
          constructor
          · intro ⟨h1, h2⟩
            by_cases heq : idx = mBuf
            · exact Or.inl heq
            · right
              by_cases hlt : idx < mBuf
              · left; exact ⟨mBuf - 1 - idx, by omega_safe, by omega_safe⟩
              · right; exact ⟨idx - mBuf - 1, by omega_safe, by omega_safe⟩
          · rintro (rfl | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) <;> omega_safe
        have hnot_mem : mBuf ∉
            ((Finset.range 511).image (fun j => mBuf - 1 - j) ∪
              (Finset.range 511).image (fun j => mBuf + 1 + j)) := by
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, not_or]
          constructor <;> rintro ⟨j, hj, heq⟩ <;> omega_safe
        have hdisj : Disjoint
            ((Finset.range 511).image (fun j => mBuf - 1 - j))
            ((Finset.range 511).image (fun j => mBuf + 1 + j)) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          rcases Finset.mem_image.mp hx1 with ⟨j1, hj1, rfl⟩
          rcases Finset.mem_image.mp hx2 with ⟨j2, hj2, heq⟩
          have := Finset.mem_range.mp hj1; omega_safe
        rw [hS_part, Finset.sum_insert hnot_mem, Finset.sum_union hdisj,
          Finset.sum_image (fun a ha b hb h => by
            rw [Finset.mem_coe, Finset.mem_range] at ha hb; omega_safe),
          Finset.sum_image (fun a ha b hb h => by
            rw [Finset.mem_coe, Finset.mem_range] at ha hb; omega_safe), ← Finset.sum_add_distrib]
        congr 1
        · simp only [sub_self, Int.cast_zero, zero_div]
          rcases k with _ | k
          · simp [hermiteGaussMode_zero]
          · simp [hermiteGaussMode_succ]
        · refine Finset.sum_congr rfl fun j hj => ?_
          have hj_lt := Finset.mem_range.mp hj
          obtain ⟨hHi_j, hLo_j⟩ := hmodes511 j hj_lt
          have hm_neg : ((((mBuf - 1 - j : ℕ) : ℤ) - (mBuf : ℤ) : ℤ) : ℝ) / 8 =
              -(((j + 1 : ℕ) : ℝ) / 8) := by
            have : (((mBuf - 1 - j : ℕ) : ℤ) - (mBuf : ℤ)) = -((j + 1 : ℕ) : ℤ) := by omega_safe
            rw [this]; push_cast; ring
          have hm_pos : ((((mBuf + 1 + j : ℕ) : ℤ) - (mBuf : ℤ) : ℤ) : ℝ) / 8 =
              ((j + 1 : ℕ) : ℝ) / 8 := by
            have : (((mBuf + 1 + j : ℕ) : ℤ) - (mBuf : ℤ)) = ((j + 1 : ℕ) : ℤ) := by omega_safe
            rw [this]; push_cast; ring
          rw [hm_neg, hm_pos, hermiteGaussMode_neg, ← hLo_j, ← hHi_j]
          dsimp only [Wev, Wod]
          have hdiv2 : k = 2 * (k / 2) + k % 2 := (Nat.div_add_mod k 2).symm
          rcases Nat.mod_two_eq_zero_or_one k with hm2 | hm2
          · have hpow1 : (-1 : ℝ) ^ k = 1 := by
              rw [hdiv2, hm2, add_zero, pow_mul, neg_one_sq, one_pow]
            rw [hpow1]
            simp only [hm2, ↓reduceIte]; push_cast; ring
          · have hpow1 : (-1 : ℝ) ^ k = -1 := by
              rw [hdiv2, hm2, pow_add, pow_one, pow_mul, neg_one_sq, one_pow, one_mul]
            rw [hpow1]
            simp only [hm2, show ¬(1 = 0) by decide, ↓reduceIte]; push_cast; ring
      rw [← Finset.sum_sdiff hS_sub, hin_eq, add_sub_cancel_right]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm_out : ∀ idx ∈ Finset.range (2 * mBuf + 1) \ S_in,
          |((biasedLimbInner uAll idx : ℝ) / (2 : ℝ) ^ 64) *
            hermiteGaussMode ((((idx : ℤ) - (mBuf : ℤ) : ℤ) : ℝ) / 8) k| ≤
          (((biasedLimbInner uAll idx).natAbs : ℝ) / (2 : ℝ) ^ 64) * (1 / 10 ^ 30) := by
        intro idx hidx
        obtain ⟨_, hnot_in⟩ := Finset.mem_sdiff.mp hidx
        simp only [S_in, Finset.mem_Icc, not_and_or] at hnot_in
        have h64 : (64 : ℝ) ≤ |((((idx : ℤ) - (mBuf : ℤ) : ℤ) : ℝ) / 8)| := by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8), le_div_iff₀ (by norm_num)]
          have hz512 : (512 : ℤ) ≤ |(idx : ℤ) - (mBuf : ℤ)| := by
            rcases hnot_in with h1 | h2
            · rw [abs_of_neg (by omega_safe)]; omega_safe
            · rw [abs_of_nonneg (by omega_safe)]; omega_safe
          have hr512 : (512 : ℝ) ≤ ((|(idx : ℤ) - (mBuf : ℤ)| : ℤ) : ℝ) := by exact_mod_cast hz512
          rw [Int.cast_abs] at hr512
          linarith
        rw [abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ 64),
          ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        exact mul_le_mul_of_nonneg_left (abs_hermiteGaussMode_le_of_ge_64 h64 hk_le) (by positivity)
      refine (Finset.sum_le_sum hterm_out).trans ?_
      rw [← Finset.sum_mul, ← Finset.sum_div]
      have hsub_le :
          (∑ idx ∈ Finset.range (2 * mBuf + 1) \ S_in,
            ((biasedLimbInner uAll idx).natAbs : ℝ)) ≤ (w1N : ℝ) := by
        rw [hw1N_eq]; push_cast
        exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
          (fun _ _ _ => Nat.cast_nonneg _)
      have hw128 : (w1N : ℝ) / (2 : ℝ) ^ 64 ≤ 128 := by
        rw [div_le_iff₀ (by positivity)]
        have : (w1N : ℝ) < ((2 ^ 71 : ℕ) : ℝ) := by exact_mod_cast hw1N_lt
        linarith [show ((2 ^ 71 : ℕ) : ℝ) = 128 * (2 : ℝ) ^ 64 by norm_num]
      calc ((∑ idx ∈ Finset.range (2 * mBuf + 1) \ S_in,
              ((biasedLimbInner uAll idx).natAbs : ℝ)) / (2 : ℝ) ^ 64) * (1 / 10 ^ 30)
          ≤ ((w1N : ℝ) / (2 : ℝ) ^ 64) * (1 / 10 ^ 30) := by gcongr
        _ ≤ 128 * (1 / 10 ^ 30) := by gcongr
        _ = 128 / 10 ^ 30 := by ring
    calc (∑ k ∈ Finset.range 2944, ‖H_laur k - T_trunc k‖ ^ 2)
        ≤ ∑ _ ∈ Finset.range 2944, (128 / 10 ^ 30 : ℝ) ^ 2 :=
          Finset.sum_le_sum fun k hk => pow_le_pow_left₀ (norm_nonneg _) (hcoord k hk) 2
      _ = 2944 * (128 / 10 ^ 30 : ℝ) ^ 2 := by simp [Finset.sum_const]
      _ ≤ ((1 : ℝ) / (2 : ℝ) ^ 64) ^ 2 := by norm_num
  have hbd3 : (∑ k ∈ Finset.range 2944, ‖T_trunc k - innerQuantComplex n k‖ ^ 2) ≤
      (((etaWit - errCur - 1 : ℕ) : ℝ) / (2 : ℝ) ^ 64) ^ 2 := by
    have hrad_ge :
        ((∑ idx ∈ Finset.range 511, (|(Wev idx : ℝ)| + |(Wod idx : ℝ)|)) * 65535) / (2 : ℝ) ^ 128 ≤
          (radCoord64 : ℝ) / (2 : ℝ) ^ 64 := by
      have hcs_le :
          ∑ idx ∈ Finset.range 511, (|(Wev idx : ℝ)| + |(Wod idx : ℝ)|) ≤ ((c0Abs + treeCS : ℕ) : ℝ) := by
        have htree_ge :
            (∑ idx ∈ Finset.range 511,
              ((Wev idx).natAbs + (Wod idx).natAbs)) ≤ treeCS := by
          conv_rhs => rw [htreeCS_eq, show (512 : ℕ) = 511 + 1 from rfl, Finset.sum_range_succ]
          exact Nat.le_add_right _ _
        have htree_r :
            ((∑ idx ∈ Finset.range 511,
              ((Wev idx).natAbs + (Wod idx).natAbs) : ℕ) : ℝ) ≤ (treeCS : ℝ) :=
          by exact_mod_cast htree_ge
        have hterm_eq :
            ∑ idx ∈ Finset.range 511, (|(Wev idx : ℝ)| + |(Wod idx : ℝ)|) =
            ((∑ idx ∈ Finset.range 511, ((Wev idx).natAbs + (Wod idx).natAbs) : ℕ) : ℝ) := by
          rw [Nat.cast_sum]
          refine Finset.sum_congr rfl fun idx _ => ?_
          rw [Nat.cast_add, ← Int.cast_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.abs_eq_natAbs,
            Int.cast_natCast, Int.cast_natCast]
        rw [hterm_eq, Nat.cast_add]
        linarith [Nat.cast_nonneg (α := ℝ) c0Abs]
      rw [hrad_def, nat_shiftRight_eq_div_pow, show (1 <<< 64 : ℕ) = 2 ^ 64 by decide]
      set S_cs := c0Abs + treeCS
      have hceil_nat : S_cs * 65536 ≤ ((S_cs * 65536 + 2 ^ 64 - 1) / 2 ^ 64) * 2 ^ 64 := by
        have hdm := Nat.div_add_mod (S_cs * 65536 + (2 ^ 64 - 1)) (2 ^ 64)
        have hrem := Nat.mod_lt (S_cs * 65536 + (2 ^ 64 - 1)) (by positivity : 0 < 2 ^ 64)
        have heq_add : S_cs * 65536 + 2 ^ 64 - 1 = S_cs * 65536 + (2 ^ 64 - 1) := by omega_safe
        rw [heq_add]; omega_safe
      have hceil_r : (S_cs : ℝ) * 65536 ≤
          (((S_cs * 65536 + 2 ^ 64 - 1) / 2 ^ 64 : ℕ) : ℝ) * (2 : ℝ) ^ 64 := by
        have hcast := Nat.cast_le (α := ℝ).mpr hceil_nat
        rwa [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hcast
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hsum_nn : 0 ≤ ∑ idx ∈ Finset.range 511, (|(Wev idx : ℝ)| + |(Wod idx : ℝ)|) :=
        Finset.sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
      nlinarith [show (2 : ℝ) ^ 64 * (2 : ℝ) ^ 64 = (2 : ℝ) ^ 128 by norm_num]
    have hsplit2944 :
        (∑ k ∈ Finset.range 2944, ‖T_trunc k - innerQuantComplex n k‖ ^ 2) =
        (∑ r ∈ Finset.range 1472, ‖T_trunc (2 * r) - innerQuantComplex n (2 * r)‖ ^ 2) +
        (∑ r ∈ Finset.range 1472, ‖T_trunc (2 * r + 1) - innerQuantComplex n (2 * r + 1)‖ ^ 2) :=
      sum_range_two_mul (fun k => ‖T_trunc k - innerQuantComplex n k‖ ^ 2) 1472
    have hev_pt : ∀ r ∈ Finset.range 1472,
        ‖T_trunc (2 * r) - innerQuantComplex n (2 * r)‖ ≤
          |(innerDiffEv mBuf n uAll uHi512 uLoFwd512 r : ℝ)| / (2 : ℝ) ^ 128 +
            (radCoord64 : ℝ) / (2 : ℝ) ^ 64 := by
      intro r hr
      have hr_lt := Finset.mem_range.mp hr
      dsimp only [T_trunc, innerQuantComplex, innerQuantEven]
      have hev_mod : (2 * r) % 2 = 0 := by omega_safe
      have hdiv2 : (2 * r) / 2 = r := by omega_safe
      have h2r0 : (2 * r = 0) ↔ (r = 0) := by omega_safe
      have hI_pow : (Complex.I : ℂ) ^ (2 * r) = (((-1 : ℝ) ^ r : ℝ) : ℂ) := by
        rw [pow_mul, Complex.I_sq]; push_cast; rfl
      simp only [hev_mod, hdiv2, h2r0, ↓reduceIte, hI_pow]
      have hfactor_sign :
          (((-1 : ℝ) ^ r : ℝ) : ℂ) *
            ((((if r = 0 then (biasedLimbInner uAll mBuf : ℝ) / (2 : ℝ) ^ 64 else 0) +
              ∑ idx ∈ Finset.range 511,
                ((Wev idx : ℝ) / (2 : ℝ) ^ 64) *
                  hermiteGaussMode (((idx + 1 : ℕ) : ℝ) / 8) (2 * r) : ℝ) : ℂ)) -
            (((packed36Coeff (allInnerEvenRows36.getD n 0) r : ℝ) / (2 : ℝ) ^ 32 : ℝ) : ℂ) =
          (((-1 : ℝ) ^ r : ℝ) : ℂ) *
            (((((if r = 0 then (biasedLimbInner uAll mBuf : ℝ) / (2 : ℝ) ^ 64 else 0) +
              ∑ idx ∈ Finset.range 511,
                ((Wev idx : ℝ) / (2 : ℝ) ^ 64) *
                  hermiteGaussMode (((idx + 1 : ℕ) : ℝ) / 8) (2 * r)) -
              (-1 : ℝ) ^ r *
                ((packed36Coeff (allInnerEvenRows36.getD n 0) r : ℝ) / (2 : ℝ) ^ 32) : ℝ) : ℂ)) := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_sub, ← Complex.ofReal_mul]
        congr 1
        have hsq1 : (-1 : ℝ) ^ r * (-1 : ℝ) ^ r = 1 := by
          rw [← mul_pow]; norm_num
        linear_combination
          ((packed36Coeff (allInnerEvenRows36.getD n 0) r : ℝ) / (2 : ℝ) ^ 32) * hsq1
      rw [hfactor_sign, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      have hid :
          ((if r = 0 then (biasedLimbInner uAll mBuf : ℝ) / (2 : ℝ) ^ 64 else 0) +
            ∑ idx ∈ Finset.range 511,
              ((Wev idx : ℝ) / (2 : ℝ) ^ 64) *
                hermiteGaussMode (((idx + 1 : ℕ) : ℝ) / 8) (2 * r)) -
            (-1 : ℝ) ^ r *
              ((packed36Coeff (allInnerEvenRows36.getD n 0) r : ℝ) / (2 : ℝ) ^ 32) =
          (innerDiffEv mBuf n uAll uHi512 uLoFwd512 r : ℝ) / (2 : ℝ) ^ 128 +
            ∑ idx ∈ Finset.range 511,
              ((Wev idx : ℝ) / (2 : ℝ) ^ 64) *
                (hermiteGaussMode (((idx + 1 : ℕ) : ℝ) / 8) (2 * r) -
                  (lookupGaussRowPacked (lookupCarrierEven idx) r : ℝ) / (2 : ℝ) ^ 64) := by
        have hdiff_cast :
            (innerDiffEv mBuf n uAll uHi512 uLoFwd512 r : ℝ) =
              (if r = 0 then (biasedLimbInner uAll mBuf : ℝ) * (2 : ℝ) ^ 64 else 0) +
              (∑ idx ∈ Finset.range 511,
                (Wev idx : ℝ) * (lookupGaussRowPacked (lookupCarrierEven idx) r : ℝ)) -
              (-1 : ℝ) ^ r * (packed36Coeff (allInnerEvenRows36.getD n 0) r : ℝ) * (2 : ℝ) ^ 96 := by
          unfold innerDiffEv
          simp only [Wev, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_neg,
            Int.cast_one, Int.cast_natCast, Int.cast_sum, Int.cast_ite, Int.cast_zero, Int.cast_ofNat]
        rw [hdiff_cast]
        have hc0_r :
            (if r = 0 then (biasedLimbInner uAll mBuf : ℝ) * (2 : ℝ) ^ 64 else 0) / (2 : ℝ) ^ 128 =
            (if r = 0 then (biasedLimbInner uAll mBuf : ℝ) / (2 : ℝ) ^ 64 else 0) := by
          split_ifs <;> ring
        have hsum_r :
            (∑ idx ∈ Finset.range 511,
              (Wev idx : ℝ) * (lookupGaussRowPacked (lookupCarrierEven idx) r : ℝ)) / (2 : ℝ) ^ 128 +
            (∑ idx ∈ Finset.range 511,
              ((Wev idx : ℝ) / (2 : ℝ) ^ 64) *
                (hermiteGaussMode (((idx + 1 : ℕ) : ℝ) / 8) (2 * r) -
                  (lookupGaussRowPacked (lookupCarrierEven idx) r : ℝ) / (2 : ℝ) ^ 64)) =
            ∑ idx ∈ Finset.range 511,
              ((Wev idx : ℝ) / (2 : ℝ) ^ 64) *
                hermiteGaussMode (((idx + 1 : ℕ) : ℝ) / 8) (2 * r) := by
          rw [Finset.sum_div, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun idx _ => by ring
        rw [sub_div, add_div, hc0_r]
        linarith [hsum_r, show ((-1 : ℝ) ^ r * (packed36Coeff (allInnerEvenRows36.getD n 0) r : ℝ) *
            (2 : ℝ) ^ 96) / (2 : ℝ) ^ 128 =
          (-1 : ℝ) ^ r * ((packed36Coeff (allInnerEvenRows36.getD n 0) r : ℝ) / (2 : ℝ) ^ 32) by ring]
      rw [hid]
      refine (abs_add_le _ _).trans ?_
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ 128)]
      gcongr
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ hrad_ge)
      rw [Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_le_sum fun idx hidx => ?_
      have hi := Finset.mem_range.mp hidx
      have hg_err := (hgauss_all idx hi).2.2.2.2.2.2.1 r hr_lt
      rw [abs_sub_comm] at hg_err
      rw [abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ 64)]
      calc (|(Wev idx : ℝ)| / (2 : ℝ) ^ 64) *
            |hermiteGaussMode (((idx + 1 : ℕ) : ℝ) / 8) (2 * r) -
              (lookupGaussRowPacked (lookupCarrierEven idx) r : ℝ) / (2 : ℝ) ^ 64|
          ≤ (|(Wev idx : ℝ)| / (2 : ℝ) ^ 64) * (65535 / (2 : ℝ) ^ 64) :=
            mul_le_mul_of_nonneg_left hg_err (by positivity)
        _ ≤ ((|(Wev idx : ℝ)| + |(Wod idx : ℝ)|) * 65535) / (2 : ℝ) ^ 128 := by
            linarith [show (|(Wev idx : ℝ)| / (2 : ℝ) ^ 64) * (65535 / (2 : ℝ) ^ 64) =
              (|(Wev idx : ℝ)| * 65535) / (2 : ℝ) ^ 128 by ring,
              show (0 : ℝ) ≤ (|(Wod idx : ℝ)| * 65535) / (2 : ℝ) ^ 128 by positivity]
    have hod_pt : ∀ r ∈ Finset.range 1472,
        ‖T_trunc (2 * r + 1) - innerQuantComplex n (2 * r + 1)‖ ≤
          |(innerDiffOd n uHi512 uLoFwd512 r : ℝ)| / (2 : ℝ) ^ 128 +
            (radCoord64 : ℝ) / (2 : ℝ) ^ 64 := by
      intro r hr
      have hr_lt := Finset.mem_range.mp hr
      dsimp only [T_trunc, innerQuantComplex, innerQuantOdd]
      have hod_mod : (2 * r + 1) % 2 ≠ 0 := by omega_safe
      have hdiv2 : (2 * r + 1) / 2 = r := by omega_safe
      have hne0 : 2 * r + 1 ≠ 0 := by omega_safe
      have hI_pow : (Complex.I : ℂ) ^ (2 * r + 1) = Complex.I * (((-1 : ℝ) ^ r : ℝ) : ℂ) := by
        rw [pow_add, pow_one, pow_mul, Complex.I_sq]; push_cast; ring
      simp only [hod_mod, hdiv2, hne0, ↓reduceIte, zero_add, hI_pow]
      have hfactor_sign :
          (Complex.I * (((-1 : ℝ) ^ r : ℝ) : ℂ)) *
            (((∑ idx ∈ Finset.range 511,
              ((Wod idx : ℝ) / (2 : ℝ) ^ 64) *
                hermiteGaussMode (((idx + 1 : ℕ) : ℝ) / 8) (2 * r + 1) : ℝ) : ℂ)) -
            Complex.I * (((packed36Coeff (allInnerOddRows36.getD n 0) r : ℝ) / (2 : ℝ) ^ 32 : ℝ) : ℂ) =
          (Complex.I * (((-1 : ℝ) ^ r : ℝ) : ℂ)) *
            ((((∑ idx ∈ Finset.range 511,
              ((Wod idx : ℝ) / (2 : ℝ) ^ 64) *
                hermiteGaussMode (((idx + 1 : ℕ) : ℝ) / 8) (2 * r + 1)) -
              (-1 : ℝ) ^ r *
                ((packed36Coeff (allInnerOddRows36.getD n 0) r : ℝ) / (2 : ℝ) ^ 32) : ℝ) : ℂ)) := by
        rw [mul_assoc Complex.I, mul_assoc Complex.I, ← mul_sub Complex.I,
          ← Complex.ofReal_mul, ← Complex.ofReal_sub, ← Complex.ofReal_mul]
        congr 2
        have hsq1 : (-1 : ℝ) ^ r * (-1 : ℝ) ^ r = 1 := by
          rw [← mul_pow]; norm_num
        linear_combination
          ((packed36Coeff (allInnerOddRows36.getD n 0) r : ℝ) / (2 : ℝ) ^ 32) * hsq1
      rw [hfactor_sign, norm_mul, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_pow, abs_neg, abs_one, one_pow, one_mul]
      have hid :
          (∑ idx ∈ Finset.range 511,
            ((Wod idx : ℝ) / (2 : ℝ) ^ 64) *
              hermiteGaussMode (((idx + 1 : ℕ) : ℝ) / 8) (2 * r + 1)) -
            (-1 : ℝ) ^ r *
              ((packed36Coeff (allInnerOddRows36.getD n 0) r : ℝ) / (2 : ℝ) ^ 32) =
          (innerDiffOd n uHi512 uLoFwd512 r : ℝ) / (2 : ℝ) ^ 128 +
            ∑ idx ∈ Finset.range 511,
              ((Wod idx : ℝ) / (2 : ℝ) ^ 64) *
                (hermiteGaussMode (((idx + 1 : ℕ) : ℝ) / 8) (2 * r + 1) -
                  (lookupGaussRowPacked (lookupCarrierOdd idx) r : ℝ) / (2 : ℝ) ^ 64) := by
        have hdiff_cast :
            (innerDiffOd n uHi512 uLoFwd512 r : ℝ) =
              (∑ idx ∈ Finset.range 511,
                (Wod idx : ℝ) * (lookupGaussRowPacked (lookupCarrierOdd idx) r : ℝ)) -
              (-1 : ℝ) ^ r * (packed36Coeff (allInnerOddRows36.getD n 0) r : ℝ) * (2 : ℝ) ^ 96 := by
          unfold innerDiffOd
          simp only [Wod, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_neg,
            Int.cast_one, Int.cast_natCast, Int.cast_sum, Int.cast_ofNat]
        rw [hdiff_cast]
        have hsum_r :
            (∑ idx ∈ Finset.range 511,
              (Wod idx : ℝ) * (lookupGaussRowPacked (lookupCarrierOdd idx) r : ℝ)) / (2 : ℝ) ^ 128 +
            (∑ idx ∈ Finset.range 511,
              ((Wod idx : ℝ) / (2 : ℝ) ^ 64) *
                (hermiteGaussMode (((idx + 1 : ℕ) : ℝ) / 8) (2 * r + 1) -
                  (lookupGaussRowPacked (lookupCarrierOdd idx) r : ℝ) / (2 : ℝ) ^ 64)) =
            ∑ idx ∈ Finset.range 511,
              ((Wod idx : ℝ) / (2 : ℝ) ^ 64) *
                hermiteGaussMode (((idx + 1 : ℕ) : ℝ) / 8) (2 * r + 1) := by
          rw [Finset.sum_div, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun idx _ => by ring
        rw [sub_div]
        linarith [hsum_r, show ((-1 : ℝ) ^ r * (packed36Coeff (allInnerOddRows36.getD n 0) r : ℝ) *
            (2 : ℝ) ^ 96) / (2 : ℝ) ^ 128 =
          (-1 : ℝ) ^ r * ((packed36Coeff (allInnerOddRows36.getD n 0) r : ℝ) / (2 : ℝ) ^ 32) by ring]
      rw [hid]
      refine (abs_add_le _ _).trans ?_
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ 128)]
      gcongr
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ hrad_ge)
      rw [Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_le_sum fun idx hidx => ?_
      have hi := Finset.mem_range.mp hidx
      have hg_err := (hgauss_all idx hi).2.2.2.2.2.2.2 r hr_lt
      rw [abs_sub_comm] at hg_err
      rw [abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ 64)]
      calc (|(Wod idx : ℝ)| / (2 : ℝ) ^ 64) *
            |hermiteGaussMode (((idx + 1 : ℕ) : ℝ) / 8) (2 * r + 1) -
              (lookupGaussRowPacked (lookupCarrierOdd idx) r : ℝ) / (2 : ℝ) ^ 64|
          ≤ (|(Wod idx : ℝ)| / (2 : ℝ) ^ 64) * (65535 / (2 : ℝ) ^ 64) :=
            mul_le_mul_of_nonneg_left hg_err (by positivity)
        _ ≤ ((|(Wev idx : ℝ)| + |(Wod idx : ℝ)|) * 65535) / (2 : ℝ) ^ 128 := by
            linarith [show (|(Wod idx : ℝ)| / (2 : ℝ) ^ 64) * (65535 / (2 : ℝ) ^ 64) =
              (|(Wod idx : ℝ)| * 65535) / (2 : ℝ) ^ 128 by ring,
              show (0 : ℝ) ≤ (|(Wev idx : ℝ)| * 65535) / (2 : ℝ) ^ 128 by positivity]
    rw [hsplit2944]
    have hev_sq :
        (∑ r ∈ Finset.range 1472, ‖T_trunc (2 * r) - innerQuantComplex n (2 * r)‖ ^ 2) ≤
          (sqEv : ℝ) / (2 : ℝ) ^ 128 :=
      (Finset.sum_le_sum fun r hr => pow_le_pow_left₀ (norm_nonneg _) (hev_pt r hr) 2).trans hsqEv_sound
    have hod_sq :
        (∑ r ∈ Finset.range 1472, ‖T_trunc (2 * r + 1) - innerQuantComplex n (2 * r + 1)‖ ^ 2) ≤
          (sqOd : ℝ) / (2 : ℝ) ^ 128 :=
      (Finset.sum_le_sum fun r hr => pow_le_pow_left₀ (norm_nonneg _) (hod_pt r hr) 2).trans hsqOd_sound
    have hdisc_r : ((sqEv : ℝ) + (sqOd : ℝ)) / (2 : ℝ) ^ 128 ≤
        (((etaWit - errCur - 1 : ℕ) : ℝ) / (2 : ℝ) ^ 64) ^ 2 := by
      have hcast : ((sqEv + sqOd : ℕ) : ℝ) ≤ (((etaWit - errCur - 1) ^ 2 : ℕ) : ℝ) :=
        by exact_mod_cast hsqDisc_le
      push_cast at hcast
      rw [div_pow, show ((2 : ℝ) ^ 64) ^ 2 = (2 : ℝ) ^ 128 by norm_num]
      exact div_le_div_of_nonneg_right hcast (by positivity)
    linarith [add_div (sqEv : ℝ) (sqOd : ℝ) ((2 : ℝ) ^ 128)]
  have hbd12 := finset_complex_sq_triangle (Finset.range 2944)
    (innerExactComplex n) H_laur T_trunc (by positivity) (by positivity) hbd1 hbd2
  have hbd13 := finset_complex_sq_triangle (Finset.range 2944)
    (innerExactComplex n) T_trunc (innerQuantComplex n)
    (by positivity) (by positivity) hbd12 hbd3
  have hsum_eta :
      (errCur : ℝ) / (2 : ℝ) ^ 64 + (1 : ℝ) / (2 : ℝ) ^ 64 +
        ((etaWit - errCur - 1 : ℕ) : ℝ) / (2 : ℝ) ^ 64 =
      (etaWit : ℝ) / (2 : ℝ) ^ 64 := by
    have hnat_eq : errCur + 1 + (etaWit - errCur - 1) = etaWit := by omega_safe
    have : ((errCur + 1 + (etaWit - errCur - 1) : ℕ) : ℝ) = (etaWit : ℝ) :=
      by exact_mod_cast hnat_eq
    push_cast at this; rw [← add_div, ← add_div, this]
  rwa [hsum_eta] at hbd13

end

end TruthMines.RealGrothendieckConstant
