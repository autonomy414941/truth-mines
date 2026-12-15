import TruthMines.RealGrothendieckConstant.HeadContractionRowDotError

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

open scoped BigOperators Real

namespace TruthMines.RealGrothendieckConstant

noncomputable section

attribute [local irreducible]
  hevFundamentalRows36 hevLowerCarrierRows36 hevCentralCarrierRows36
  hevUpperCarrierRows36 hevEvanescentRows36
  hodFundamentalRows36 hodLowerCarrierRows36 hodCentralCarrierRows36
  hodUpperCarrierRows36 hodEvanescentRows36
  allInnerEvenRows36 allInnerOddRows36
  uePackedRows36 uoPackedRows36 vePackedRows36 voPackedRows36

/-! ### Certified Weighted `L(a)²` Totals for `Ue` and `Uo` -/

/-- Exact `2^32`-scaled row `ℓ¹` magnitude of `outerUeInt` at row `a`. -/
def outerRowAbsEvenInt (a : ℕ) : ℤ :=
  ∑ q ∈ Finset.range 104, |outerUeInt a q|

/-- Exact `2^32`-scaled row `ℓ¹` magnitude of `outerUoInt` at row `a`. -/
def outerRowAbsOddInt (a : ℕ) : ℤ :=
  ∑ q ∈ Finset.range 104, |outerUoInt a q|

/-- Closed finite-integer upper bounds on the unweighted, squared, and degree-weighted row `ℓ¹`
norms of `outerUeInt` and `outerUoInt`, discharged by `certificates/real-grothendieck-constant/`. -/
def OuterRowNormSumsCertified : Prop :=
  (∑ a ∈ Finset.range 1472, outerRowAbsEvenInt a) ≤ 180 * ((2 ^ 32 : ℕ) : ℤ) ∧
  (∑ a ∈ Finset.range 1472, (outerRowAbsEvenInt a) ^ 2) ≤ 30 * ((2 ^ 64 : ℕ) : ℤ) ∧
  (∑ a ∈ Finset.range 1472, ((2 * a : ℕ) : ℤ) * (outerRowAbsEvenInt a) ^ 2) ≤
    14000 * ((2 ^ 64 : ℕ) : ℤ) ∧
  (∑ a ∈ Finset.range 1472, outerRowAbsOddInt a) ≤ 180 * ((2 ^ 32 : ℕ) : ℤ) ∧
  (∑ a ∈ Finset.range 1472, (outerRowAbsOddInt a) ^ 2) ≤ 30 * ((2 ^ 64 : ℕ) : ℤ) ∧
  (∑ a ∈ Finset.range 1472, ((2 * a + 1 : ℕ) : ℤ) * (outerRowAbsOddInt a) ^ 2) ≤
    14000 * ((2 ^ 64 : ℕ) : ℤ)

lemma outerRowNorm_sums_le (hrow : OuterRowNormSumsCertified) :
    (∑ a ∈ Finset.range 1472, outerRowNormEven a) ≤ 180 ∧
    (∑ a ∈ Finset.range 1472, (outerRowNormEven a) ^ 2) ≤ 30 ∧
    (∑ a ∈ Finset.range 1472, ((2 * a : ℕ) : ℝ) * (outerRowNormEven a) ^ 2) ≤ 14000 ∧
    (∑ a ∈ Finset.range 1472, outerRowNormOdd a) ≤ 180 ∧
    (∑ a ∈ Finset.range 1472, (outerRowNormOdd a) ^ 2) ≤ 30 ∧
    (∑ a ∈ Finset.range 1472, ((2 * a + 1 : ℕ) : ℝ) * (outerRowNormOdd a) ^ 2) ≤ 14000 := by
  rcases hrow with ⟨heL, heL2, heW, hoL, hoL2, hoW⟩
  have hcastE : ∀ a, outerRowNormEven a = (outerRowAbsEvenInt a : ℝ) / (2 : ℝ) ^ 32 := by
    intro a
    unfold outerRowNormEven outerUeCoeff outerRowAbsEvenInt outerUeInt
    rw [Int.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ 32), Int.cast_abs]
  have hcastO : ∀ a, outerRowNormOdd a = (outerRowAbsOddInt a : ℝ) / (2 : ℝ) ^ 32 := by
    intro a
    unfold outerRowNormOdd outerUoCoeff outerRowAbsOddInt outerUoInt
    rw [Int.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ 32), Int.cast_abs]
  have h32 : (((2 ^ 32 : ℕ) : ℤ) : ℝ) = (2 : ℝ) ^ 32 := by norm_num
  have h64 : (((2 ^ 64 : ℕ) : ℤ) : ℝ) = (2 : ℝ) ^ 64 := by norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp_rw [hcastE, ← Finset.sum_div, ← Int.cast_sum]
    rw [div_le_iff₀ (by positivity)]
    exact (Int.cast_le.mpr heL).trans_eq (by rw [Int.cast_mul, h32]; norm_num)
  · simp_rw [hcastE, div_pow, ← pow_mul, show 32 * 2 = 64 from rfl, ← Finset.sum_div,
      ← Int.cast_pow, ← Int.cast_sum]
    rw [div_le_iff₀ (by positivity)]
    exact (Int.cast_le.mpr heL2).trans_eq (by rw [Int.cast_mul, h64]; norm_num)
  · have hsum : (∑ a ∈ Finset.range 1472, ((2 * a : ℕ) : ℝ) * (outerRowNormEven a) ^ 2) =
        ((∑ a ∈ Finset.range 1472, ((2 * a : ℕ) : ℤ) * (outerRowAbsEvenInt a) ^ 2 : ℤ) : ℝ) /
          (2 : ℝ) ^ 64 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hcastE, div_pow, ← pow_mul, show 32 * 2 = 64 from rfl, Int.cast_mul, Int.cast_pow,
          Int.cast_natCast, mul_div_assoc]
    rw [hsum, div_le_iff₀ (by positivity)]
    exact (Int.cast_le.mpr heW).trans_eq (by rw [Int.cast_mul, h64]; norm_num)
  · simp_rw [hcastO, ← Finset.sum_div, ← Int.cast_sum]
    rw [div_le_iff₀ (by positivity)]
    exact (Int.cast_le.mpr hoL).trans_eq (by rw [Int.cast_mul, h32]; norm_num)
  · simp_rw [hcastO, div_pow, ← pow_mul, show 32 * 2 = 64 from rfl, ← Finset.sum_div,
      ← Int.cast_pow, ← Int.cast_sum]
    rw [div_le_iff₀ (by positivity)]
    exact (Int.cast_le.mpr hoL2).trans_eq (by rw [Int.cast_mul, h64]; norm_num)
  · have hsum : (∑ a ∈ Finset.range 1472, ((2 * a + 1 : ℕ) : ℝ) * (outerRowNormOdd a) ^ 2) =
        ((∑ a ∈ Finset.range 1472, ((2 * a + 1 : ℕ) : ℤ) * (outerRowAbsOddInt a) ^ 2 : ℤ) : ℝ) /
          (2 : ℝ) ^ 64 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hcastO, div_pow, ← pow_mul, show 32 * 2 = 64 from rfl, Int.cast_mul, Int.cast_pow,
          Int.cast_natCast, mul_div_assoc]
    rw [hsum, div_le_iff₀ (by positivity)]
    exact (Int.cast_le.mpr hoW).trans_eq (by rw [Int.cast_mul, h64]; norm_num)

/-! ### Steps 7 & 9: Mini-Band Truncated `ℓ¹` Error Bound and Weighted Row-Charge Budget -/

lemma outerRowNorm_each_le (hrow : OuterRowNormSumsCertified) {a : ℕ} (ha : a < 1472) :
    outerRowNormEven a ≤ 180 ∧ outerRowNormOdd a ≤ 180 := by
  have hsums := outerRowNorm_sums_le hrow
  refine ⟨?_, ?_⟩
  · exact (Finset.single_le_sum (fun i _ => (outerRowNorm_nonneg i).1)
      (Finset.mem_range.mpr ha)).trans hsums.1
  · exact (Finset.single_le_sum (fun i _ => (outerRowNorm_nonneg i).2)
      (Finset.mem_range.mpr ha)).trans hsums.2.2.2.1

lemma bandIntSeq_err_and_norm (hrow : OuterRowNormSumsCertified) {nLo count a : ℕ} (hcnt : nLo + count ≤ 633) (ha : a < 1472) :
    let SF : ℝ := (2 : ℝ) ^ 54
    let Ka : ℕ := 1472 - a
    seqTruncNorm Ka (fun k => (exactBandPolyEven nLo count a).coeff k) ≤
      (∑ r ∈ Finset.range count, |outerEvenMatrix a (nLo + r)| * (4 * outerRowNormEven a)) ∧
    seqTruncNorm Ka (fun k => (exactBandPolyOdd nLo count a).coeff k) ≤
      (∑ r ∈ Finset.range count, |outerOddMatrix a (nLo + r)| * (4 * outerRowNormOdd a)) ∧
    seqTruncNorm Ka
      (fun k => (bandEvenIntSeq nLo count a k : ℝ) / SF -
        (exactBandPolyEven nLo count a).coeff k) ≤
      (((1472 - a : ℕ) : ℝ) +
        ∑ r ∈ Finset.range count,
          (|outerEvenMatrix a (nLo + r)| * (250000 * outerRowNormEven a + 1472) +
           (4 * outerRowNormEven a + 1))) / SF ∧
    seqTruncNorm Ka
      (fun k => (bandOddIntSeq nLo count a k : ℝ) / SF -
        (exactBandPolyOdd nLo count a).coeff k) ≤
      (((1472 - a : ℕ) : ℝ) +
        ∑ r ∈ Finset.range count,
          (|outerOddMatrix a (nLo + r)| * (250000 * outerRowNormOdd a + 1472) +
           (4 * outerRowNormOdd a + 1))) / SF := by
  intro SF Ka
  have hSF : 0 < SF := by dsimp only [SF]; positivity
  have hSF_nat : ((2 ^ 54 : ℕ) : ℝ) = SF := by dsimp only [SF]; norm_num
  have hKa_le : Ka ≤ 1472 := by dsimp only [Ka]; omega_safe
  obtain ⟨hLE_hi, hLO_hi⟩ := outerRowNorm_each_le hrow ha
  obtain ⟨hLE_nn, hLO_nn⟩ := outerRowNorm_nonneg a
  obtain ⟨hMatE_err, hMatO_err, _, _⟩ := outerMat_err_and_sum_le a
  let PEv (r : ℕ) : Polynomial ℝ :=
    ∑ q ∈ Finset.range 104, Polynomial.C (outerUeCoeff a q) * exactRowVecEven (nLo + r) q
  let POd (r : ℕ) : Polynomial ℝ :=
    ∑ q ∈ Finset.range 104, Polynomial.C (outerUoCoeff a q) * exactRowVecOdd (nLo + r) q
  have hnE : seqTruncNorm Ka (fun k => (exactBandPolyEven nLo count a).coeff k) ≤
      ∑ r ∈ Finset.range count, |outerEvenMatrix a (nLo + r)| * (4 * outerRowNormEven a) := by
    refine (seqTruncNorm_mono hKa_le _).trans ?_
    unfold exactBandPolyEven
    simp_rw [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
    refine (seqTruncNorm_finset_sum_le _ 1472 _).trans ?_
    refine Finset.sum_le_sum fun r hr => ?_
    have hr_lt : nLo + r < 633 := by have := Finset.mem_range.mp hr; omega_safe
    rw [seqTruncNorm_const_mul]
    exact mul_le_mul_of_nonneg_left (rowDotIntSeq_err_and_norm hr_lt).1 (abs_nonneg _)
  have hnO : seqTruncNorm Ka (fun k => (exactBandPolyOdd nLo count a).coeff k) ≤
      ∑ r ∈ Finset.range count, |outerOddMatrix a (nLo + r)| * (4 * outerRowNormOdd a) := by
    refine (seqTruncNorm_mono hKa_le _).trans ?_
    unfold exactBandPolyOdd
    simp_rw [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
    refine (seqTruncNorm_finset_sum_le _ 1472 _).trans ?_
    refine Finset.sum_le_sum fun r hr => ?_
    have hr_lt : nLo + r < 633 := by have := Finset.mem_range.mp hr; omega_safe
    rw [seqTruncNorm_const_mul]
    exact mul_le_mul_of_nonneg_left (rowDotIntSeq_err_and_norm hr_lt).2.1 (abs_nonneg _)
  have heE : seqTruncNorm Ka
      (fun k => (bandEvenIntSeq nLo count a k : ℝ) / SF -
        (exactBandPolyEven nLo count a).coeff k) ≤
      (((1472 - a : ℕ) : ℝ) +
        ∑ r ∈ Finset.range count,
          (|outerEvenMatrix a (nLo + r)| * (250000 * outerRowNormEven a + 1472) +
           (4 * outerRowNormEven a + 1))) / SF := by
    unfold bandEvenIntSeq
    have hfl := seqTruncNorm_intShrFloor_div_sub_le Ka 54
      (fun k => ∑ r ∈ Finset.range count,
        outerMatEvenInt a (nLo + r) * rowDotEvenIntSeq a (nLo + r) k) SF hSF
    have hpre : seqTruncNorm Ka
        (fun k => ((∑ r ∈ Finset.range count,
            outerMatEvenInt a (nLo + r) * rowDotEvenIntSeq a (nLo + r) k : ℤ) : ℝ) /
          (((2 ^ 54 : ℕ) : ℝ) * SF) - (exactBandPolyEven nLo count a).coeff k) ≤
        (∑ r ∈ Finset.range count,
          (|outerEvenMatrix a (nLo + r)| * (250000 * outerRowNormEven a + 1472) +
           (4 * outerRowNormEven a + 1))) / SF := by
      refine (seqTruncNorm_mono hKa_le _).trans ?_
      have hid : ∀ k,
          ((∑ r ∈ Finset.range count,
              outerMatEvenInt a (nLo + r) * rowDotEvenIntSeq a (nLo + r) k : ℤ) : ℝ) /
            (((2 ^ 54 : ℕ) : ℝ) * SF) - (exactBandPolyEven nLo count a).coeff k =
          ∑ r ∈ Finset.range count,
            (((outerMatEvenInt a (nLo + r) : ℝ) / SF) *
              ((rowDotEvenIntSeq a (nLo + r) k : ℝ) / SF - (PEv r).coeff k) +
             ((outerMatEvenInt a (nLo + r) : ℝ) / SF - outerEvenMatrix a (nLo + r)) *
              (PEv r).coeff k) := by
        intro k
        unfold exactBandPolyEven
        dsimp only [PEv]
        rw [hSF_nat, Polynomial.finsetSum_coeff, Int.cast_sum, Finset.sum_div,
            ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Polynomial.coeff_C_mul, Int.cast_mul]
        ring
      simp_rw [hid]
      refine (seqTruncNorm_finset_sum_le _ 1472 _).trans ?_
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun r hr => ?_
      have hr_lt : nLo + r < 633 := by have := Finset.mem_range.mp hr; omega_safe
      obtain ⟨hPr_norm, _, hDr_err, _⟩ := rowDotIntSeq_err_and_norm (a := a) hr_lt
      change seqTruncNorm 1472 (fun k => (PEv r).coeff k) ≤ 4 * outerRowNormEven a at hPr_norm
      change seqTruncNorm 1472
        (fun k => (rowDotEvenIntSeq a (nLo + r) k : ℝ) / SF - (PEv r).coeff k) ≤
        (250000 * outerRowNormEven a + 1472) / SF at hDr_err
      refine (seqTruncNorm_add_le 1472 _ _).trans ?_
      rw [seqTruncNorm_const_mul, seqTruncNorm_const_mul]
      have hM_abs : |(outerMatEvenInt a (nLo + r) : ℝ) / SF| ≤
          |outerEvenMatrix a (nLo + r)| + 1 / SF := by
        have htri := abs_add_le
          ((outerMatEvenInt a (nLo + r) : ℝ) / SF - outerEvenMatrix a (nLo + r))
          (outerEvenMatrix a (nLo + r))
        rw [sub_add_cancel] at htri
        linarith [hMatE_err (nLo + r)]
      have hDr_le_one :
          seqTruncNorm 1472
            (fun k => (rowDotEvenIntSeq a (nLo + r) k : ℝ) / SF - (PEv r).coeff k) ≤ 1 := by
        refine hDr_err.trans ?_
        rw [div_le_one hSF]
        dsimp only [SF]; linarith
      have h1 : |(outerMatEvenInt a (nLo + r) : ℝ) / SF| *
          seqTruncNorm 1472
            (fun k => (rowDotEvenIntSeq a (nLo + r) k : ℝ) / SF - (PEv r).coeff k) ≤
          |outerEvenMatrix a (nLo + r)| * ((250000 * outerRowNormEven a + 1472) / SF) +
            1 / SF := by
        have hm1 := mul_le_mul_of_nonneg_right hM_abs (seqTruncNorm_nonneg 1472 (fun k => (rowDotEvenIntSeq a (nLo + r) k : ℝ) / SF - (PEv r).coeff k))
        rw [add_mul] at hm1
        have hm2 : |outerEvenMatrix a (nLo + r)| *
            seqTruncNorm 1472
              (fun k => (rowDotEvenIntSeq a (nLo + r) k : ℝ) / SF - (PEv r).coeff k) ≤
            |outerEvenMatrix a (nLo + r)| * ((250000 * outerRowNormEven a + 1472) / SF) :=
          mul_le_mul_of_nonneg_left hDr_err (abs_nonneg _)
        have hm3 : (1 / SF) *
            seqTruncNorm 1472
              (fun k => (rowDotEvenIntSeq a (nLo + r) k : ℝ) / SF - (PEv r).coeff k) ≤
            (1 / SF) * 1 :=
          mul_le_mul_of_nonneg_left hDr_le_one (by positivity)
        linarith
      have h2 : |(outerMatEvenInt a (nLo + r) : ℝ) / SF - outerEvenMatrix a (nLo + r)| *
          seqTruncNorm 1472 (fun k => (PEv r).coeff k) ≤
          (1 / SF) * (4 * outerRowNormEven a) :=
        mul_le_mul (hMatE_err (nLo + r)) hPr_norm (seqTruncNorm_nonneg 1472 _) (by positivity)
      have halg : |outerEvenMatrix a (nLo + r)| * ((250000 * outerRowNormEven a + 1472) / SF) +
          1 / SF + (1 / SF) * (4 * outerRowNormEven a) =
          (|outerEvenMatrix a (nLo + r)| * (250000 * outerRowNormEven a + 1472) +
           (4 * outerRowNormEven a + 1)) / SF := by ring
      linarith
    have ht := seqTruncNorm_tri Ka
      (fun k => ((intShrFloor 54
        (∑ r ∈ Finset.range count,
          outerMatEvenInt a (nLo + r) * rowDotEvenIntSeq a (nLo + r) k) : ℤ) : ℝ) / SF)
      (fun k => ((∑ r ∈ Finset.range count,
          outerMatEvenInt a (nLo + r) * rowDotEvenIntSeq a (nLo + r) k : ℤ) : ℝ) /
        (((2 ^ 54 : ℕ) : ℝ) * SF))
      (fun k => (exactBandPolyEven nLo count a).coeff k)
    dsimp only [Ka] at hfl ht ⊢
    rw [add_div]
    linarith
  have heO : seqTruncNorm Ka
      (fun k => (bandOddIntSeq nLo count a k : ℝ) / SF -
        (exactBandPolyOdd nLo count a).coeff k) ≤
      (((1472 - a : ℕ) : ℝ) +
        ∑ r ∈ Finset.range count,
          (|outerOddMatrix a (nLo + r)| * (250000 * outerRowNormOdd a + 1472) +
           (4 * outerRowNormOdd a + 1))) / SF := by
    unfold bandOddIntSeq
    have hfl := seqTruncNorm_intShrFloor_div_sub_le Ka 54
      (fun k => ∑ r ∈ Finset.range count,
        outerMatOddInt a (nLo + r) * rowDotOddIntSeq a (nLo + r) k) SF hSF
    have hpre : seqTruncNorm Ka
        (fun k => ((∑ r ∈ Finset.range count,
            outerMatOddInt a (nLo + r) * rowDotOddIntSeq a (nLo + r) k : ℤ) : ℝ) /
          (((2 ^ 54 : ℕ) : ℝ) * SF) - (exactBandPolyOdd nLo count a).coeff k) ≤
        (∑ r ∈ Finset.range count,
          (|outerOddMatrix a (nLo + r)| * (250000 * outerRowNormOdd a + 1472) +
           (4 * outerRowNormOdd a + 1))) / SF := by
      refine (seqTruncNorm_mono hKa_le _).trans ?_
      have hid : ∀ k,
          ((∑ r ∈ Finset.range count,
              outerMatOddInt a (nLo + r) * rowDotOddIntSeq a (nLo + r) k : ℤ) : ℝ) /
            (((2 ^ 54 : ℕ) : ℝ) * SF) - (exactBandPolyOdd nLo count a).coeff k =
          ∑ r ∈ Finset.range count,
            (((outerMatOddInt a (nLo + r) : ℝ) / SF) *
              ((rowDotOddIntSeq a (nLo + r) k : ℝ) / SF - (POd r).coeff k) +
             ((outerMatOddInt a (nLo + r) : ℝ) / SF - outerOddMatrix a (nLo + r)) *
              (POd r).coeff k) := by
        intro k
        unfold exactBandPolyOdd
        dsimp only [POd]
        rw [hSF_nat, Polynomial.finsetSum_coeff, Int.cast_sum, Finset.sum_div,
            ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Polynomial.coeff_C_mul, Int.cast_mul]
        ring
      simp_rw [hid]
      refine (seqTruncNorm_finset_sum_le _ 1472 _).trans ?_
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun r hr => ?_
      have hr_lt : nLo + r < 633 := by have := Finset.mem_range.mp hr; omega_safe
      obtain ⟨_, hPr_norm, _, hDr_err⟩ := rowDotIntSeq_err_and_norm (a := a) hr_lt
      change seqTruncNorm 1472 (fun k => (POd r).coeff k) ≤ 4 * outerRowNormOdd a at hPr_norm
      change seqTruncNorm 1472
        (fun k => (rowDotOddIntSeq a (nLo + r) k : ℝ) / SF - (POd r).coeff k) ≤
        (250000 * outerRowNormOdd a + 1472) / SF at hDr_err
      refine (seqTruncNorm_add_le 1472 _ _).trans ?_
      rw [seqTruncNorm_const_mul, seqTruncNorm_const_mul]
      have hM_abs : |(outerMatOddInt a (nLo + r) : ℝ) / SF| ≤
          |outerOddMatrix a (nLo + r)| + 1 / SF := by
        have htri := abs_add_le
          ((outerMatOddInt a (nLo + r) : ℝ) / SF - outerOddMatrix a (nLo + r))
          (outerOddMatrix a (nLo + r))
        rw [sub_add_cancel] at htri
        linarith [hMatO_err (nLo + r)]
      have hDr_le_one :
          seqTruncNorm 1472
            (fun k => (rowDotOddIntSeq a (nLo + r) k : ℝ) / SF - (POd r).coeff k) ≤ 1 := by
        refine hDr_err.trans ?_
        rw [div_le_one hSF]
        dsimp only [SF]; linarith
      have h1 : |(outerMatOddInt a (nLo + r) : ℝ) / SF| *
          seqTruncNorm 1472
            (fun k => (rowDotOddIntSeq a (nLo + r) k : ℝ) / SF - (POd r).coeff k) ≤
          |outerOddMatrix a (nLo + r)| * ((250000 * outerRowNormOdd a + 1472) / SF) +
            1 / SF := by
        have hm1 := mul_le_mul_of_nonneg_right hM_abs (seqTruncNorm_nonneg 1472 (fun k => (rowDotOddIntSeq a (nLo + r) k : ℝ) / SF - (POd r).coeff k))
        rw [add_mul] at hm1
        have hm2 : |outerOddMatrix a (nLo + r)| *
            seqTruncNorm 1472
              (fun k => (rowDotOddIntSeq a (nLo + r) k : ℝ) / SF - (POd r).coeff k) ≤
            |outerOddMatrix a (nLo + r)| * ((250000 * outerRowNormOdd a + 1472) / SF) :=
          mul_le_mul_of_nonneg_left hDr_err (abs_nonneg _)
        have hm3 : (1 / SF) *
            seqTruncNorm 1472
              (fun k => (rowDotOddIntSeq a (nLo + r) k : ℝ) / SF - (POd r).coeff k) ≤
            (1 / SF) * 1 :=
          mul_le_mul_of_nonneg_left hDr_le_one (by positivity)
        linarith
      have h2 : |(outerMatOddInt a (nLo + r) : ℝ) / SF - outerOddMatrix a (nLo + r)| *
          seqTruncNorm 1472 (fun k => (POd r).coeff k) ≤
          (1 / SF) * (4 * outerRowNormOdd a) :=
        mul_le_mul (hMatO_err (nLo + r)) hPr_norm (seqTruncNorm_nonneg 1472 _) (by positivity)
      have halg : |outerOddMatrix a (nLo + r)| * ((250000 * outerRowNormOdd a + 1472) / SF) +
          1 / SF + (1 / SF) * (4 * outerRowNormOdd a) =
          (|outerOddMatrix a (nLo + r)| * (250000 * outerRowNormOdd a + 1472) +
           (4 * outerRowNormOdd a + 1)) / SF := by ring
      linarith
    have ht := seqTruncNorm_tri Ka
      (fun k => ((intShrFloor 54
        (∑ r ∈ Finset.range count,
          outerMatOddInt a (nLo + r) * rowDotOddIntSeq a (nLo + r) k) : ℤ) : ℝ) / SF)
      (fun k => ((∑ r ∈ Finset.range count,
          outerMatOddInt a (nLo + r) * rowDotOddIntSeq a (nLo + r) k : ℤ) : ℝ) /
        (((2 ^ 54 : ℕ) : ℝ) * SF))
      (fun k => (exactBandPolyOdd nLo count a).coeff k)
    dsimp only [Ka] at hfl ht ⊢
    rw [add_div]
    linarith
  exact ⟨hnE, hnO, heE, heO⟩

/-- Per-row `SF = 2^54`-scaled perturbation charge for inner wave row `nA < 633`. -/
def rowErrCharge (nA : ℕ) : ℝ :=
  ∑ a ∈ Finset.range 1472,
    ((1001 / 1000) *
      (|outerEvenMatrix a nA| * (250000 * outerRowNormEven a + 1472) +
       |outerOddMatrix a nA| * (250000 * outerRowNormOdd a + 1472) +
       (4 * outerRowNormEven a + 4 * outerRowNormOdd a + 2)) +
     4 * 758 *
      (((2 * a : ℕ) : ℝ) * |outerEvenMatrix a nA| * outerRowNormEven a +
       ((2 * a + 1 : ℕ) : ℝ) * |outerOddMatrix a nA| * outerRowNormOdd a))

lemma realShiftSeq_sub (s : ℕ) (f g : ℕ → ℝ) (k : ℕ) :
    realShiftSeq s f k - realShiftSeq s g k = realShiftSeq s (fun m => f m - g m) k := by
  unfold realShiftSeq
  split_ifs <;> ring

lemma miniBand_truncNorm_err_le (hrow : OuterRowNormSumsCertified) {nLo count : ℕ} (hcnt : nLo + count ≤ 633) :
    seqTruncNorm 1472
      (fun k => (miniBandIntSeq nLo count k : ℝ) / (2 : ℝ) ^ 108 -
        (exactMiniBandPoly nLo count).coeff k) ≤
      (2171000 + ∑ r ∈ Finset.range count, rowErrCharge (nLo + r)) / (2 : ℝ) ^ 54 := by
  set SF : ℝ := (2 : ℝ) ^ 54
  have hSF : 0 < SF := by dsimp only [SF]; positivity
  have h108 : (2 : ℝ) ^ 108 = SF * SF := by dsimp only [SF]; norm_num
  have hid : ∀ k,
      (miniBandIntSeq nLo count k : ℝ) / (2 : ℝ) ^ 108 -
        (exactMiniBandPoly nLo count).coeff k =
      ∑ a ∈ Finset.range 1472,
        (realShiftSeq a
          (fun m =>
            realCauchySeq (fun i => (bandOddIntSeq nLo count a i : ℝ) / SF)
              (fun j => (quantPengPowSeq (2 * a + 1) j : ℝ) / SF) m -
            realCauchySeq (fun i => (exactBandPolyOdd nLo count a).coeff i)
              (fun j => (pengCompressedPoly ^ (2 * a + 1)).coeff j) m) k -
         realShiftSeq a
          (fun m =>
            realCauchySeq (fun i => (bandEvenIntSeq nLo count a i : ℝ) / SF)
              (fun j => (quantPengPowSeq (2 * a) j : ℝ) / SF) m -
            realCauchySeq (fun i => (exactBandPolyEven nLo count a).coeff i)
              (fun j => (pengCompressedPoly ^ (2 * a)).coeff j) m) k) := by
    intro k
    unfold miniBandIntSeq exactMiniBandPoly
    rw [h108, Int.cast_sum, Finset.sum_div, Polynomial.finsetSum_coeff, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Int.cast_sub, sub_div, coeff_X_pow_mul_shift,
        cast_shiftSeq_div a _ (SF * SF) k,
        cast_shiftSeq_div a _ (SF * SF) k]
    have hcsO : (fun i => ((cauchySeq (bandOddIntSeq nLo count a)
        (quantPengPowSeq (2 * a + 1)) i : ℤ) : ℝ) / (SF * SF)) =
        realCauchySeq (fun i => (bandOddIntSeq nLo count a i : ℝ) / SF)
          (fun j => (quantPengPowSeq (2 * a + 1) j : ℝ) / SF) := by
      ext m; exact cast_cauchySeq_div _ _ SF SF m
    have hcsE : (fun i => ((cauchySeq (bandEvenIntSeq nLo count a)
        (quantPengPowSeq (2 * a)) i : ℤ) : ℝ) / (SF * SF)) =
        realCauchySeq (fun i => (bandEvenIntSeq nLo count a i : ℝ) / SF)
          (fun j => (quantPengPowSeq (2 * a) j : ℝ) / SF) := by
      ext m; exact cast_cauchySeq_div _ _ SF SF m
    rw [hcsO, hcsE, ← realShiftSeq_sub, ← realShiftSeq_sub]
    unfold realShiftSeq
    split_ifs
    · rw [Polynomial.coeff_sub, poly_mul_coeff_eq_realCauchySeq, poly_mul_coeff_eq_realCauchySeq]
      ring
    · ring
  simp_rw [hid]
  refine (seqTruncNorm_finset_sum_le _ 1472 _).trans ?_
  have hper_a : ∀ a ∈ Finset.range 1472,
      seqTruncNorm 1472
        (fun k =>
          realShiftSeq a
            (fun m =>
              realCauchySeq (fun i => (bandOddIntSeq nLo count a i : ℝ) / SF)
                (fun j => (quantPengPowSeq (2 * a + 1) j : ℝ) / SF) m -
              realCauchySeq (fun i => (exactBandPolyOdd nLo count a).coeff i)
                (fun j => (pengCompressedPoly ^ (2 * a + 1)).coeff j) m) k -
          realShiftSeq a
            (fun m =>
              realCauchySeq (fun i => (bandEvenIntSeq nLo count a i : ℝ) / SF)
                (fun j => (quantPengPowSeq (2 * a) j : ℝ) / SF) m -
              realCauchySeq (fun i => (exactBandPolyEven nLo count a).coeff i)
                (fun j => (pengCompressedPoly ^ (2 * a)).coeff j) m) k) ≤
      ((2 : ℝ) * (1001 / 1000) * ((1472 - a : ℕ) : ℝ) +
        ∑ r ∈ Finset.range count,
          ((1001 / 1000) *
            (|outerEvenMatrix a (nLo + r)| * (250000 * outerRowNormEven a + 1472) +
             |outerOddMatrix a (nLo + r)| * (250000 * outerRowNormOdd a + 1472) +
             (4 * outerRowNormEven a + 4 * outerRowNormOdd a + 2)) +
           4 * 758 *
            (((2 * a : ℕ) : ℝ) * |outerEvenMatrix a (nLo + r)| * outerRowNormEven a +
             ((2 * a + 1 : ℕ) : ℝ) * |outerOddMatrix a (nLo + r)| * outerRowNormOdd a))) / SF := by
    intro a ha_mem
    have ha : a < 1472 := Finset.mem_range.mp ha_mem
    have ha_le : a ≤ 1472 := le_of_lt ha
    set Ka : ℕ := 1472 - a
    have hKa_le : Ka ≤ 1472 := by dsimp only [Ka]; omega_safe
    obtain ⟨hnBE, hnBO, heBE, heBO⟩ := bandIntSeq_err_and_norm hrow hcnt ha
    refine (seqTruncNorm_sub_le 1472 _ _).trans ?_
    rw [seqTruncNorm_realShiftSeq_eq ha_le, seqTruncNorm_realShiftSeq_eq ha_le]
    have hcs_O := seqTruncNorm_realCauchySeq_sub_le Ka
      (fun i => (bandOddIntSeq nLo count a i : ℝ) / SF)
      (fun i => (exactBandPolyOdd nLo count a).coeff i)
      (fun j => (quantPengPowSeq (2 * a + 1) j : ℝ) / SF)
      (fun j => (pengCompressedPoly ^ (2 * a + 1)).coeff j)
    have hcs_E := seqTruncNorm_realCauchySeq_sub_le Ka
      (fun i => (bandEvenIntSeq nLo count a i : ℝ) / SF)
      (fun i => (exactBandPolyEven nLo count a).coeff i)
      (fun j => (quantPengPowSeq (2 * a) j : ℝ) / SF)
      (fun j => (pengCompressedPoly ^ (2 * a)).coeff j)
    have hqO_norm : seqTruncNorm Ka (fun j => (quantPengPowSeq (2 * a + 1) j : ℝ) / SF) ≤
        1001 / 1000 :=
      (seqTruncNorm_mono hKa_le _).trans (quantPengPowSeq_norm_le (by omega_safe))
    have hqE_norm : seqTruncNorm Ka (fun j => (quantPengPowSeq (2 * a) j : ℝ) / SF) ≤
        1001 / 1000 :=
      (seqTruncNorm_mono hKa_le _).trans (quantPengPowSeq_norm_le (by omega_safe))
    have hqO_err : seqTruncNorm Ka
        (fun j => (quantPengPowSeq (2 * a + 1) j : ℝ) / SF -
          (pengCompressedPoly ^ (2 * a + 1)).coeff j) ≤
        (758 * ((2 * a + 1 : ℕ) : ℝ)) / SF :=
      (seqTruncNorm_mono hKa_le _).trans (quantPengPowSeq_err_le (2 * a + 1) (by omega_safe))
    have hqE_err : seqTruncNorm Ka
        (fun j => (quantPengPowSeq (2 * a) j : ℝ) / SF -
          (pengCompressedPoly ^ (2 * a)).coeff j) ≤
        (758 * ((2 * a : ℕ) : ℝ)) / SF :=
      (seqTruncNorm_mono hKa_le _).trans (quantPengPowSeq_err_le (2 * a) (by omega_safe))
    have hmO1 := mul_le_mul heBO hqO_norm (seqTruncNorm_nonneg _ _)
      (div_nonneg (add_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun r _ =>
        add_nonneg (mul_nonneg (abs_nonneg _) (by linarith [(outerRowNorm_nonneg a).2]))
          (by linarith [(outerRowNorm_nonneg a).2]))) (le_of_lt hSF))
    have hmO2 := mul_le_mul hnBO hqO_err (seqTruncNorm_nonneg _ _)
      (Finset.sum_nonneg fun r _ => mul_nonneg (abs_nonneg _)
        (mul_nonneg (by norm_num) (outerRowNorm_nonneg a).2))
    have hmE1 := mul_le_mul heBE hqE_norm (seqTruncNorm_nonneg _ _)
      (div_nonneg (add_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun r _ =>
        add_nonneg (mul_nonneg (abs_nonneg _) (by linarith [(outerRowNorm_nonneg a).1]))
          (by linarith [(outerRowNorm_nonneg a).1]))) (le_of_lt hSF))
    have hmE2 := mul_le_mul hnBE hqE_err (seqTruncNorm_nonneg _ _)
      (Finset.sum_nonneg fun r _ => mul_nonneg (abs_nonneg _)
        (mul_nonneg (by norm_num) (outerRowNorm_nonneg a).1))
    have hsum_combine :
        ((((1472 - a : ℕ) : ℝ) +
          ∑ r ∈ Finset.range count,
            (|outerOddMatrix a (nLo + r)| * (250000 * outerRowNormOdd a + 1472) +
             (4 * outerRowNormOdd a + 1))) / SF) * (1001 / 1000) +
        (∑ r ∈ Finset.range count, |outerOddMatrix a (nLo + r)| * (4 * outerRowNormOdd a)) *
          ((758 * ((2 * a + 1 : ℕ) : ℝ)) / SF) +
        ((((1472 - a : ℕ) : ℝ) +
          ∑ r ∈ Finset.range count,
            (|outerEvenMatrix a (nLo + r)| * (250000 * outerRowNormEven a + 1472) +
             (4 * outerRowNormEven a + 1))) / SF) * (1001 / 1000) +
        (∑ r ∈ Finset.range count, |outerEvenMatrix a (nLo + r)| * (4 * outerRowNormEven a)) *
          ((758 * ((2 * a : ℕ) : ℝ)) / SF) =
        ((2 : ℝ) * (1001 / 1000) * ((1472 - a : ℕ) : ℝ) +
          ∑ r ∈ Finset.range count,
            ((1001 / 1000) *
              (|outerEvenMatrix a (nLo + r)| * (250000 * outerRowNormEven a + 1472) +
               |outerOddMatrix a (nLo + r)| * (250000 * outerRowNormOdd a + 1472) +
               (4 * outerRowNormEven a + 4 * outerRowNormOdd a + 2)) +
             4 * 758 *
              (((2 * a : ℕ) : ℝ) * |outerEvenMatrix a (nLo + r)| * outerRowNormEven a +
               ((2 * a + 1 : ℕ) : ℝ) * |outerOddMatrix a (nLo + r)| * outerRowNormOdd a))) / SF := by
      have hpull :
          (∑ r ∈ Finset.range count,
            (|outerOddMatrix a (nLo + r)| * (250000 * outerRowNormOdd a + 1472) +
             (4 * outerRowNormOdd a + 1))) * (1001 / 1000) +
          (∑ r ∈ Finset.range count, |outerOddMatrix a (nLo + r)| * (4 * outerRowNormOdd a)) *
            (758 * ((2 * a + 1 : ℕ) : ℝ)) +
          (∑ r ∈ Finset.range count,
            (|outerEvenMatrix a (nLo + r)| * (250000 * outerRowNormEven a + 1472) +
             (4 * outerRowNormEven a + 1))) * (1001 / 1000) +
          (∑ r ∈ Finset.range count, |outerEvenMatrix a (nLo + r)| * (4 * outerRowNormEven a)) *
            (758 * ((2 * a : ℕ) : ℝ)) =
          ∑ r ∈ Finset.range count,
            ((1001 / 1000) *
              (|outerEvenMatrix a (nLo + r)| * (250000 * outerRowNormEven a + 1472) +
               |outerOddMatrix a (nLo + r)| * (250000 * outerRowNormOdd a + 1472) +
               (4 * outerRowNormEven a + 4 * outerRowNormOdd a + 2)) +
             4 * 758 *
              (((2 * a : ℕ) : ℝ) * |outerEvenMatrix a (nLo + r)| * outerRowNormEven a +
               ((2 * a + 1 : ℕ) : ℝ) * |outerOddMatrix a (nLo + r)| * outerRowNormOdd a)) := by
        simp_rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => by ring
      rw [← hpull]
      ring
    linarith
  refine (Finset.sum_le_sum hper_a).trans ?_
  rw [← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (le_of_lt hSF)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
  have htri_nat : (∑ a ∈ Finset.range 1472, (1472 - a) : ℕ) = 1084128 := by
    have hgen : ∀ n : ℕ, 2 * (∑ a ∈ Finset.range n, (n - a)) = n * (n + 1) := by
      intro n; induction n with
      | zero => simp
      | succ m ih =>
          rw [Finset.sum_range_succ', Nat.sub_zero]
          have hsub : (∑ k ∈ Finset.range m, (m + 1 - (k + 1))) = ∑ k ∈ Finset.range m, (m - k) :=
            Finset.sum_congr rfl fun _ _ => Nat.succ_sub_succ_eq_sub _ _
          rw [hsub, Nat.mul_add, ih]; ring
    have h1472 := hgen 1472
    omega
  have htri_real : (∑ a ∈ Finset.range 1472, ((1472 - a : ℕ) : ℝ)) = 1084128 := by
    rw [← Nat.cast_sum, htri_nat]; norm_num
  rw [htri_real]
  unfold rowErrCharge
  linarith

lemma sum_rowErrCharge_le (hrow : OuterRowNormSumsCertified) :
    (∑ nA ∈ Finset.range 633, rowErrCharge nA) ≤ 204000000 := by
  unfold rowErrCharge
  rw [Finset.sum_comm]
  obtain ⟨hLE, hLE_sq, hLE_w, hLO, hLO_sq, hLO_w⟩ := outerRowNorm_sums_le hrow
  have hper_a : ∀ a ∈ Finset.range 1472,
      (∑ nA ∈ Finset.range 633,
        ((1001 / 1000) *
          (|outerEvenMatrix a nA| * (250000 * outerRowNormEven a + 1472) +
           |outerOddMatrix a nA| * (250000 * outerRowNormOdd a + 1472) +
           (4 * outerRowNormEven a + 4 * outerRowNormOdd a + 2)) +
         4 * 758 *
          (((2 * a : ℕ) : ℝ) * |outerEvenMatrix a nA| * outerRowNormEven a +
           ((2 * a + 1 : ℕ) : ℝ) * |outerOddMatrix a nA| * outerRowNormOdd a))) ≤
      (1001 / 1000) * (500000 * (outerRowNormEven a) ^ 2 + 500000 * (outerRowNormOdd a) ^ 2 +
        5476 * outerRowNormEven a + 5476 * outerRowNormOdd a + 1266) +
      8 * 758 * (((2 * a : ℕ) : ℝ) * (outerRowNormEven a) ^ 2 +
        ((2 * a + 1 : ℕ) : ℝ) * (outerRowNormOdd a) ^ 2) := by
    intro a _
    obtain ⟨hLE_nn, hLO_nn⟩ := outerRowNorm_nonneg a
    obtain ⟨_, _, hMatE_sum, hMatO_sum⟩ := outerMat_err_and_sum_le a
    have hlin :
        (∑ nA ∈ Finset.range 633,
          ((1001 / 1000) *
            (|outerEvenMatrix a nA| * (250000 * outerRowNormEven a + 1472) +
             |outerOddMatrix a nA| * (250000 * outerRowNormOdd a + 1472) +
             (4 * outerRowNormEven a + 4 * outerRowNormOdd a + 2)) +
           4 * 758 *
            (((2 * a : ℕ) : ℝ) * |outerEvenMatrix a nA| * outerRowNormEven a +
             ((2 * a + 1 : ℕ) : ℝ) * |outerOddMatrix a nA| * outerRowNormOdd a))) =
        (∑ nA ∈ Finset.range 633, |outerEvenMatrix a nA|) *
          ((1001 / 1000) * (250000 * outerRowNormEven a + 1472) +
           4 * 758 * ((2 * a : ℕ) : ℝ) * outerRowNormEven a) +
        (∑ nA ∈ Finset.range 633, |outerOddMatrix a nA|) *
          ((1001 / 1000) * (250000 * outerRowNormOdd a + 1472) +
           4 * 758 * ((2 * a + 1 : ℕ) : ℝ) * outerRowNormOdd a) +
        633 * ((1001 / 1000) * (4 * outerRowNormEven a + 4 * outerRowNormOdd a + 2)) := by
      have hconst :
          (∑ _nA ∈ Finset.range 633,
            (1001 / 1000 : ℝ) * (4 * outerRowNormEven a + 4 * outerRowNormOdd a + 2)) =
          633 * ((1001 / 1000) * (4 * outerRowNormEven a + 4 * outerRowNormOdd a + 2)) := by
        simp
      rw [← hconst, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun nA _ => by ring
    rw [hlin]
    have hcE_nn : 0 ≤ (1001 / 1000) * (250000 * outerRowNormEven a + 1472) +
        4 * 758 * ((2 * a : ℕ) : ℝ) * outerRowNormEven a := by positivity
    have hcO_nn : 0 ≤ (1001 / 1000) * (250000 * outerRowNormOdd a + 1472) +
        4 * 758 * ((2 * a + 1 : ℕ) : ℝ) * outerRowNormOdd a := by positivity
    have hmE := mul_le_mul_of_nonneg_right hMatE_sum hcE_nn
    have hmO := mul_le_mul_of_nonneg_right hMatO_sum hcO_nn
    linarith
  refine (Finset.sum_le_sum hper_a).trans ?_
  have hdist :
      (∑ a ∈ Finset.range 1472,
        ((1001 / 1000) * (500000 * (outerRowNormEven a) ^ 2 + 500000 * (outerRowNormOdd a) ^ 2 +
          5476 * outerRowNormEven a + 5476 * outerRowNormOdd a + 1266) +
        8 * 758 * (((2 * a : ℕ) : ℝ) * (outerRowNormEven a) ^ 2 +
          ((2 * a + 1 : ℕ) : ℝ) * (outerRowNormOdd a) ^ 2))) =
      (1001 / 1000) *
        (500000 * (∑ a ∈ Finset.range 1472, (outerRowNormEven a) ^ 2) +
         500000 * (∑ a ∈ Finset.range 1472, (outerRowNormOdd a) ^ 2) +
         5476 * (∑ a ∈ Finset.range 1472, outerRowNormEven a) +
         5476 * (∑ a ∈ Finset.range 1472, outerRowNormOdd a) +
         1472 * 1266) +
      8 * 758 *
        ((∑ a ∈ Finset.range 1472, ((2 * a : ℕ) : ℝ) * (outerRowNormEven a) ^ 2) +
         (∑ a ∈ Finset.range 1472, ((2 * a + 1 : ℕ) : ℝ) * (outerRowNormOdd a) ^ 2)) := by
    have heq : ∀ a : ℕ,
        ((1001 / 1000) * (500000 * (outerRowNormEven a) ^ 2 + 500000 * (outerRowNormOdd a) ^ 2 +
          5476 * outerRowNormEven a + 5476 * outerRowNormOdd a + 1266) +
        8 * 758 * (((2 * a : ℕ) : ℝ) * (outerRowNormEven a) ^ 2 +
          ((2 * a + 1 : ℕ) : ℝ) * (outerRowNormOdd a) ^ 2)) =
        ((1001 / 1000) * 500000) * (outerRowNormEven a) ^ 2 +
        ((1001 / 1000) * 500000) * (outerRowNormOdd a) ^ 2 +
        ((1001 / 1000) * 5476) * outerRowNormEven a +
        ((1001 / 1000) * 5476) * outerRowNormOdd a +
        ((1001 / 1000 : ℝ) * 1266) +
        (8 * 758) * (((2 * a : ℕ) : ℝ) * (outerRowNormEven a) ^ 2) +
        (8 * 758) * (((2 * a + 1 : ℕ) : ℝ) * (outerRowNormOdd a) ^ 2) := fun _ => by ring
    simp_rw [heq, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    norm_num
    ring
  rw [hdist]
  linarith


end

end TruthMines.RealGrothendieckConstant
