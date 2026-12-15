import TruthMines.RealGrothendieckConstant.HeadContractionPerturbBase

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


/-- Row `ℓ¹` norms of the outer left factors `Ue` and `Uo`. -/
def outerRowNormEven (a : ℕ) : ℝ := ∑ q ∈ Finset.range 104, |outerUeCoeff a q|
def outerRowNormOdd  (a : ℕ) : ℝ := ∑ q ∈ Finset.range 104, |outerUoCoeff a q|

lemma outerRowNorm_nonneg (a : ℕ) :
    0 ≤ outerRowNormEven a ∧ 0 ≤ outerRowNormOdd a :=
  ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _, Finset.sum_nonneg fun _ _ => abs_nonneg _⟩

lemma outerMat_err_and_sum_le (a : ℕ) :
    let SF : ℝ := (2 : ℝ) ^ 54
    (∀ nA, |(outerMatEvenInt a nA : ℝ) / SF - outerEvenMatrix a nA| ≤ 1 / SF) ∧
    (∀ nA, |(outerMatOddInt a nA : ℝ) / SF - outerOddMatrix a nA| ≤ 1 / SF) ∧
    (∑ nA ∈ Finset.range 633, |outerEvenMatrix a nA|) ≤ 2 * outerRowNormEven a ∧
    (∑ nA ∈ Finset.range 633, |outerOddMatrix a nA|) ≤ 2 * outerRowNormOdd a := by
  intro SF
  have hSF : 0 < SF := by dsimp only [SF]; positivity
  refine ⟨fun nA => ?_, fun nA => ?_, ?_, ?_⟩
  · unfold outerMatEvenInt
    have heq : outerEvenMatrix a nA =
        ((∑ q ∈ Finset.range 104, outerUeInt a q * outerVeInt q nA : ℤ) : ℝ) /
          (((2 ^ 10 : ℕ) : ℝ) * SF) := by
      unfold outerEvenMatrix outerUeCoeff outerVeCoeff outerUeInt outerVeInt
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Int.cast_mul]
      have : ((2 ^ 10 : ℕ) : ℝ) * SF = (2 : ℝ) ^ 32 * (2 : ℝ) ^ 32 := by dsimp only [SF]; norm_num
      rw [this]; ring
    rw [heq]
    exact abs_intShrFloor_div_sub_le 10 _ SF hSF
  · unfold outerMatOddInt
    have heq : outerOddMatrix a nA =
        ((∑ q ∈ Finset.range 104, outerUoInt a q * outerVoInt q nA : ℤ) : ℝ) /
          (((2 ^ 10 : ℕ) : ℝ) * SF) := by
      unfold outerOddMatrix outerUoCoeff outerVoCoeff outerUoInt outerVoInt
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Int.cast_mul]
      have : ((2 ^ 10 : ℕ) : ℝ) * SF = (2 : ℝ) ^ 32 * (2 : ℝ) ^ 32 := by dsimp only [SF]; norm_num
      rw [this]; ring
    rw [heq]
    exact abs_intShrFloor_div_sub_le 10 _ SF hSF
  · calc (∑ nA ∈ Finset.range 633, |outerEvenMatrix a nA|)
        ≤ ∑ nA ∈ Finset.range 633, ∑ q ∈ Finset.range 104, |outerUeCoeff a q| * |outerVeCoeff q nA| :=
          Finset.sum_le_sum fun nA _ => (Finset.abs_sum_le_sum_abs _ _).trans
            (le_of_eq (Finset.sum_congr rfl fun q _ => abs_mul _ _))
      _ = ∑ q ∈ Finset.range 104, |outerUeCoeff a q| * (∑ nA ∈ Finset.range 633, |outerVeCoeff q nA|) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ q ∈ Finset.range 104, |outerUeCoeff a q| * 2 :=
          Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_left
            (le_of_lt (sum_abs_outerVeCoeff_lt_two (Finset.mem_range.mp hq))) (abs_nonneg _)
      _ = 2 * outerRowNormEven a := by unfold outerRowNormEven; rw [← Finset.sum_mul]; ring
  · calc (∑ nA ∈ Finset.range 633, |outerOddMatrix a nA|)
        ≤ ∑ nA ∈ Finset.range 633, ∑ q ∈ Finset.range 104, |outerUoCoeff a q| * |outerVoCoeff q nA| :=
          Finset.sum_le_sum fun nA _ => (Finset.abs_sum_le_sum_abs _ _).trans
            (le_of_eq (Finset.sum_congr rfl fun q _ => abs_mul _ _))
      _ = ∑ q ∈ Finset.range 104, |outerUoCoeff a q| * (∑ nA ∈ Finset.range 633, |outerVoCoeff q nA|) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ q ∈ Finset.range 104, |outerUoCoeff a q| * 2 :=
          Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_left
            (le_of_lt (sum_abs_outerVoCoeff_lt_two (Finset.mem_range.mp hq))) (abs_nonneg _)
      _ = 2 * outerRowNormOdd a := by unfold outerRowNormOdd; rw [← Finset.sum_mul]; ring

lemma rowDotIntSeq_err_and_norm {a nA : ℕ} (hnA : nA < 633) :
    let SF : ℝ := (2 : ℝ) ^ 54
    let PEv := ∑ q ∈ Finset.range 104, Polynomial.C (outerUeCoeff a q) * exactRowVecEven nA q
    let POd := ∑ q ∈ Finset.range 104, Polynomial.C (outerUoCoeff a q) * exactRowVecOdd nA q
    seqTruncNorm 1472 (fun k => PEv.coeff k) ≤ 4 * outerRowNormEven a ∧
    seqTruncNorm 1472 (fun k => POd.coeff k) ≤ 4 * outerRowNormOdd a ∧
    seqTruncNorm 1472 (fun k => (rowDotEvenIntSeq a nA k : ℝ) / SF - PEv.coeff k) ≤
      (250000 * outerRowNormEven a + 1472) / SF ∧
    seqTruncNorm 1472 (fun k => (rowDotOddIntSeq a nA k : ℝ) / SF - POd.coeff k) ≤
      (250000 * outerRowNormOdd a + 1472) / SF := by
  intro SF PEv POd
  have hSF : 0 < SF := by dsimp only [SF]; positivity
  have hnE : seqTruncNorm 1472 (fun k => PEv.coeff k) ≤ 4 * outerRowNormEven a := by
    dsimp only [PEv]; simp_rw [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
    refine (seqTruncNorm_finset_sum_le _ 1472 _).trans ?_
    simp_rw [seqTruncNorm_const_mul]
    have hpt : ∀ q ∈ Finset.range 104,
        |outerUeCoeff a q| * seqTruncNorm 1472 (fun k => (exactRowVecEven nA q).coeff k) ≤
        |outerUeCoeff a q| * 4 := fun q hq =>
      mul_le_mul_of_nonneg_left
        (rowVecIntSeq_err_and_norm hnA (Finset.mem_range.mp hq)).1 (abs_nonneg _)
    refine (Finset.sum_le_sum hpt).trans ?_
    unfold outerRowNormEven; rw [← Finset.sum_mul]; linarith
  have hnO : seqTruncNorm 1472 (fun k => POd.coeff k) ≤ 4 * outerRowNormOdd a := by
    dsimp only [POd]; simp_rw [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
    refine (seqTruncNorm_finset_sum_le _ 1472 _).trans ?_
    simp_rw [seqTruncNorm_const_mul]
    have hpt : ∀ q ∈ Finset.range 104,
        |outerUoCoeff a q| * seqTruncNorm 1472 (fun k => (exactRowVecOdd nA q).coeff k) ≤
        |outerUoCoeff a q| * 4 := fun q hq =>
      mul_le_mul_of_nonneg_left
        (rowVecIntSeq_err_and_norm hnA (Finset.mem_range.mp hq)).2.1 (abs_nonneg _)
    refine (Finset.sum_le_sum hpt).trans ?_
    unfold outerRowNormOdd; rw [← Finset.sum_mul]; linarith
  have heE : seqTruncNorm 1472 (fun k => (rowDotEvenIntSeq a nA k : ℝ) / SF - PEv.coeff k) ≤
      (250000 * outerRowNormEven a + 1472) / SF := by
    unfold rowDotEvenIntSeq
    have hfl := seqTruncNorm_intShrFloor_div_sub_le 1472 32
      (fun k => ∑ q ∈ Finset.range 104, outerUeInt a q * rowVecEvenIntSeq nA q k) SF hSF
    have hpre : seqTruncNorm 1472
        (fun k => ((∑ q ∈ Finset.range 104, outerUeInt a q * rowVecEvenIntSeq nA q k : ℤ) : ℝ) /
          (((2 ^ 32 : ℕ) : ℝ) * SF) - PEv.coeff k) ≤
        outerRowNormEven a * (250000 / SF) := by
      have hid : ∀ k,
          ((∑ q ∈ Finset.range 104, outerUeInt a q * rowVecEvenIntSeq nA q k : ℤ) : ℝ) /
            (((2 ^ 32 : ℕ) : ℝ) * SF) - PEv.coeff k =
          ∑ q ∈ Finset.range 104,
            outerUeCoeff a q * ((rowVecEvenIntSeq nA q k : ℝ) / SF - (exactRowVecEven nA q).coeff k) := by
        intro k
        dsimp only [PEv]; unfold outerUeCoeff outerUeInt
        rw [Polynomial.finsetSum_coeff, Int.cast_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Polynomial.coeff_C_mul, Int.cast_mul]
        have : ((2 ^ 32 : ℕ) : ℝ) = (2 : ℝ) ^ 32 := by norm_num
        rw [this]; ring
      simp_rw [hid]
      refine (seqTruncNorm_finset_sum_le _ 1472 _).trans ?_
      simp_rw [seqTruncNorm_const_mul]
      have hpt : ∀ q ∈ Finset.range 104,
          |outerUeCoeff a q| * seqTruncNorm 1472
            (fun k => (rowVecEvenIntSeq nA q k : ℝ) / SF - (exactRowVecEven nA q).coeff k) ≤
          |outerUeCoeff a q| * (250000 / SF) := fun q hq =>
        mul_le_mul_of_nonneg_left
          (rowVecIntSeq_err_and_norm hnA (Finset.mem_range.mp hq)).2.2.1 (abs_nonneg _)
      refine (Finset.sum_le_sum hpt).trans ?_
      unfold outerRowNormEven; rw [← Finset.sum_mul]
    have ht := seqTruncNorm_tri 1472
      (fun k => ((intShrFloor 32
        (∑ q ∈ Finset.range 104, outerUeInt a q * rowVecEvenIntSeq nA q k) : ℤ) : ℝ) / SF)
      (fun k => ((∑ q ∈ Finset.range 104, outerUeInt a q * rowVecEvenIntSeq nA q k : ℤ) : ℝ) /
        (((2 ^ 32 : ℕ) : ℝ) * SF))
      (fun k => PEv.coeff k)
    have halg : 1472 / SF + outerRowNormEven a * (250000 / SF) =
        (250000 * outerRowNormEven a + 1472) / SF := by ring
    linarith
  have heO : seqTruncNorm 1472 (fun k => (rowDotOddIntSeq a nA k : ℝ) / SF - POd.coeff k) ≤
      (250000 * outerRowNormOdd a + 1472) / SF := by
    unfold rowDotOddIntSeq
    have hfl := seqTruncNorm_intShrFloor_div_sub_le 1472 32
      (fun k => ∑ q ∈ Finset.range 104, outerUoInt a q * rowVecOddIntSeq nA q k) SF hSF
    have hpre : seqTruncNorm 1472
        (fun k => ((∑ q ∈ Finset.range 104, outerUoInt a q * rowVecOddIntSeq nA q k : ℤ) : ℝ) /
          (((2 ^ 32 : ℕ) : ℝ) * SF) - POd.coeff k) ≤
        outerRowNormOdd a * (250000 / SF) := by
      have hid : ∀ k,
          ((∑ q ∈ Finset.range 104, outerUoInt a q * rowVecOddIntSeq nA q k : ℤ) : ℝ) /
            (((2 ^ 32 : ℕ) : ℝ) * SF) - POd.coeff k =
          ∑ q ∈ Finset.range 104,
            outerUoCoeff a q * ((rowVecOddIntSeq nA q k : ℝ) / SF - (exactRowVecOdd nA q).coeff k) := by
        intro k
        dsimp only [POd]; unfold outerUoCoeff outerUoInt
        rw [Polynomial.finsetSum_coeff, Int.cast_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Polynomial.coeff_C_mul, Int.cast_mul]
        have : ((2 ^ 32 : ℕ) : ℝ) = (2 : ℝ) ^ 32 := by norm_num
        rw [this]; ring
      simp_rw [hid]
      refine (seqTruncNorm_finset_sum_le _ 1472 _).trans ?_
      simp_rw [seqTruncNorm_const_mul]
      have hpt : ∀ q ∈ Finset.range 104,
          |outerUoCoeff a q| * seqTruncNorm 1472
            (fun k => (rowVecOddIntSeq nA q k : ℝ) / SF - (exactRowVecOdd nA q).coeff k) ≤
          |outerUoCoeff a q| * (250000 / SF) := fun q hq =>
        mul_le_mul_of_nonneg_left
          (rowVecIntSeq_err_and_norm hnA (Finset.mem_range.mp hq)).2.2.2 (abs_nonneg _)
      refine (Finset.sum_le_sum hpt).trans ?_
      unfold outerRowNormOdd; rw [← Finset.sum_mul]
    have ht := seqTruncNorm_tri 1472
      (fun k => ((intShrFloor 32
        (∑ q ∈ Finset.range 104, outerUoInt a q * rowVecOddIntSeq nA q k) : ℤ) : ℝ) / SF)
      (fun k => ((∑ q ∈ Finset.range 104, outerUoInt a q * rowVecOddIntSeq nA q k : ℤ) : ℝ) /
        (((2 ^ 32 : ℕ) : ℝ) * SF))
      (fun k => POd.coeff k)
    have halg : 1472 / SF + outerRowNormOdd a * (250000 / SF) =
        (250000 * outerRowNormOdd a + 1472) / SF := by ring
    linarith
  exact ⟨hnE, hnO, heE, heO⟩

/-! ### Step 8: Polynomial Power Approximation (`quantPengPowSeq` vs `pengCompressedPoly ^ j`) -/

lemma pengQuantSeq_numer_bound :
    ∀ d : Fin 41,
      2 * |pengQuantSeq d.1 * (pengPolyDenomNat : ℤ) -
        pengPolyNumer d * ((2 ^ 54 : ℕ) : ℤ)| ≤ (pengPolyDenomNat : ℤ) := by
  decide +kernel

lemma pengQuantSeq_err_le :
    seqTruncNorm 1472
      (fun k => (pengQuantSeq k : ℝ) / (2 : ℝ) ^ 54 - pengCompressedPoly.coeff k) ≤
      21 / (2 : ℝ) ^ 54 := by
  unfold seqTruncNorm
  have hsplit : Finset.range 1472 = Finset.range 41 ∪ Finset.Ico 41 1472 := by
    ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega_safe
  rw [hsplit, Finset.sum_union (by
    rw [Finset.disjoint_left]; intro k h1 h2
    rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega_safe)]
  have htail : ∑ k ∈ Finset.Ico 41 1472,
      |(pengQuantSeq k : ℝ) / (2 : ℝ) ^ 54 - pengCompressedPoly.coeff k| = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hge : 41 ≤ k := (Finset.mem_Ico.mp hk).1
    have hnot : ¬ (k < 41) := by omega_safe
    rw [pengQuantSeq_eq_zero_of_ge hge, pengCompressedPoly_coeff, dif_neg hnot]
    simp
  rw [htail, add_zero, ← Fin.sum_univ_eq_sum_range]
  have hden_pos : (0 : ℝ) < (pengPolyDenomNat : ℝ) := pengPolyDenom_pos
  have h54_pos : (0 : ℝ) < (2 : ℝ) ^ 54 := by positivity
  have hpt : ∀ d : Fin 41,
      |(pengQuantSeq d.1 : ℝ) / (2 : ℝ) ^ 54 - pengCompressedPoly.coeff d.1| ≤
        (1 / 2 : ℝ) / (2 : ℝ) ^ 54 := by
    intro d
    rw [pengCompressedPoly_coeff, dif_pos d.2]
    unfold pengPolyCoeff pengPolyDenom
    have hnum_z := pengQuantSeq_numer_bound d
    have hnum_r :
        (2 : ℝ) * |(pengQuantSeq d.1 : ℝ) * (pengPolyDenomNat : ℝ) -
          (pengPolyNumer d : ℝ) * (2 : ℝ) ^ 54| ≤ (pengPolyDenomNat : ℝ) := by
      have hc : ((2 * |pengQuantSeq d.1 * (pengPolyDenomNat : ℤ) -
          pengPolyNumer d * ((2 ^ 54 : ℕ) : ℤ)| : ℤ) : ℝ) ≤ ((pengPolyDenomNat : ℤ) : ℝ) := by
        exact_mod_cast hnum_z
      rw [Int.cast_mul, Int.cast_abs, Int.cast_sub, Int.cast_mul, Int.cast_mul] at hc
      have h2 : ((2 : ℤ) : ℝ) = 2 := by norm_num
      have h54 : (((2 ^ 54 : ℕ) : ℤ) : ℝ) = (2 : ℝ) ^ 54 := by norm_num
      have hd1 : ((pengPolyDenomNat : ℤ) : ℝ) = (pengPolyDenomNat : ℝ) := by push_cast; rfl
      rwa [h2, h54, hd1] at hc
    have hfrac : (pengQuantSeq d.1 : ℝ) / (2 : ℝ) ^ 54 -
        (pengPolyNumer d : ℝ) / (pengPolyDenomNat : ℝ) =
        ((pengQuantSeq d.1 : ℝ) * (pengPolyDenomNat : ℝ) -
          (pengPolyNumer d : ℝ) * (2 : ℝ) ^ 54) /
          ((2 : ℝ) ^ 54 * (pengPolyDenomNat : ℝ)) := by
      have hd_ne : (pengPolyDenomNat : ℝ) ≠ 0 := ne_of_gt hden_pos
      field_simp
    rw [hfrac, abs_div, abs_of_pos (mul_pos h54_pos hden_pos),
        div_le_div_iff₀ (mul_pos h54_pos hden_pos) h54_pos]
    have hpow54 : (2 : ℝ) ^ 54 = 18014398509481984 := by norm_num
    rw [hpow54] at hnum_r ⊢
    linarith
  refine (Finset.sum_le_sum fun d _ => hpt d).trans ?_
  simp; norm_num

lemma seqTruncNorm_pengCompressedPoly_pow_le_one :
    ∀ j : ℕ, seqTruncNorm 1472 (fun k => (pengCompressedPoly ^ j).coeff k) ≤ 1
  | 0 => by
      unfold seqTruncNorm
      rw [pow_zero, Finset.sum_eq_single 0]
      · simp
      · intro k _ hk0; dsimp only; rw [Polynomial.coeff_one]; simp [hk0]
      · intro h; simp at h
  | j + 1 => by
      rw [pow_succ]
      simp_rw [poly_mul_coeff_eq_realCauchySeq]
      refine (seqTruncNorm_realCauchySeq_le 1472 _ _).trans ?_
      have h1 := seqTruncNorm_pengCompressedPoly_pow_le_one j
      have h2 := sum_abs_pengCompressedPoly_coeff_le_one 1472
      change seqTruncNorm 1472 (fun k => pengCompressedPoly.coeff k) ≤ 1 at h2
      nlinarith [seqTruncNorm_nonneg 1472 (fun k => (pengCompressedPoly ^ j).coeff k),
        seqTruncNorm_nonneg 1472 (fun k => pengCompressedPoly.coeff k)]

lemma quantPengPowSeq_norm_le {j : ℕ} (hj : j ≤ 2944) :
    seqTruncNorm 1472 (fun k => (quantPengPowSeq j k : ℝ) / (2 : ℝ) ^ 54) ≤ 1001 / 1000 := by
  have hz := sum_abs_quantPengPowSeq_le j
  have heq : seqTruncNorm 1472 (fun k => (quantPengPowSeq j k : ℝ) / (2 : ℝ) ^ 54) =
      ((∑ k ∈ Finset.range 1472, |quantPengPowSeq j k| : ℤ) : ℝ) / (2 : ℝ) ^ 54 := by
    unfold seqTruncNorm
    rw [Int.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ 54), Int.cast_abs]
  rw [heq, div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ 54)]
  have hcast : ((∑ k ∈ Finset.range 1472, |quantPengPowSeq j k| : ℤ) : ℝ) ≤
      (((2 ^ 54 : ℕ) : ℤ) : ℝ) + 736 * (j : ℝ) := by
    have hc : ((∑ k ∈ Finset.range 1472, |quantPengPowSeq j k| : ℤ) : ℝ) ≤
        ((((2 ^ 54 : ℕ) : ℤ) + 736 * (j : ℤ) : ℤ) : ℝ) := Int.cast_le.mpr hz
    rwa [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at hc
  have h54_eq : (((2 ^ 54 : ℕ) : ℤ) : ℝ) = (2 : ℝ) ^ 54 := by norm_num
  rw [h54_eq] at hcast
  have hj_r : (j : ℝ) ≤ 2944 := by exact_mod_cast hj
  have hnum : (2 : ℝ) ^ 54 + 736 * 2944 ≤ (1001 / 1000 : ℝ) * (2 : ℝ) ^ 54 := by norm_num
  linarith

lemma quantPengPowSeq_err_le :
    ∀ j : ℕ, j ≤ 2944 →
      seqTruncNorm 1472
        (fun k => (quantPengPowSeq j k : ℝ) / (2 : ℝ) ^ 54 - (pengCompressedPoly ^ j).coeff k) ≤
      (758 * (j : ℝ)) / (2 : ℝ) ^ 54
  | 0, _ => by
      unfold seqTruncNorm
      have hz : ∑ k ∈ Finset.range 1472,
          |(quantPengPowSeq 0 k : ℝ) / (2 : ℝ) ^ 54 - (pengCompressedPoly ^ 0).coeff k| = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [pow_zero]
        by_cases hk0 : k = 0
        · subst hk0; simp [quantPengPowSeq]; norm_num
        · simp [quantPengPowSeq, hk0, Polynomial.coeff_one]
      rw [hz]; simp
  | j + 1, hj1 => by
      set SF : ℝ := (2 : ℝ) ^ 54
      have hSF : 0 < SF := by dsimp only [SF]; positivity
      have ih := quantPengPowSeq_err_le j (by omega_safe)
      have hnorm_j := quantPengPowSeq_norm_le (j := j) (by omega_safe)
      -- Rounding step error (`≤ 736 / SF` across `1472` limbs):
      have hrnd : seqTruncNorm 1472
          (fun k => (quantPengPowSeq (j + 1) k : ℝ) / SF -
            realCauchySeq (fun i => (quantPengPowSeq j i : ℝ) / SF)
              (fun m => (pengQuantSeq m : ℝ) / SF) k) ≤ 736 / SF := by
        unfold seqTruncNorm
        have hpt : ∀ k ∈ Finset.range 1472,
            |(quantPengPowSeq (j + 1) k : ℝ) / SF -
              realCauchySeq (fun i => (quantPengPowSeq j i : ℝ) / SF)
                (fun m => (pengQuantSeq m : ℝ) / SF) k| ≤ (1 / 2 : ℝ) / SF := by
          intro k _
          have hstep : quantPengPowSeq (j + 1) k =
              intShrFloor 54 (cauchySeq (quantPengPowSeq j) pengQuantSeq k + ((2 ^ 53 : ℕ) : ℤ)) := rfl
          rw [hstep, ← cast_cauchySeq_div (quantPengPowSeq j) pengQuantSeq SF SF k]
          set C : ℤ := cauchySeq (quantPengPowSeq j) pengQuantSeq k
          have hr_z := intShrFloor_round_abs_sub_le 54 (by decide) C
          have hr_r : |SF * ((intShrFloor 54 (C + ((2 ^ 53 : ℕ) : ℤ)) : ℤ) : ℝ) - (C : ℝ)| ≤
              (2 : ℝ) ^ 53 := by
            have hc : ((|((2 ^ 54 : ℕ) : ℤ) * intShrFloor 54 (C + ((2 ^ 53 : ℕ) : ℤ)) - C| : ℤ) : ℝ) ≤
                (((2 ^ 53 : ℕ) : ℤ) : ℝ) := by exact_mod_cast hr_z
            rw [Int.cast_abs, Int.cast_sub, Int.cast_mul] at hc
            have h54 : (((2 ^ 54 : ℕ) : ℤ) : ℝ) = SF := by dsimp only [SF]; norm_num
            have h53 : (((2 ^ 53 : ℕ) : ℤ) : ℝ) = (2 : ℝ) ^ 53 := by norm_num
            rwa [h54, h53] at hc
          have hfrac : ((intShrFloor 54 (C + ((2 ^ 53 : ℕ) : ℤ)) : ℤ) : ℝ) / SF -
              (C : ℝ) / (SF * SF) =
              (SF * ((intShrFloor 54 (C + ((2 ^ 53 : ℕ) : ℤ)) : ℤ) : ℝ) - (C : ℝ)) /
                (SF * SF) := by field_simp
          rw [hfrac, abs_div, abs_of_pos (mul_pos hSF hSF),
              div_le_div_iff₀ (mul_pos hSF hSF) hSF]
          dsimp only [SF] at hr_r ⊢; norm_num at hr_r ⊢; linarith
        refine (Finset.sum_le_sum hpt).trans ?_
        simp; dsimp only [SF]; norm_num
      -- Bilinear convolution perturbation:
      have hbil : seqTruncNorm 1472
          (fun k => realCauchySeq (fun i => (quantPengPowSeq j i : ℝ) / SF)
              (fun m => (pengQuantSeq m : ℝ) / SF) k -
            (pengCompressedPoly ^ (j + 1)).coeff k) ≤
          (758 * (j : ℝ)) / SF + (1001 / 1000) * (21 / SF) := by
        have hpow_rw : ∀ k, (pengCompressedPoly ^ (j + 1)).coeff k =
            realCauchySeq (fun i => (pengCompressedPoly ^ j).coeff i)
              (fun m => pengCompressedPoly.coeff m) k := by
          intro k; rw [pow_succ, poly_mul_coeff_eq_realCauchySeq]
        simp_rw [hpow_rw]
        have hb := seqTruncNorm_realCauchySeq_sub_le 1472
          (fun i => (quantPengPowSeq j i : ℝ) / SF)
          (fun i => (pengCompressedPoly ^ j).coeff i)
          (fun m => (pengQuantSeq m : ℝ) / SF)
          (fun m => pengCompressedPoly.coeff m)
        have hQ1 : seqTruncNorm 1472 (fun m => pengCompressedPoly.coeff m) ≤ 1 :=
          sum_abs_pengCompressedPoly_coeff_le_one 1472
        have hQ_quant : seqTruncNorm 1472 (fun m => (pengQuantSeq m : ℝ) / SF) ≤ 1 := by
          have hz := sum_abs_pengQuantSeq_le 1472
          unfold seqTruncNorm
          have heq : (∑ m ∈ Finset.range 1472, |(pengQuantSeq m : ℝ) / SF|) =
              ((∑ m ∈ Finset.range 1472, |pengQuantSeq m| : ℤ) : ℝ) / SF := by
            rw [Int.cast_sum, Finset.sum_div]
            refine Finset.sum_congr rfl fun m _ => by
              rw [abs_div, abs_of_pos hSF, Int.cast_abs]
          rw [heq, div_le_one hSF]
          have hc : ((∑ m ∈ Finset.range 1472, |pengQuantSeq m| : ℤ) : ℝ) ≤
              (((2 ^ 54 : ℕ) : ℤ) : ℝ) := by exact_mod_cast hz
          refine hc.trans (le_of_eq ?_); dsimp only [SF]; norm_num
        -- Wait: note `seqTruncNorm_realCauchySeq_sub_le` puts `seqTruncNorm g` (`pengQuantSeq / SF <= 1`)
        -- on the first term and `seqTruncNorm f'` (`Q^j <= 1`) on the second term!
        have hQj : seqTruncNorm 1472 (fun i => (pengCompressedPoly ^ j).coeff i) ≤ 1 :=
          seqTruncNorm_pengCompressedPoly_pow_le_one j
        have h1 : seqTruncNorm 1472
            (fun i => (quantPengPowSeq j i : ℝ) / SF - (pengCompressedPoly ^ j).coeff i) *
            seqTruncNorm 1472 (fun m => (pengQuantSeq m : ℝ) / SF) ≤ (758 * (j : ℝ)) / SF * 1 :=
          mul_le_mul ih hQ_quant (seqTruncNorm_nonneg _ _) (by positivity)
        have h2 : seqTruncNorm 1472 (fun i => (pengCompressedPoly ^ j).coeff i) *
            seqTruncNorm 1472 (fun m => (pengQuantSeq m : ℝ) / SF - pengCompressedPoly.coeff m) ≤
            1 * (21 / SF) :=
          mul_le_mul hQj pengQuantSeq_err_le (seqTruncNorm_nonneg _ _) (by norm_num)
        linarith
      have ht := seqTruncNorm_tri 1472
        (fun k => (quantPengPowSeq (j + 1) k : ℝ) / SF)
        (realCauchySeq (fun i => (quantPengPowSeq j i : ℝ) / SF)
          (fun m => (pengQuantSeq m : ℝ) / SF))
        (fun k => (pengCompressedPoly ^ (j + 1)).coeff k)
      rw [Nat.cast_add, Nat.cast_one]
      have hstep_num : 736 / SF + ((758 * (j : ℝ)) / SF + (1001 / 1000) * (21 / SF)) ≤
          (758 * ((j : ℝ) + 1)) / SF := by
        dsimp only [SF]; norm_num; linarith
      linarith

end

end TruthMines.RealGrothendieckConstant
