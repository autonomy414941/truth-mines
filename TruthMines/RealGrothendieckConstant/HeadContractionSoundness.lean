import TruthMines.RealGrothendieckConstant.HeadContractionErrorSoundness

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

/-! ## Section D: Single-Band `(0, 633)` Certificate Reduction and Head Contraction Surplus -/

/-- Certified `2^108`-scaled integer lower bound on the raw head contraction surplus
`miniBandIntSeq 0 633 0 - ∑_{j = 0}^{1470} |miniBandIntSeq 0 633 (j + 1)|`.
The exact computed surplus is `182347218012944022406339850049321`, exceeding this
floor by `+665024806783961411826`. -/
def certifiedHeadRawSurplusFloor108 : ℤ :=
  182347218012278997599555888637495

/-- Closed finite integer inequalities discharged by the reproducible external certificate
`certificates/real-grothendieck-constant` (`verify.cpp` + `verify.py`):
the six outer row `ℓ¹` norm sum upper bounds (`OuterRowNormSumsCertified`) together with
the `2^108`-scaled head contraction surplus lower bound. -/
def HeadContractionSurplusCertified : Prop :=
  OuterRowNormSumsCertified ∧
  certifiedHeadRawSurplusFloor108 ≤
    miniBandIntSeq 0 633 0 - ∑ j ∈ Finset.range 1471, |miniBandIntSeq 0 633 (j + 1)|

lemma fullBand_truncNorm_err_le (hrow : OuterRowNormSumsCertified) :
    seqTruncNorm 1472
      (fun k => (miniBandIntSeq 0 633 k : ℝ) / (2 : ℝ) ^ 108 -
        (exactMiniBandPoly 0 633).coeff k) ≤
      206171000 / (2 : ℝ) ^ 54 := by
  have hband := miniBand_truncNorm_err_le hrow (nLo := 0) (count := 633) (by decide)
  simp only [zero_add] at hband
  refine hband.trans ?_
  have hchg := sum_rowErrCharge_le hrow
  clear hrow hband
  have hdiv : (0 : ℝ) < (2 : ℝ) ^ 54 := by positivity
  refine div_le_div_of_nonneg_right ?_ (le_of_lt hdiv)
  linarith

private lemma abstract_head_surplus_ge
    (M : ℕ → ℤ) (E : ℕ → ℝ) (C : ℕ → ℝ)
    (hc1 : C 1 = (π / 2) * E 0)
    (htail : (∑ j ∈ Finset.range 2943, |C (j + 2)|) =
      (π / 2) * ∑ j ∈ Finset.range 1471, |E (j + 1)|)
    (hraw_z : certifiedHeadRawSurplusFloor108 ≤
      M 0 - ∑ j ∈ Finset.range 1471, |M (j + 1)|)
    (herr : seqTruncNorm 1472 (fun k => (M k : ℝ) / (2 : ℝ) ^ 108 - E k) ≤
      206171000 / (2 : ℝ) ^ 54) :
    (88263153 / 100000000 : ℝ) ≤
      C 1 - ∑ j ∈ Finset.range 2943, |C (j + 2)| := by
  rw [hc1, htail, ← mul_sub]
  let A : ℕ → ℝ := fun k => (M k : ℝ) / (2 : ℝ) ^ 108
  have hraw_r :
      (certifiedHeadRawSurplusFloor108 : ℝ) / (2 : ℝ) ^ 108 ≤
        A 0 - ∑ j ∈ Finset.range 1471, |A (j + 1)| := by
    have hc : (certifiedHeadRawSurplusFloor108 : ℝ) ≤
        ((M 0 - ∑ j ∈ Finset.range 1471, |M (j + 1)| : ℤ) : ℝ) :=
      Int.cast_le.mpr hraw_z
    have hdiv_pos : (0 : ℝ) < (2 : ℝ) ^ 108 := by positivity
    have hdiv := div_le_div_of_nonneg_right hc (le_of_lt hdiv_pos)
    refine hdiv.trans (le_of_eq ?_)
    dsimp only [A]
    rw [Int.cast_sub, Int.cast_sum, sub_div, Finset.sum_div]
    refine congrArg (fun x => (M 0 : ℝ) / (2 : ℝ) ^ 108 - x) ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Int.cast_abs, abs_div, abs_of_pos hdiv_pos]
  clear hraw_z
  have hdiff :
      (A 0 - ∑ j ∈ Finset.range 1471, |A (j + 1)|) - seqTruncNorm 1472 (fun k => A k - E k) ≤
        E 0 - ∑ j ∈ Finset.range 1471, |E (j + 1)| := by
    have hnorm_split :
        seqTruncNorm 1472 (fun k => A k - E k) =
          |A 0 - E 0| + ∑ j ∈ Finset.range 1471, |A (j + 1) - E (j + 1)| := by
      unfold seqTruncNorm
      rw [show (1472 : ℕ) = 1471 + 1 from rfl, Finset.sum_range_succ', add_comm]
    have h0 : A 0 - |A 0 - E 0| ≤ E 0 := by
      have := le_abs_self (A 0 - E 0)
      linarith
    have htail_le :
        (∑ j ∈ Finset.range 1471, |E (j + 1)|) ≤
          (∑ j ∈ Finset.range 1471, |A (j + 1)|) +
            (∑ j ∈ Finset.range 1471, |A (j + 1) - E (j + 1)|) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have htri := abs_add_le (A (j + 1)) (E (j + 1) - A (j + 1))
      rw [add_sub_cancel, abs_sub_comm] at htri
      exact htri
    linarith
  have herrA : seqTruncNorm 1472 (fun k => A k - E k) ≤ 206171000 / (2 : ℝ) ^ 54 := herr
  have hE_ge :
      (certifiedHeadRawSurplusFloor108 : ℝ) / (2 : ℝ) ^ 108 - 206171000 / (2 : ℝ) ^ 54 ≤
        E 0 - ∑ j ∈ Finset.range 1471, |E (j + 1)| := by
    linarith
  unfold certifiedHeadRawSurplusFloor108 at hE_ge
  have hpi2 : (314159265358979323846 / 100000000000000000000 : ℝ) / 2 ≤ π / 2 := by
    linarith [Real.pi_gt_d20]
  have hpos_val :
      (0 : ℝ) ≤ ((182347218012278997599555888637495 : ℤ) : ℝ) / (2 : ℝ) ^ 108 -
        206171000 / (2 : ℝ) ^ 54 := by norm_num
  have hm1 :
      ((314159265358979323846 / 100000000000000000000 : ℝ) / 2) *
        (((182347218012278997599555888637495 : ℤ) : ℝ) / (2 : ℝ) ^ 108 -
          206171000 / (2 : ℝ) ^ 54) ≤
      (π / 2) * (E 0 - ∑ j ∈ Finset.range 1471, |E (j + 1)|) := by
    have ha := mul_le_mul_of_nonneg_right hpi2 hpos_val
    have hb := mul_le_mul_of_nonneg_left hE_ge (by positivity : (0 : ℝ) ≤ π / 2)
    exact ha.trans hb
  have hnum_final :
      (88263153 / 100000000 : ℝ) ≤
        ((314159265358979323846 / 100000000000000000000 : ℝ) / 2) *
          (((182347218012278997599555888637495 : ℤ) : ℝ) / (2 : ℝ) ^ 108 -
            206171000 / (2 : ℝ) ^ 54) := by norm_num
  exact hnum_final.trans hm1

attribute [local irreducible] miniBandIntSeq exactMiniBandPoly cTableApprox

private lemma cTableApprox_one_eq :
    cTableApprox 1 = (π / 2) * (exactMiniBandPoly 0 633).coeff 0 :=
  cTableApprox_odd_eq_exactMiniBandPoly_coeff (k := 0) (by decide)

private lemma cTableApprox_tail_sum_eq :
    (∑ j ∈ Finset.range 2943, |cTableApprox (j + 2)|) =
      (π / 2) * ∑ j ∈ Finset.range 1471, |(exactMiniBandPoly 0 633).coeff (j + 1)| := by
  rw [sum_abs_cTableApprox_tail_eq, Finset.mul_sum,
      Finset.sum_Ico_eq_sum_range (fun k => |cTableApprox (2 * k + 1)|) 1 1472,
      show 1472 - 1 = 1471 from rfl]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_lt : j + 1 < 1472 := by rw [Finset.mem_range] at hj; omega
  rw [Nat.add_comm 1 j, cTableApprox_odd_eq_exactMiniBandPoly_coeff hj_lt, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < π / 2)]

/-- **Certified Head Contraction Surplus Theorem**:
Given the closed finite integer certificate `HeadContractionSurplusCertified`
(discharged by `certificates/real-grothendieck-constant`), the 5-stream doubly-periodic
Gaussian rounding kernel `(doublyPeriodicShift, pengPreprocessorPoly)` with table-approximated
Mehler coefficients `cTableApprox` satisfies
`cTableApprox 1 - ∑_{m = 2}^{2944} |cTableApprox m| ≥ 88263153 / 100000000 = 0.88263153`
(exceeding the `88263148 / 100000000 = 0.88263148` threshold required for `K_G^ℝ < 1.779685`). -/
theorem cTableApprox_head_surplus_ge (hcert : HeadContractionSurplusCertified) :
    (88263153 / 100000000 : ℝ) ≤
      cTableApprox 1 - ∑ j ∈ Finset.range 2943, |cTableApprox (j + 2)| :=
  abstract_head_surplus_ge
    (miniBandIntSeq 0 633) (fun k => (exactMiniBandPoly 0 633).coeff k) cTableApprox
    cTableApprox_one_eq cTableApprox_tail_sum_eq hcert.2 (fullBand_truncNorm_err_le hcert.1)

end

end TruthMines.RealGrothendieckConstant
