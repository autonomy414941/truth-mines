import TruthMines.RealGrothendieckConstant.InnerWaveHermiteBounds
import TruthMines.RealGrothendieckConstant.OuterHermiteFourierCertificate
import TruthMines.RealGrothendieckConstant.InnerWaveHighFreqChecker

/-!
# Soundness of the Inner Wave Hermite–Fourier Engine and 4D Box Approximation

Connects `OuterHermiteFourierCertificate` (`exists_outerProfile_err_sq_le`),
`OuterHermiteFactorSoundness` (`outerMatrixColSq_le`), `InnerWaveCarrierNormChecker`,
`InnerWaveGaussLowChecker`, `InnerWaveGaussModeChecker`, and the 14 `InnerWave*Checker`
certificates through `InnerWaveStageFastEngine` to prove
`sum_sq_hermiteSignCoeff_sub_tableHermiteApprox_le`:

`(∑ jb ∈ headOddIndexSet, (hermiteSignCoeff doublyPeriodicShift jb - tableHermiteApprox jb) ^ 2)`
`  ≤ (39 / 100000000 : ℝ) ^ 2`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 200000
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 20000

open scoped BigOperators Real
open MeasureTheory ProbabilityTheory

namespace TruthMines.RealGrothendieckConstant

noncomputable section

/-! ## 1. Quantized Inner Hermite Table, Odd-Parity Box, and Parity Vanishing -/

/-- Quantized 1D even-degree Hermite coefficient `H_ev(n, r) = packed36Coeff(row_n, r) / 2^32`. -/
def innerQuantEven (n r : ℕ) : ℝ :=
  (packed36Coeff (allInnerEvenRows36.getD n 0) r : ℝ) / (2 : ℝ) ^ 32

/-- Quantized 1D odd-degree Hermite coefficient `H_od(n, r) = packed36Coeff(row_n, r) / 2^32`. -/
def innerQuantOdd (n r : ℕ) : ℝ :=
  (packed36Coeff (allInnerOddRows36.getD n 0) r : ℝ) / (2 : ℝ) ^ 32

/-- Complex 1D quantized Hermite coefficient of `exp(i (n / 4) B(y))` at degree `k`. -/
def innerQuantComplex (n k : ℕ) : ℂ :=
  if k % 2 = 0 then (innerQuantEven n (k / 2) : ℂ)
  else Complex.I * (innerQuantOdd n (k / 2) : ℂ)

/-- Real signed companion `(-1)^(k/2) * H_{k%2}(n, k/2)` satisfying `innerQuantComplex n k = I^k * r`. -/
def innerQuantSignedReal (n k : ℕ) : ℝ :=
  (-1 : ℝ) ^ (k / 2) *
    (if k % 2 = 0 then innerQuantEven n (k / 2) else innerQuantOdd n (k / 2))

lemma innerQuantComplex_eq_I_pow (n k : ℕ) :
    innerQuantComplex n k = Complex.I ^ k * (innerQuantSignedReal n k : ℂ) := by
  have hI : Complex.I ^ k = Complex.I ^ (2 * (k / 2) + k % 2) := by
    rw [Nat.div_add_mod]
  rw [hI]
  unfold innerQuantComplex innerQuantSignedReal
  rcases Nat.mod_two_eq_zero_or_one k with hm | hm
  · simp only [hm, add_zero, pow_mul, Complex.I_sq, ↓reduceIte]
    push_cast
    rw [← mul_assoc, ← mul_pow]
    norm_num
  · have hne : k % 2 ≠ 0 := by omega_safe
    simp only [hm, hne, pow_add, pow_one, pow_mul, Complex.I_sq, ↓reduceIte]
    push_cast
    have h1 :
        ((-1 : ℂ) ^ (k / 2) * Complex.I) *
          ((-1 : ℂ) ^ (k / 2) * (innerQuantOdd n (k / 2) : ℂ)) =
        ((-1 : ℂ) * (-1 : ℂ)) ^ (k / 2) * (Complex.I * (innerQuantOdd n (k / 2) : ℂ)) := by
      rw [mul_pow]; ring
    rw [h1]
    norm_num

lemma prod_innerQuantComplex_eq (n : ℕ) (β : Fin 4 → ℕ) :
    (∏ r : Fin 4, innerQuantComplex n (β r)) =
      Complex.I ^ (∑ r : Fin 4, β r) *
        ((∏ r : Fin 4, innerQuantSignedReal n (β r) : ℝ) : ℂ) := by
  simp_rw [innerQuantComplex_eq_I_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Complex.ofReal_prod]

/-- 4D auxiliary Hermite degree box `[0, 2944)⁴`. -/
def auxDegreeBox : Finset (Fin 4 → ℕ) :=
  Fintype.piFinset fun _ : Fin 4 => Finset.range 2944

/-- Full 5D Cartesian Hermite degree box `[0, 2944) × [0, 2944)⁴`. -/
def headFullBox : Finset (ℕ × (Fin 4 → ℕ)) :=
  (Finset.range 2944) ×ˢ auxDegreeBox

/-- Odd-total-degree subset of `headFullBox` covering all odd multi-indices of degree `≤ 2944`. -/
def headOddIndexSet : Finset (ℕ × (Fin 4 → ℕ)) :=
  headFullBox.filter fun jb => Odd (jb.1 + ∑ r : Fin 4, jb.2 r)

theorem mem_headOddIndexSet (jb : ℕ × (Fin 4 → ℕ))
    (hodd : Odd (jb.1 + ∑ r : Fin 4, jb.2 r))
    (hle : jb.1 + (∑ r : Fin 4, jb.2 r) ≤ 2943 + 1) :
    jb ∈ headOddIndexSet := by
  rw [headOddIndexSet, Finset.mem_filter]
  refine ⟨?_, hodd⟩
  rcases hodd with ⟨m, hm⟩
  have hlt : jb.1 + ∑ r : Fin 4, jb.2 r < 2944 := by omega_safe
  rw [headFullBox, Finset.mem_product, Finset.mem_range]
  refine ⟨by omega_safe, ?_⟩
  rw [auxDegreeBox, Fintype.mem_piFinset]
  intro r
  rw [Finset.mem_range]
  have hr : jb.2 r ≤ ∑ r' : Fin 4, jb.2 r' :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
  omega_safe

/-- Reconstructed 5D Hermite–Fourier table approximation to `hermiteSignCoeff doublyPeriodicShift`. -/
def tableHermiteApprox (jb : ℕ × (Fin 4 → ℕ)) : ℝ :=
  if jb.1 % 2 = 0 then
    ∑ n ∈ Finset.range 633,
      outerEvenMatrix (jb.1 / 2) n * (∏ r : Fin 4, innerQuantComplex n (jb.2 r)).im
  else
    ∑ n ∈ Finset.range 633,
      outerOddMatrix (jb.1 / 2) n * (∏ r : Fin 4, innerQuantComplex n (jb.2 r)).re

/-- `tableHermiteApprox` vanishes identically whenever `jb.1 + ∑ r, jb.2 r` is even. -/
theorem tableHermiteApprox_eq_zero_of_even {jb : ℕ × (Fin 4 → ℕ)}
    (hev : Even (jb.1 + ∑ r : Fin 4, jb.2 r)) :
    tableHermiteApprox jb = 0 := by
  rcases hev with ⟨m, hm⟩
  unfold tableHermiteApprox
  split_ifs with hj
  · refine Finset.sum_eq_zero fun n _ => ?_
    rw [prod_innerQuantComplex_eq]
    have hsum_ev : ∑ r : Fin 4, jb.2 r = 2 * (m - jb.1 / 2) := by omega_safe
    rw [hsum_ev, pow_mul, Complex.I_sq]
    have hreal :
        ((-1 : ℂ) ^ (m - jb.1 / 2) *
          ((∏ r : Fin 4, innerQuantSignedReal n (jb.2 r) : ℝ) : ℂ)).im = 0 := by
      have hc : (-1 : ℂ) ^ (m - jb.1 / 2) *
          ((∏ r : Fin 4, innerQuantSignedReal n (jb.2 r) : ℝ) : ℂ) =
          ((((-1 : ℝ) ^ (m - jb.1 / 2) *
            ∏ r : Fin 4, innerQuantSignedReal n (jb.2 r) : ℝ)) : ℂ) := by
        push_cast; rfl
      rw [hc, Complex.ofReal_im]
    rw [hreal, mul_zero]
  · refine Finset.sum_eq_zero fun n _ => ?_
    rw [prod_innerQuantComplex_eq]
    have hsum_od : ∑ r : Fin 4, jb.2 r = 2 * (m - jb.1 / 2 - 1) + 1 := by omega_safe
    rw [hsum_od, pow_add, pow_one, pow_mul, Complex.I_sq]
    have him :
        (((-1 : ℂ) ^ (m - jb.1 / 2 - 1) * Complex.I) *
          ((∏ r : Fin 4, innerQuantSignedReal n (jb.2 r) : ℝ) : ℂ)).re = 0 := by
      have hc : ((-1 : ℂ) ^ (m - jb.1 / 2 - 1) * Complex.I) *
          ((∏ r : Fin 4, innerQuantSignedReal n (jb.2 r) : ℝ) : ℂ) =
          ((((-1 : ℝ) ^ (m - jb.1 / 2 - 1) *
            ∏ r : Fin 4, innerQuantSignedReal n (jb.2 r) : ℝ)) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_self]
    rw [him, mul_zero]

/-- Exact 1D complex Hermite coefficient of `exp(i (n / 4) innerPeriodicWave(y))`. -/
def innerExactComplex (n k : ℕ) : ℂ :=
  hermiteComplexCoeff
    (fun y : ℝ => Complex.exp (((((n : ℝ) / 4) * innerPeriodicWave y : ℝ) : ℂ) * Complex.I)) k

/-- Intermediate Hermite projection replacing `condHermiteProfile j ∘ outerPeriodicShift` by `outerApproxProfile j`. -/
def midHermiteApprox (jb : ℕ × (Fin 4 → ℕ)) : ℝ :=
  ∫ x, outerApproxProfile jb.1 (∑ r : Fin 4, innerPeriodicWave (x r)) *
    auxHermiteProd jb.2 x ∂(auxStdGaussian 4)

lemma measurable_innerPeriodicWave : Measurable innerPeriodicWave :=
  (continuous_sinePolyDeriv 10 innerHarmonicAmp innerHarmonicFreq 0).measurable

lemma sum_sq_norm_innerExactComplex_le_one (n : ℕ) :
    (∑ k ∈ Finset.range 2944, ‖innerExactComplex n k‖ ^ 2) ≤ 1 := by
  let F : ℝ → ℂ := fun y =>
    Complex.exp (((((n : ℝ) / 4) * innerPeriodicWave y : ℝ) : ℂ) * Complex.I)
  have hF_meas : Measurable F := by
    refine Complex.continuous_exp.measurable.comp ?_
    exact (Complex.continuous_ofReal.measurable.comp
      (measurable_const.mul measurable_innerPeriodicWave)).mul_const Complex.I
  have hb := sum_sq_normHermite_complex_sub_le hF_meas measurable_const
    (M := 1) (η := 1)
    (fun y => by dsimp only [F]; rw [Complex.norm_exp_ofReal_mul_I])
    (fun y => by dsimp only [F]; rw [sub_zero, Complex.norm_exp_ofReal_mul_I])
    (Finset.range 2944)
  simpa [innerExactComplex, hermiteComplexCoeff, F] using hb

/-! ## 2. Outer Profile Bessel Transfer, Row-`0` Exactness, and Carrier `ℓ²` Norm Bounds -/

lemma midHermiteApprox_eq_sum (jb : ℕ × (Fin 4 → ℕ)) :
    midHermiteApprox jb =
      if jb.1 % 2 = 0 then
        ∑ n ∈ Finset.range 633,
          outerEvenMatrix (jb.1 / 2) n * (∏ r : Fin 4, innerExactComplex n (jb.2 r)).im
      else
        ∑ n ∈ Finset.range 633,
          outerOddMatrix (jb.1 / 2) n * (∏ r : Fin 4, innerExactComplex n (jb.2 r)).re := by
  have haux_int : Integrable (auxHermiteProd jb.2) (auxStdGaussian 4) :=
    (memLp_auxHermiteProd jb.2).integrable one_le_two
  have hsum_meas : Measurable (fun x : Fin 4 → ℝ => ∑ r : Fin 4, innerPeriodicWave (x r)) :=
    Finset.measurable_sum _ fun r _ => measurable_innerPeriodicWave.comp (measurable_pi_apply r)
  unfold midHermiteApprox outerApproxProfile
  split_ifs with hj
  · unfold evalSin8Pi
    have hfun :
        (fun x : Fin 4 → ℝ =>
          (∑ n ∈ Finset.Icc 1 632,
            outerEvenMatrix (jb.1 / 2) n *
              Real.sin ((n : ℝ) * ((∑ r : Fin 4, innerPeriodicWave (x r)) / 4))) *
            auxHermiteProd jb.2 x) =
        fun x : Fin 4 → ℝ =>
          ∑ n ∈ Finset.Icc 1 632,
            outerEvenMatrix (jb.1 / 2) n *
              (auxHermiteProd jb.2 x *
                Real.sin (((n : ℝ) / 4) * ∑ r : Fin 4, innerPeriodicWave (x r))) := by
      ext x
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ => ?_
      have harg : (n : ℝ) * ((∑ r : Fin 4, innerPeriodicWave (x r)) / 4) =
          ((n : ℝ) / 4) * ∑ r : Fin 4, innerPeriodicWave (x r) := by ring
      rw [harg]; ring
    have hint_n : ∀ n ∈ Finset.Icc 1 632,
        Integrable (fun x : Fin 4 → ℝ =>
          outerEvenMatrix (jb.1 / 2) n *
            (auxHermiteProd jb.2 x *
              Real.sin (((n : ℝ) / 4) * ∑ r : Fin 4, innerPeriodicWave (x r))))
          (auxStdGaussian 4) := by
      intro n _
      refine Integrable.const_mul ?_ _
      refine haux_int.norm.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
      · exact ((measurable_auxHermiteProd jb.2).mul
          (Real.continuous_sin.measurable.comp
            (measurable_const.mul hsum_meas))).aestronglyMeasurable
      · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
    rw [hfun, integral_finsetSum _ hint_n]
    have hsplit : Finset.range 633 = insert 0 (Finset.Icc 1 632) := by
      ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega_safe
    rw [hsplit, Finset.sum_insert (by simp)]
    rw [outerEvenMatrix_zero, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [integral_const_mul,
      integral_auxHermiteProd_mul_sin_sum innerPeriodicWave measurable_innerPeriodicWave]
    rfl
  · unfold evalCos8Pi
    have hcos_sum : ∀ s : ℝ,
        outerOddMatrix (jb.1 / 2) 0 +
          (∑ n ∈ Finset.Icc 1 632, outerOddMatrix (jb.1 / 2) n * Real.cos ((n : ℝ) * (s / 4))) =
        ∑ n ∈ Finset.range 633,
          outerOddMatrix (jb.1 / 2) n * Real.cos (((n : ℝ) / 4) * s) := by
      intro s
      have hsplit : Finset.range 633 = insert 0 (Finset.Icc 1 632) := by
        ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega_safe
      rw [hsplit, Finset.sum_insert (by simp)]
      simp only [Nat.cast_zero, zero_div, zero_mul, Real.cos_zero, mul_one]
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      have harg : (n : ℝ) * (s / 4) = ((n : ℝ) / 4) * s := by ring
      rw [harg]
    simp_rw [hcos_sum]
    have hfun :
        (fun x : Fin 4 → ℝ =>
          (∑ n ∈ Finset.range 633,
            outerOddMatrix (jb.1 / 2) n *
              Real.cos (((n : ℝ) / 4) * ∑ r : Fin 4, innerPeriodicWave (x r))) *
            auxHermiteProd jb.2 x) =
        fun x : Fin 4 → ℝ =>
          ∑ n ∈ Finset.range 633,
            outerOddMatrix (jb.1 / 2) n *
              (auxHermiteProd jb.2 x *
                Real.cos (((n : ℝ) / 4) * ∑ r : Fin 4, innerPeriodicWave (x r))) := by
      ext x; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun n _ => by ring
    have hint_n : ∀ n ∈ Finset.range 633,
        Integrable (fun x : Fin 4 → ℝ =>
          outerOddMatrix (jb.1 / 2) n *
            (auxHermiteProd jb.2 x *
              Real.cos (((n : ℝ) / 4) * ∑ r : Fin 4, innerPeriodicWave (x r))))
          (auxStdGaussian 4) := by
      intro n _
      refine Integrable.const_mul ?_ _
      refine haux_int.norm.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
      · exact ((measurable_auxHermiteProd jb.2).mul
          (Real.continuous_cos.measurable.comp
            (measurable_const.mul hsum_meas))).aestronglyMeasurable
      · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    rw [hfun, integral_finsetSum _ hint_n]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [integral_const_mul,
      integral_auxHermiteProd_mul_cos_sum innerPeriodicWave measurable_innerPeriodicWave]
    rfl

lemma sum_sq_hermiteSignCoeff_sub_midHermiteApprox_le :
    (∑ jb ∈ headFullBox,
      (hermiteSignCoeff doublyPeriodicShift jb - midHermiteApprox jb) ^ 2) ≤
      (28 / 100000000 : ℝ) ^ 2 := by
  obtain ⟨err, _, herr_bd, herr_sq⟩ := exists_outerProfile_err_sq_le
  have hsum_meas : Measurable (fun x : Fin 4 → ℝ => ∑ r : Fin 4, innerPeriodicWave (x r)) :=
    Finset.measurable_sum _ fun r _ => measurable_innerPeriodicWave.comp (measurable_pi_apply r)
  rw [headFullBox, Finset.sum_product]
  refine (Finset.sum_le_sum fun j hj => ?_).trans herr_sq
  rw [Finset.mem_range] at hj
  have hQ_meas : Measurable (fun x : Fin 4 → ℝ =>
      outerApproxProfile j (∑ r : Fin 4, innerPeriodicWave (x r))) :=
    (measurable_outerApproxProfile j).comp hsum_meas
  exact sum_sq_hermiteSignCoeff_sub_le measurable_doublyPeriodicShift hQ_meas j
    (fun x => herr_bd j hj (∑ r : Fin 4, innerPeriodicWave (x r))) auxDegreeBox

lemma packedCoeff_eq_natLimb_inner (u idx : ℕ) :
    packed36Coeff u idx = (natLimb 36 u idx : ℤ) - (2 ^ 35 : ℤ) := by
  unfold packed36Coeff natLimb
  have h36 : (1 <<< 36) - 1 = 2 ^ 36 - 1 := by decide
  have h35 : (1 <<< 35 : ℕ) = 2 ^ 35 := by decide
  rw [h36, h35, nat_and_two_pow_sub_one, nat_shiftRight_eq_div_pow, mul_comm 36 idx]
  push_cast; rfl

lemma innerStaticHeader_facts :
    2 ^ 62 ≤ innerExpNeg128Lo63 ∧
    innerExpNeg128Hi63 < 2 ^ 63 ∧
    innerInv8SqrtNorm.length = 2943 ∧
    (∀ k < 2943,
      let (lo, hi, sh) := innerInv8SqrtNorm.getD k (0, 0, 0)
      2 ^ 62 ≤ lo ∧ hi = lo + 1 ∧ hi < 2 ^ 63 ∧
      lo * lo * (64 * (k + 1)) ≤ 2 ^ (2 * sh) ∧
      2 ^ (2 * sh) ≤ hi * hi * (64 * (k + 1))) ∧
    allInnerEvenRows36.length = 633 ∧
    allInnerOddRows36.length = 633 ∧
    allInnerEvenRows36.headD 0 = repLimbMask 1472 36 (2 ^ 35) + 2 ^ 32 ∧
    allInnerOddRows36.headD 0 = repLimbMask 1472 36 (2 ^ 35) ∧
    innerGaussWindowSpecs.length = 511 := by
  have h := innerStaticHeader_ok
  unfold verifyInnerStaticHeader at h
  simp only [withStrictNat_eq, repLimbMaskStrict_eq, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hlo62, _⟩, hhi63⟩, _⟩, _⟩, ⟨hinv_len, hinv_chk⟩⟩,
    ⟨⟨⟨hev_len, hod_len⟩, hev0⟩, hod0⟩⟩, hwin_len⟩
  have hm62 : (1 <<< 62 : ℕ) = 2 ^ 62 := by decide
  have hm63 : (1 <<< 63 : ℕ) = 2 ^ 63 := by decide
  have hm35 : (1 <<< 35 : ℕ) = 2 ^ 35 := by decide
  have hm32 : (1 <<< 32 : ℕ) = 2 ^ 32 := by decide
  refine ⟨hm62 ▸ hlo62, hm63 ▸ hhi63, hinv_len, ?_, hev_len, hod_len,
    by simpa [hm35, hm32] using hev0, by simpa [hm35] using hod0, hwin_len⟩
  have hwalk : ∀ (xs : List (ℕ × ℕ × ℕ)) (base : ℕ),
      verifyInnerStaticHeader.checkInv (1 <<< 62) (1 <<< 63) base xs = true →
      ∀ idx < xs.length,
        let (lo, hi, sh) := xs.getD idx (0, 0, 0)
        2 ^ 62 ≤ lo ∧ hi = lo + 1 ∧ hi < 2 ^ 63 ∧
        lo * lo * (64 * (base + idx + 1)) ≤ 2 ^ (2 * sh) ∧
        2 ^ (2 * sh) ≤ hi * hi * (64 * (base + idx + 1)) := by
    intro xs
    induction xs with
    | nil => intro _ _ idx hidx; simp at hidx
    | cons x rest ih =>
        rcases x with ⟨lo, hi, sh⟩
        intro base hchk idx hidx
        simp only [verifyInnerStaticHeader.checkInv, Bool.and_eq_true,
          beq_iff_eq, decide_eq_true_eq] at hchk
        rcases hchk with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, hrest⟩
        have hsh : (1 <<< (2 * sh) : ℕ) = 2 ^ (2 * sh) := by
          rw [Nat.shiftLeft_eq, one_mul]
        rcases idx with _ | idx
        · simp only [List.getD, List.getElem?_cons_zero, Option.getD_some, Nat.add_zero]
          exact ⟨hm62 ▸ h1, h2, hm63 ▸ h3, hsh ▸ h4, hsh ▸ h5⟩
        · simp only [List.getD, List.getElem?_cons_succ]
          have hsub := ih (base + 1) hrest idx (Nat.lt_of_succ_lt_succ hidx)
          simp only [List.getD] at hsub
          have hadd : base + 1 + idx + 1 = base + (idx + 1) + 1 := by omega_safe
          rwa [hadd] at hsub
  intro k hk
  have hsub := hwalk innerInv8SqrtNorm 0 hinv_chk k (hinv_len ▸ hk)
  simpa using hsub

lemma innerQuantComplex_zero_eq {k : ℕ} (hk : k < 2944) :
    innerQuantComplex 0 k = innerExactComplex 0 k := by
  rcases innerStaticHeader_facts with ⟨_, _, _, _, _, _, hev0, hod0, _⟩
  have hget_head : ∀ (L : List ℕ), L.getD 0 0 = L.headD 0 := fun L => by cases L <;> rfl
  have hget_ev : allInnerEvenRows36.getD 0 0 = repLimbMask 1472 36 (2 ^ 35) + 2 ^ 32 := by
    rw [hget_head]; exact hev0
  have hget_od : allInnerOddRows36.getD 0 0 = repLimbMask 1472 36 (2 ^ 35) := by
    rw [hget_head]; exact hod0
  have hexact0 : innerExactComplex 0 k = if k = 0 then 1 else 0 := by
    unfold innerExactComplex hermiteComplexCoeff
    have hfun : (fun y : ℝ =>
        (normHermite k y : ℂ) *
          Complex.exp (((((0 : ℕ) : ℝ) / 4 * innerPeriodicWave y : ℝ) : ℂ) * Complex.I)) =
        fun y : ℝ => ((normHermite k y * normHermite 0 y : ℝ) : ℂ) := by
      ext y
      have h0 : normHermite 0 y = 1 := by simp [normHermite]
      rw [h0]; simp
    rw [hfun, integral_complex_ofReal, integral_normHermite_mul_normHermite]
    by_cases hk0 : k = 0 <;> simp [hk0]
  rw [hexact0]
  unfold innerQuantComplex innerQuantEven innerQuantOdd
  rw [hget_ev, hget_od, packedCoeff_eq_natLimb_inner, packedCoeff_eq_natLimb_inner]
  have hrep_od : repLimbMask 1472 36 (2 ^ 35) =
      ∑ i ∈ Finset.range 1472, (2 ^ 35) * (2 ^ 36) ^ i :=
    repLimbMask_eq_sum 1472 36 (2 ^ 35) (by decide) (by decide)
  have hrep_ev : repLimbMask 1472 36 (2 ^ 35) + 2 ^ 32 =
      ∑ i ∈ Finset.range 1472,
        (if i = 0 then 2 ^ 35 + 2 ^ 32 else 2 ^ 35) * (2 ^ 36) ^ i := by
    rw [hrep_od, Finset.sum_range_succ' _ 1471, Finset.sum_range_succ' _ 1471]
    simp only [↓reduceIte, Nat.succ_ne_zero, pow_zero, mul_one]
    generalize (∑ x ∈ Finset.range 1471, 2 ^ 35 * (2 ^ 36) ^ (x + 1)) = S
    omega_safe
  have hr_lt : k / 2 < 1472 := by omega_safe
  rw [hrep_ev, hrep_od,
    natLimb_sum_pow_eq 36 1472 (by decide) _ (fun i _ => by split_ifs <;> decide) (k / 2) hr_lt,
    natLimb_sum_pow_eq 36 1472 (by decide) _ (fun _ _ => by decide) (k / 2) hr_lt]
  by_cases hk0 : k = 0
  · subst hk0; norm_num
  · by_cases hmod : k % 2 = 0
    · have hr_ne : k / 2 ≠ 0 := by omega_safe
      simp [hk0, hmod, hr_ne]
    · simp [hk0, hmod]

private lemma buildQuads_8_eq {α : Type} (mkPlane : ℕ → ℕ)
    (kf : List (ℕ × ℕ × ℕ × ℕ) → α) :
    swarSumSqRow36CPS.buildQuads mkPlane 8 [] kf =
      kf [(mkPlane 31, mkPlane 30, mkPlane 29, mkPlane 28),
          (mkPlane 27, mkPlane 26, mkPlane 25, mkPlane 24),
          (mkPlane 23, mkPlane 22, mkPlane 21, mkPlane 20),
          (mkPlane 19, mkPlane 18, mkPlane 17, mkPlane 16),
          (mkPlane 15, mkPlane 14, mkPlane 13, mkPlane 12),
          (mkPlane 11, mkPlane 10, mkPlane 9, mkPlane 8),
          (mkPlane 7, mkPlane 6, mkPlane 5, mkPlane 4),
          (mkPlane 3, mkPlane 2, mkPlane 1, mkPlane 0)] := by
  iterate 8 (unfold swarSumSqRow36CPS.buildQuads; simp only [withStrictNat_eq])
  unfold swarSumSqRow36CPS.buildQuads
  rfl

private lemma swarSumSqRowInnerCPS_sound (u36 : ℕ) :
    let absSpec := mkSwarSumSpecStrict 1472 36 35 0
    let cap33Mask := repLimbMaskStrict 1472 36 ((1 <<< 33) - 1)
    let exp36To80 := mkExpandStrideSteps 11 36 80
    let one80 := repLimbMaskStrict 1472 80 1
    let limbMask80 := (1 <<< 80) - 1
    let foldSpec80 := mkSwarSumSpecStrict 1472 80 78 11
    ∀ {g : Bool} {sq : ℕ},
      swarSumSqRow36CPS absSpec cap33Mask exp36To80 one80 limbMask80 foldSpec80.folds u36
        (fun gOut sqOut => gOut = g ∧ sqOut = sq) →
      g = true →
      sq = ∑ r ∈ Finset.range 1472, (packed36Coeff u36 r).natAbs ^ 2 := by
  intro absSpec cap33Mask exp36To80 one80 limbMask80 foldSpec80 g sq hrun hg_true
  subst hg_true
  unfold swarSumSqRow36CPS at hrun
  simp only [withStrictNat_eq, withStrictBool_eq, buildQuads_8_eq] at hrun
  rcases hrun with ⟨hg, hsq_eq⟩
  simp only [absSpec, mkSwarSumSpecStrict_eq, swarAbsPackedStrict_eq] at hsq_eq
  subst hsq_eq
  simp only [absSpec, cap33Mask, mkSwarSumSpecStrict_eq, repLimbMaskStrict_eq,
    swarAbsPackedStrict_eq, Bool.and_eq_true, beq_iff_eq] at hg
  rcases hg with ⟨hlow, hcap⟩
  have hlow_eq : (mkSwarSumSpec 1472 36 35 0).lowMaskK = repLimbMask 1472 36 (2 ^ 36 - 1) := by
    simp [mkSwarSumSpec, Nat.shiftLeft_eq]
  rw [hlow_eq] at hlow
  obtain ⟨hu_lt, hlimbs⟩ := and_repLimbMask_eq_self_imp 1472 36 36 u36 (by decide) (by decide)
    (by decide) hlow
  set absP := swarAbsPacked (mkSwarSumSpec 1472 36 35 0) u36
  have habs_eq := swarAbsPacked_eq_sum 1472 36 35 0 u36 (by decide) (by decide) (by decide)
    hu_lt hlimbs
  have hm33 : (1 <<< 33) - 1 = 2 ^ 33 - 1 := by decide
  rw [hm33] at hcap
  obtain ⟨_, hcap_limbs⟩ := and_repLimbMask_eq_self_imp 1472 36 33 absP (by decide) (by decide)
    (by decide) hcap
  let a : ℕ → ℕ := fun i => if i < 1472 then (packed36Coeff u36 i).natAbs else 0
  have ha_coeff : ∀ i < 1472,
      (((natLimb 36 u36 i : ℤ) - ((2 ^ 35 : ℕ) : ℤ)).natAbs) = a i := by
    intro i hi
    dsimp only [a]; rw [if_pos hi, packedCoeff_eq_natLimb_inner]; rfl
  have habs_a : absP = ∑ i ∈ Finset.range 1472, a i * (2 ^ 36) ^ i := by
    rw [show absP = _ from habs_eq]
    exact Finset.sum_congr rfl fun i hi => by rw [ha_coeff i (Finset.mem_range.mp hi)]
  have ha_lt36 : ∀ i < 1472, a i < 2 ^ 36 := by
    intro i hi
    rw [← ha_coeff i hi]
    have h1 := hlimbs i hi
    omega_safe
  have ha_lt33 : ∀ i < 1472, a i < 2 ^ 33 := by
    intro i hi
    have hlimb := natLimb_sum_pow_eq 36 1472 (by decide) a ha_lt36 i hi
    rw [← habs_a] at hlimb
    rw [← hlimb]
    exact hcap_limbs i hi
  have ha_lt33_all : ∀ i, a i < 2 ^ 33 := by
    intro i; by_cases hi : i < 1472
    · exact ha_lt33 i hi
    · dsimp only [a]; rw [if_neg hi]; decide
  have habs_2048 : absP = ∑ i ∈ Finset.range (2 ^ 11), a i * (2 ^ 36) ^ i := by
    rw [habs_a]
    have h2048 : (2 ^ 11 : ℕ) = 1472 + 576 := by decide
    rw [h2048, Finset.sum_range_add]
    have htail : ∑ x ∈ Finset.range 576, a (1472 + x) * (2 ^ 36) ^ (1472 + x) = 0 :=
      Finset.sum_eq_zero fun x _ => by dsimp only [a]; rw [if_neg (by omega_safe), zero_mul]
    rw [htail, add_zero]
  set u80 := applyStrideSteps exp36To80 absP
  have hu80_eq : u80 = ∑ i ∈ Finset.range 1472, a i * (2 ^ 80) ^ i := by
    dsimp only [u80, exp36To80]
    rw [habs_2048, applyStrideSteps_mkExpandStrideSteps_eq 11 36 80 (by decide) (by decide)
      (by decide) a (fun i _ => lt_trans (ha_lt33_all i) (by decide))]
    have h2048 : (2 ^ 11 : ℕ) = 1472 + 576 := by decide
    rw [h2048, Finset.sum_range_add]
    have htail : ∑ x ∈ Finset.range 576, a (1472 + x) * (2 ^ 80) ^ (1472 + x) = 0 :=
      Finset.sum_eq_zero fun x _ => by dsimp only [a]; rw [if_neg (by omega_safe), zero_mul]
    rw [htail, add_zero]
  have hplane : ∀ b < 33,
      u80 &&& ((((u80 >>> b) &&& one80) * limbMask80)) =
        ∑ i ∈ Finset.range 1472, (((a i / 2 ^ b) % 2) * a i) * (2 ^ 80) ^ i := by
    intro b hb
    have hone_eq : one80 = ∑ i ∈ Finset.range 1472, 1 * (2 ^ 80) ^ i := by
      dsimp only [one80]; rw [repLimbMaskStrict_eq]
      exact repLimbMask_eq_sum 1472 80 1 (by decide) (by decide)
    have hshr_one : ((u80 >>> b) &&& one80) =
        ∑ i ∈ Finset.range 1472, ((a i / 2 ^ b) % 2) * (2 ^ 80) ^ i := by
      rcases Nat.eq_zero_or_pos b with rfl | hb_pos
      · have hs0 : u80 >>> 0 = u80 := rfl
        rw [hs0, hu80_eq, hone_eq,
          radix_and_eq 80 (by decide) 1472 a (fun _ => 1)
            (fun i _ => lt_trans (ha_lt33_all i) (by decide)) (fun _ _ => by decide)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pow_zero, Nat.div_one, Nat.and_one_is_mod]
      · have hshr := swarParallelShr_eq_sum 1472 80 b (by decide) (by omega_safe) a
          (fun i _ => lt_trans (ha_lt33_all i) (by decide))
        dsimp only at hshr
        have hmask_and : one80 = repLimbMask 1472 80 (2 ^ (80 - b) - 1) &&& one80 := by
          have hrep2 := repLimbMask_eq_sum 1472 80 (2 ^ (80 - b) - 1) (by decide)
            (lt_of_lt_of_le (Nat.sub_lt (by positivity) (by decide))
              (Nat.pow_le_pow_right (by decide) (Nat.sub_le 80 b)))
          rw [hrep2, hone_eq,
            radix_and_eq 80 (by decide) 1472 (fun _ => 2 ^ (80 - b) - 1) (fun _ => 1)
              (fun _ _ => lt_of_lt_of_le (Nat.sub_lt (by positivity) (by decide))
                (Nat.pow_le_pow_right (by decide) (Nat.sub_le 80 b)))
              (fun _ _ => by decide)]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hge1 : 1 ≤ 80 - b := by omega_safe
          have hpos2 : 0 < 2 ^ (80 - b) := by positivity
          have heven : 2 ∣ 2 ^ (80 - b) := dvd_pow_self 2 (by omega_safe)
          rcases heven with ⟨q, hq⟩
          have hodd : (2 ^ (80 - b) - 1) % 2 = 1 := by omega_safe
          rw [Nat.and_one_is_mod, hodd]
        rw [← hu80_eq] at hshr
        rw [hmask_and, ← Nat.and_assoc, hshr, hone_eq,
          radix_and_eq 80 (by decide) 1472 (fun i => a i / 2 ^ b) (fun _ => 1)
            (fun i _ => lt_of_le_of_lt (Nat.div_le_self _ _)
              (lt_trans (ha_lt33_all i) (by decide)))
            (fun _ _ => by decide)]
        refine Finset.sum_congr rfl fun i _ => by rw [Nat.and_one_is_mod]
    have hmul_mask : (((u80 >>> b) &&& one80) * limbMask80) =
        ∑ i ∈ Finset.range 1472, (((a i / 2 ^ b) % 2) * (2 ^ 80 - 1)) * (2 ^ 80) ^ i := by
      have hlm : limbMask80 = 2 ^ 80 - 1 := by decide
      rw [hshr_one, hlm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hmul_mask]
    conv_lhs => rw [hu80_eq]
    rw [radix_and_eq 80 (by decide) 1472 a
      (fun i => ((a i / 2 ^ b) % 2) * (2 ^ 80 - 1))
      (fun i _ => lt_trans (ha_lt33_all i) (by decide))
      (fun i _ => by
        have hmod2 : (a i / 2 ^ b) % 2 = 0 ∨ (a i / 2 ^ b) % 2 = 1 := Nat.mod_two_eq_zero_or_one _
        rcases hmod2 with h0 | h1
        · rw [h0]; decide
        · rw [h1]; decide)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hmod2 : (a i / 2 ^ b) % 2 = 0 ∨ (a i / 2 ^ b) % 2 = 1 := Nat.mod_two_eq_zero_or_one _
    rcases hmod2 with h0 | h1
    · simp [h0]
    · rw [h1, one_mul, one_mul, nat_and_two_pow_sub_one,
        Nat.mod_eq_of_lt (lt_trans (ha_lt33_all i) (by decide))]
  set mkPlane : ℕ → ℕ := fun b => (((u80 >>> b) &&& one80) * limbMask80)
  have hnibble : ∀ (sh : ℕ) (c : ℕ → ℕ), sh + 3 < 33 →
      ((∑ i ∈ Finset.range 1472, (c i * a i) * (2 ^ 80) ^ i) <<< 4) +
        ((u80 &&& mkPlane (sh + 3)) <<< 3) +
        ((u80 &&& mkPlane (sh + 2)) <<< 2) +
        ((u80 &&& mkPlane (sh + 1)) <<< 1) +
        (u80 &&& mkPlane sh) =
      ∑ i ∈ Finset.range 1472,
        ((16 * c i + 8 * ((a i / 2 ^ (sh + 3)) % 2) + 4 * ((a i / 2 ^ (sh + 2)) % 2) +
          2 * ((a i / 2 ^ (sh + 1)) % 2) + ((a i / 2 ^ sh) % 2)) * a i) * (2 ^ 80) ^ i := by
    intro sh c hsh
    dsimp only [mkPlane]
    rw [hplane (sh + 3) (by omega_safe), hplane (sh + 2) (by omega_safe),
        hplane (sh + 1) (by omega_safe), hplane sh (by omega_safe)]
    simp only [Nat.shiftLeft_eq]
    simp_rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hstep_div : ∀ (x sh : ℕ),
      16 * (x / 2 ^ (sh + 4)) + 8 * ((x / 2 ^ (sh + 3)) % 2) +
        4 * ((x / 2 ^ (sh + 2)) % 2) + 2 * ((x / 2 ^ (sh + 1)) % 2) + ((x / 2 ^ sh) % 2) =
      x / 2 ^ sh := by
    intro x sh
    have h1 : x / 2 ^ (sh + 1) = (x / 2 ^ sh) / 2 := by rw [pow_add, Nat.div_div_eq_div_mul]; rfl
    have h2 : x / 2 ^ (sh + 2) = (x / 2 ^ sh) / 4 := by rw [pow_add, Nat.div_div_eq_div_mul]; rfl
    have h3 : x / 2 ^ (sh + 3) = (x / 2 ^ sh) / 8 := by rw [pow_add, Nat.div_div_eq_div_mul]; rfl
    have h4 : x / 2 ^ (sh + 4) = (x / 2 ^ sh) / 16 := by rw [pow_add, Nat.div_div_eq_div_mul]; rfl
    rw [h1, h2, h3, h4]
    omega_safe
  have hinit32 : u80 &&& mkPlane 32 =
      ∑ i ∈ Finset.range 1472, ((a i / 2 ^ 32) * a i) * (2 ^ 80) ^ i := by
    dsimp only [mkPlane]
    rw [hplane 32 (by decide)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hlt2 : a i / 2 ^ 32 < 2 := by
      have := ha_lt33_all i
      omega_safe
    rw [Nat.mod_eq_of_lt hlt2]
  have hquads_eq :
      swarBitSlice4Sq
        [(mkPlane 31, mkPlane 30, mkPlane 29, mkPlane 28),
         (mkPlane 27, mkPlane 26, mkPlane 25, mkPlane 24),
         (mkPlane 23, mkPlane 22, mkPlane 21, mkPlane 20),
         (mkPlane 19, mkPlane 18, mkPlane 17, mkPlane 16),
         (mkPlane 15, mkPlane 14, mkPlane 13, mkPlane 12),
         (mkPlane 11, mkPlane 10, mkPlane 9, mkPlane 8),
         (mkPlane 7, mkPlane 6, mkPlane 5, mkPlane 4),
         (mkPlane 3, mkPlane 2, mkPlane 1, mkPlane 0)] u80 (u80 &&& mkPlane 32) =
      ∑ i ∈ Finset.range 1472, (a i ^ 2) * (2 ^ 80) ^ i := by
    iterate 8 (unfold swarBitSlice4Sq; simp only [withStrictNat_eq])
    unfold swarBitSlice4Sq
    rw [hinit32]
    rw [hnibble 28 (fun i => a i / 2 ^ 32) (by decide)]; simp_rw [hstep_div _ 28]
    rw [hnibble 24 (fun i => a i / 2 ^ 28) (by decide)]; simp_rw [hstep_div _ 24]
    rw [hnibble 20 (fun i => a i / 2 ^ 24) (by decide)]; simp_rw [hstep_div _ 20]
    rw [hnibble 16 (fun i => a i / 2 ^ 20) (by decide)]; simp_rw [hstep_div _ 16]
    rw [hnibble 12 (fun i => a i / 2 ^ 16) (by decide)]; simp_rw [hstep_div _ 12]
    rw [hnibble 8 (fun i => a i / 2 ^ 12) (by decide)]; simp_rw [hstep_div _ 8]
    rw [hnibble 4 (fun i => a i / 2 ^ 8) (by decide)]; simp_rw [hstep_div _ 4]
    rw [hnibble 0 (fun i => a i / 2 ^ 4) (by decide)]; simp_rw [hstep_div _ 0]
    refine Finset.sum_congr rfl fun i _ => by rw [pow_zero, Nat.div_one, sq]
  dsimp only [mkPlane] at hquads_eq
  rw [hquads_eq, swarFoldDownStrict_eq]
  have hfolds_eq : foldSpec80.folds = (mkSwarSumSpec 1472 80 78 11).folds := by
    simp [foldSpec80]
  rw [hfolds_eq]
  let sqPad : ℕ → ℕ := fun i => a i ^ 2
  have hsq_2048 : (∑ i ∈ Finset.range 1472, (a i ^ 2) * (2 ^ 80) ^ i) =
      ∑ i ∈ Finset.range (2 ^ 11), sqPad i * (2 ^ 80) ^ i := by
    have h2048 : (2 ^ 11 : ℕ) = 1472 + 576 := by decide
    rw [h2048, Finset.sum_range_add]
    have htail : ∑ x ∈ Finset.range 576, sqPad (1472 + x) * (2 ^ 80) ^ (1472 + x) = 0 :=
      Finset.sum_eq_zero fun x _ => by dsimp only [sqPad, a]; rw [if_neg (by omega_safe)]; simp
    rw [htail, add_zero]
  rw [hsq_2048]
  have hfold_11 : ∀ (d : ℕ), d ≤ 11 → ∀ (f : ℕ → ℕ),
      (∀ i < 2 ^ d, f i < 2 ^ (66 + (11 - d))) →
      swarFoldDown ((mkSwarSumSpec.buildFolds 80 d []).reverse)
        (∑ i ∈ Finset.range (2 ^ d), f i * (2 ^ 80) ^ i) =
      ∑ i ∈ Finset.range (2 ^ d), f i := by
    intro d
    induction d with
    | zero =>
        intro _ f _
        simp [mkSwarSumSpec.buildFolds, swarFoldDown]
    | succ d ih =>
        intro hd f hf
        have haux : ∀ (m : ℕ) (acc : List (ℕ × ℕ)),
            (mkSwarSumSpec.buildFolds 80 m acc).reverse =
              acc.reverse ++ (mkSwarSumSpec.buildFolds 80 m []).reverse := by
          intro m
          induction m with
          | zero => intro acc; simp [mkSwarSumSpec.buildFolds]
          | succ m ihm =>
              intro acc
              conv_lhs => unfold mkSwarSumSpec.buildFolds
              conv_rhs => unfold mkSwarSumSpec.buildFolds
              rw [ihm, ihm [((1 <<< ((1 <<< m) * 80)) - 1, (1 <<< m) * 80)]]
              simp [List.append_assoc]
        have hrev : (mkSwarSumSpec.buildFolds 80 (d + 1) []).reverse =
            ((1 <<< ((1 <<< d) * 80)) - 1, (1 <<< d) * 80) ::
              (mkSwarSumSpec.buildFolds 80 d []).reverse := by
          conv_lhs => unfold mkSwarSumSpec.buildFolds
          rw [haux]; simp
        rw [hrev, swarFoldDown]
        have hsh : (1 <<< d : ℕ) = 2 ^ d := by rw [Nat.shiftLeft_eq, one_mul]
        rw [hsh]
        have h2d : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
        rw [h2d]
        have hf_w : ∀ i < 2 * 2 ^ d, f i < 2 ^ 80 := fun i hi =>
          lt_of_lt_of_le (hf i (h2d.symm ▸ hi))
            (Nat.pow_le_pow_right (by decide) (by omega_safe))
        rw [swarFoldStep_eq 80 (2 ^ d) f hf_w]
        rw [ih (by omega_safe) (fun i => f i + f (2 ^ d + i))]
        · rw [Finset.sum_add_distrib, ← Finset.sum_range_add, ← two_mul]
        · intro i hi
          have h1 := hf i (by omega_safe)
          have h2 := hf (2 ^ d + i) (by omega_safe)
          have hexp : 66 + (11 - d) = (66 + (11 - (d + 1))) + 1 := by omega_safe
          rw [hexp, pow_succ]
          omega_safe
  dsimp only [mkSwarSumSpec]
  rw [hfold_11 11 (le_refl 11) sqPad]
  · have h2048 : (2 ^ 11 : ℕ) = 1472 + 576 := by decide
    rw [h2048, Finset.sum_range_add]
    have htail : ∑ x ∈ Finset.range 576, sqPad (1472 + x) = 0 :=
      Finset.sum_eq_zero fun x _ => by dsimp only [sqPad, a]; rw [if_neg (by omega_safe)]; simp
    rw [htail, add_zero]
    refine Finset.sum_congr rfl fun r hr => ?_
    dsimp only [sqPad, a]; rw [if_pos (Finset.mem_range.mp hr)]
  · intro i _
    dsimp only [sqPad]
    have h33 := ha_lt33_all i
    have h66 : (2 ^ 33 : ℕ) ^ 2 = 2 ^ (66 + (11 - 11)) := by decide
    rw [← h66]
    exact Nat.pow_lt_pow_left h33 (by decide)

lemma swarSumSqRowInnerCPS_eta {α : Type}
    (absSpec : SwarSumSpec) (cap33Mask : ℕ) (exp36To80 : List (ℕ × ℕ × ℕ))
    (one80 limbMask80 : ℕ) (folds80 : List (ℕ × ℕ)) (u36 : ℕ)
    (f : Bool → ℕ → α) :
    swarSumSqRow36CPS absSpec cap33Mask exp36To80 one80 limbMask80 folds80 u36 f =
      f (swarSumSqRow36CPS absSpec cap33Mask exp36To80 one80 limbMask80 folds80 u36 (fun g _ => g))
        (swarSumSqRow36CPS absSpec cap33Mask exp36To80 one80 limbMask80 folds80 u36 (fun _ s => s)) := by
  unfold swarSumSqRow36CPS
  simp only [withStrictNat_eq, withStrictBool_eq, buildQuads_8_eq]

private lemma checkInnerCarrierNorms_imp {evRows odRows : List ℕ}
    (hok : checkInnerCarrierNorms evRows odRows = true) :
    evRows.length = odRows.length ∧
      ∀ idx < evRows.length,
        (∑ r ∈ Finset.range 1472, (packed36Coeff (evRows.getD idx 0) r).natAbs ^ 2) +
          (∑ r ∈ Finset.range 1472, (packed36Coeff (odRows.getD idx 0) r).natAbs ^ 2) ≤
          2 ^ 64 := by
  unfold checkInnerCarrierNorms at hok
  dsimp only at hok
  simp only [withStrictNat_eq, Bool.and_eq_true, beq_iff_eq] at hok
  rcases hok with ⟨hlen, hgo⟩
  refine ⟨hlen, ?_⟩
  set absSpec := mkSwarSumSpecStrict 1472 36 35 0
  set cap33Mask := repLimbMaskStrict 1472 36 ((1 <<< 33) - 1)
  set exp36To80 := mkExpandStrideSteps 11 36 80
  set one80 := repLimbMaskStrict 1472 80 1
  set limbMask80 := (1 <<< 80) - 1
  set foldSpec80 := mkSwarSumSpecStrict 1472 80 78 11
  have hwalk : ∀ (es os : List ℕ), es.length = os.length →
      checkInnerCarrierNorms.go (1 <<< 64) absSpec cap33Mask exp36To80 one80 limbMask80
        foldSpec80 es os = true →
      ∀ idx < es.length,
        (∑ r ∈ Finset.range 1472, (packed36Coeff (es.getD idx 0) r).natAbs ^ 2) +
          (∑ r ∈ Finset.range 1472, (packed36Coeff (os.getD idx 0) r).natAbs ^ 2) ≤
          2 ^ 64 := by
    intro es
    induction es with
    | nil => intro os _ _ idx hidx; simp at hidx
    | cons he hes ih =>
        intro os hlo hchk idx hidx
        rcases os with _ | ⟨ho, hos⟩
        · simp at hlo
        · unfold checkInnerCarrierNorms.go at hchk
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
          split at hchk
          · next hcond =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            rcases hcond with ⟨⟨hgE, hgO⟩, hle64⟩
            rcases idx with _ | idx
            · simp only [List.getD, List.getElem?_cons_zero, Option.getD_some]
              have he_eq := swarSumSqRowInnerCPS_sound he (g := gE) (sq := sqE)
                (by rw [swarSumSqRowInnerCPS_eta]; exact ⟨rfl, rfl⟩) hgE
              have ho_eq := swarSumSqRowInnerCPS_sound ho (g := gO) (sq := sqO)
                (by rw [swarSumSqRowInnerCPS_eta]; exact ⟨rfl, rfl⟩) hgO
              rw [← he_eq, ← ho_eq]
              have h64 : (1 <<< 64 : ℕ) = 2 ^ 64 := by decide
              simpa [h64] using hle64
            · simp only [List.getD, List.getElem?_cons_succ]
              exact ih hos (Nat.succ.inj hlo) hchk idx (Nat.lt_of_succ_lt_succ hidx)
          · cases hchk
  exact hwalk evRows odRows hlen hgo

lemma pair_list_bound_append {P : ℕ → ℕ → Prop} {e1 o1 e2 o2 : List ℕ}
    (h1 : e1.length = o1.length ∧ ∀ i < e1.length, P (e1.getD i 0) (o1.getD i 0))
    (h2 : e2.length = o2.length ∧ ∀ i < e2.length, P (e2.getD i 0) (o2.getD i 0)) :
    (e1 ++ e2).length = (o1 ++ o2).length ∧
      ∀ i < (e1 ++ e2).length, P ((e1 ++ e2).getD i 0) ((o1 ++ o2).getD i 0) := by
  refine ⟨by simp [h1.1, h2.1], fun i hi => ?_⟩
  rw [List.length_append] at hi
  by_cases hlt : i < e1.length
  · have hlt_o : i < o1.length := h1.1 ▸ hlt
    simp only [List.getD, List.getElem?_append_left hlt, List.getElem?_append_left hlt_o]
    exact h1.2 i hlt
  · have hge : e1.length ≤ i := not_lt.mp hlt
    have hge_o : o1.length ≤ i := h1.1 ▸ hge
    simp only [List.getD, List.getElem?_append_right hge, List.getElem?_append_right hge_o, ← h1.1]
    exact h2.2 (i - e1.length) (by omega_safe)

attribute [local irreducible]
  hevFundamentalRows36 hevLowerCarrierRows36 hevCentralCarrierRows36
  hevUpperCarrierRows36 hevEvanescentRows36
  hodFundamentalRows36 hodLowerCarrierRows36 hodCentralCarrierRows36
  hodUpperCarrierRows36 hodEvanescentRows36

lemma hev_append_eq_allInnerEvenRows36 :
    (((hevFundamentalRows36 ++ hevLowerCarrierRows36) ++ hevCentralCarrierRows36) ++
      hevUpperCarrierRows36) ++ hevEvanescentRows36 = allInnerEvenRows36 := by
  unfold allInnerEvenRows36; simp only [List.append_assoc]

lemma hod_append_eq_allInnerOddRows36 :
    (((hodFundamentalRows36 ++ hodLowerCarrierRows36) ++ hodCentralCarrierRows36) ++
      hodUpperCarrierRows36) ++ hodEvanescentRows36 = allInnerOddRows36 := by
  unfold allInnerOddRows36; simp only [List.append_assoc]

attribute [local irreducible] allInnerEvenRows36 allInnerOddRows36

lemma sum_sq_norm_innerQuantComplex_le_one {n : ℕ} (hn : n < 633) :
    (∑ k ∈ Finset.range 2944, ‖innerQuantComplex n k‖ ^ 2) ≤ 1 := by
  have hb1 := checkInnerCarrierNorms_imp innerFundamentalNorms_ok
  have hb2 := checkInnerCarrierNorms_imp innerLowerCarrierNorms_ok
  have hb3 := checkInnerCarrierNorms_imp innerCentralCarrierNorms_ok
  have hb4 := checkInnerCarrierNorms_imp innerUpperCarrierNorms_ok
  have hb5 := checkInnerCarrierNorms_imp innerEvanescentNorms_ok
  let P64 : ℕ → ℕ → Prop := fun e o =>
    (∑ r ∈ Finset.range 1472, (packed36Coeff e r).natAbs ^ 2) +
      (∑ r ∈ Finset.range 1472, (packed36Coeff o r).natAbs ^ 2) ≤ 2 ^ 64
  have hall := pair_list_bound_append (P := P64)
    (pair_list_bound_append (P := P64)
      (pair_list_bound_append (P := P64)
        (pair_list_bound_append (P := P64) hb1 hb2) hb3) hb4) hb5
  rw [hev_append_eq_allInnerEvenRows36, hod_append_eq_allInnerOddRows36] at hall
  have hlen_ev : allInnerEvenRows36.length = 633 := innerStaticHeader_facts.2.2.2.2.1
  have hnat_bd := hall.2 n (hlen_ev.symm ▸ hn)
  have hsplit_2944 :
      (∑ k ∈ Finset.range 2944, ‖innerQuantComplex n k‖ ^ 2) =
        (∑ r ∈ Finset.range 1472,
          ((innerQuantEven n r) ^ 2 + (innerQuantOdd n r) ^ 2)) := by
    have hbij : Finset.range 2944 =
        (Finset.range 1472).image (fun r => 2 * r) ∪
          (Finset.range 1472).image (fun r => 2 * r + 1) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
      constructor
      · intro hk
        rcases Nat.mod_two_eq_zero_or_one k with hm | hm
        · left; exact ⟨k / 2, by omega_safe, by omega_safe⟩
        · right; exact ⟨k / 2, by omega_safe, by omega_safe⟩
      · rintro (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩) <;> omega_safe
    have hdisj : Disjoint ((Finset.range 1472).image (fun r => 2 * r))
        ((Finset.range 1472).image (fun r => 2 * r + 1)) := by
      rw [Finset.disjoint_left]
      rintro _ h1 h2
      rcases Finset.mem_image.mp h1 with ⟨r1, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨r2, _, heq⟩
      omega_safe
    rw [hbij, Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ h => by omega_safe),
      Finset.sum_image (fun a _ b _ h => by omega_safe),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    unfold innerQuantComplex
    have hev_mod : (2 * r) % 2 = 0 := by omega_safe
    have hod_mod : (2 * r + 1) % 2 ≠ 0 := by omega_safe
    have hd1 : (2 * r) / 2 = r := by omega_safe
    have hd2 : (2 * r + 1) / 2 = r := by omega_safe
    simp only [hev_mod, hod_mod, ↓reduceIte, hd1, hd2, Complex.norm_real,
      norm_mul, Complex.norm_I, one_mul, Real.norm_eq_abs, sq_abs]
  rw [hsplit_2944]
  have hreal_bd :
      (∑ r ∈ Finset.range 1472, ((innerQuantEven n r) ^ 2 + (innerQuantOdd n r) ^ 2)) =
        (((∑ r ∈ Finset.range 1472, (packed36Coeff (allInnerEvenRows36.getD n 0) r).natAbs ^ 2) +
          (∑ r ∈ Finset.range 1472, (packed36Coeff (allInnerOddRows36.getD n 0) r).natAbs ^ 2) : ℕ) : ℝ) /
          (2 : ℝ) ^ 64 := by
    unfold innerQuantEven innerQuantOdd
    push_cast
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ => ?_
    have h1 : ((packed36Coeff (allInnerEvenRows36.getD n 0) r).natAbs : ℝ) ^ 2 =
        (packed36Coeff (allInnerEvenRows36.getD n 0) r : ℝ) ^ 2 := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]
    have h2 : ((packed36Coeff (allInnerOddRows36.getD n 0) r).natAbs : ℝ) ^ 2 =
        (packed36Coeff (allInnerOddRows36.getD n 0) r : ℝ) ^ 2 := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]
    rw [h1, h2]
    ring
  rw [hreal_bd, div_le_one (by positivity)]
  exact (Nat.cast_le.mpr hnat_bd).trans_eq (by norm_num)

/-! ## 3. `63`-Bit Normalized Interval Arithmetic and Active-Window Gaussian Table Soundness -/

def valMant (m : ℕ) (s : ℤ) : ℝ :=
  (m : ℝ) * (2 : ℝ) ^ (-s)

lemma valMant_nonneg (m : ℕ) (s : ℤ) : 0 ≤ valMant m s :=
  mul_nonneg (Nat.cast_nonneg m) (zpow_nonneg (by norm_num) (-s))

lemma mulMantLoStrict_le (m1 : ℕ) (s1 : ℤ) (m2 : ℕ) (s2 : ℤ) :
    valMant (mul63LoStrict m1 s1 m2 s2).mant (mul63LoStrict m1 s1 m2 s2).exp ≤
      valMant m1 s1 * valMant m2 s2 := by
  rw [mul63LoStrict_eq]
  unfold mul63Lo valMant
  dsimp only
  have hmul_val : ((m1 : ℝ) * (2 : ℝ) ^ (-s1)) * ((m2 : ℝ) * (2 : ℝ) ^ (-s2)) =
      ((m1 * m2 : ℕ) : ℝ) * (2 : ℝ) ^ (-(s1 + s2)) := by
    push_cast
    rw [neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    ring
  rw [hmul_val]
  split_ifs with hp
  · dsimp only
    rw [nat_shiftRight_eq_div_pow]
    have hdiv : (((m1 * m2) / 2 ^ 63 : ℕ) : ℝ) * (2 : ℝ) ^ (63 : ℕ) ≤ ((m1 * m2 : ℕ) : ℝ) := by
      have hn : ((m1 * m2) / 2 ^ 63) * 2 ^ 63 ≤ m1 * m2 := Nat.div_mul_le_self _ _
      exact_mod_cast hn
    have hz : (2 : ℝ) ^ (-(s1 + s2 - 63)) = (2 : ℝ) ^ (63 : ℕ) * (2 : ℝ) ^ (-(s1 + s2)) := by
      have hexp : -(s1 + s2 - 63) = (63 : ℤ) + -(s1 + s2) := by ring
      rw [hexp, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    rw [hz, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hdiv (zpow_nonneg (by norm_num) _)
  · dsimp only
    rw [nat_shiftRight_eq_div_pow]
    have hdiv : (((m1 * m2) / 2 ^ 62 : ℕ) : ℝ) * (2 : ℝ) ^ (62 : ℕ) ≤ ((m1 * m2 : ℕ) : ℝ) := by
      have hn : ((m1 * m2) / 2 ^ 62) * 2 ^ 62 ≤ m1 * m2 := Nat.div_mul_le_self _ _
      exact_mod_cast hn
    have hz : (2 : ℝ) ^ (-(s1 + s2 - 62)) = (2 : ℝ) ^ (62 : ℕ) * (2 : ℝ) ^ (-(s1 + s2)) := by
      have hexp : -(s1 + s2 - 62) = (62 : ℤ) + -(s1 + s2) := by ring
      rw [hexp, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    rw [hz, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hdiv (zpow_nonneg (by norm_num) _)

lemma le_mulMantHiStrict (m1 : ℕ) (s1 : ℤ) (m2 : ℕ) (s2 : ℤ)
    (hm1 : m1 ≤ 2 ^ 63) (hm2 : m2 ≤ 2 ^ 63) :
    valMant m1 s1 * valMant m2 s2 ≤
      valMant (mul63HiStrict m1 s1 m2 s2).mant (mul63HiStrict m1 s1 m2 s2).exp ∧
    (mul63HiStrict m1 s1 m2 s2).mant ≤ 2 ^ 63 := by
  rw [mul63HiStrict_eq]
  unfold mul63Hi valMant
  dsimp only
  have hm63 : (1 <<< 63 : ℕ) = 2 ^ 63 := by decide
  have hm62 : (1 <<< 62 : ℕ) = 2 ^ 62 := by decide
  have hm125 : (1 <<< 125 : ℕ) = 2 ^ 125 := by decide
  have hprod_le : m1 * m2 ≤ 2 ^ 126 := by
    calc m1 * m2 ≤ 2 ^ 63 * 2 ^ 63 := Nat.mul_le_mul hm1 hm2
      _ = 2 ^ 126 := by decide
  have hmul_val : ((m1 : ℝ) * (2 : ℝ) ^ (-s1)) * ((m2 : ℝ) * (2 : ℝ) ^ (-s2)) =
      ((m1 * m2 : ℕ) : ℝ) * (2 : ℝ) ^ (-(s1 + s2)) := by
    push_cast
    rw [neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    ring
  rw [hmul_val]
  split_ifs with hp hq1 hq2
  · dsimp only
    simp only [nat_shiftRight_eq_div_pow, pow_one, hm63, hm125] at hp hq1 ⊢
    set q := (m1 * m2 + 2 ^ 63 - 1) / 2 ^ 63
    have hceil : m1 * m2 ≤ ((q + 1) / 2) * 2 ^ 64 := by
      have h1 : m1 * m2 ≤ q * 2 ^ 63 := by dsimp only [q]; omega_safe
      have h2 : q ≤ ((q + 1) / 2) * 2 := by omega_safe
      calc m1 * m2 ≤ q * 2 ^ 63 := h1
        _ ≤ (((q + 1) / 2) * 2) * 2 ^ 63 := Nat.mul_le_mul_right _ h2
        _ = ((q + 1) / 2) * 2 ^ 64 := by ring
    have hq_bd : (q + 1) / 2 ≤ 2 ^ 63 := by dsimp only [q]; omega_safe
    refine ⟨?_, hq_bd⟩
    have hz : (2 : ℝ) ^ (-(s1 + s2 - 64)) = (2 : ℝ) ^ (64 : ℕ) * (2 : ℝ) ^ (-(s1 + s2)) := by
      have hexp : -(s1 + s2 - 64) = (64 : ℤ) + -(s1 + s2) := by ring
      rw [hexp, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    rw [hz, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hceil) (zpow_nonneg (by norm_num) _)
  · dsimp only
    simp only [nat_shiftRight_eq_div_pow, pow_one, hm63, hm125] at hp hq1 ⊢
    set q := (m1 * m2 + 2 ^ 63 - 1) / 2 ^ 63
    have hceil : m1 * m2 ≤ q * 2 ^ 63 := by dsimp only [q]; omega_safe
    refine ⟨?_, by omega_safe⟩
    have hz : (2 : ℝ) ^ (-(s1 + s2 - 63)) = (2 : ℝ) ^ (63 : ℕ) * (2 : ℝ) ^ (-(s1 + s2)) := by
      have hexp : -(s1 + s2 - 63) = (63 : ℤ) + -(s1 + s2) := by ring
      rw [hexp, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    rw [hz, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hceil) (zpow_nonneg (by norm_num) _)
  · dsimp only
    simp only [nat_shiftRight_eq_div_pow, pow_one, hm62, hm63, hm125] at hp hq2 ⊢
    set q := (m1 * m2 + 2 ^ 62 - 1) / 2 ^ 62
    have hceil : m1 * m2 ≤ ((q + 1) / 2) * 2 ^ 63 := by
      have h1 : m1 * m2 ≤ q * 2 ^ 62 := by dsimp only [q]; omega_safe
      have h2 : q ≤ ((q + 1) / 2) * 2 := by omega_safe
      calc m1 * m2 ≤ q * 2 ^ 62 := h1
        _ ≤ (((q + 1) / 2) * 2) * 2 ^ 62 := Nat.mul_le_mul_right _ h2
        _ = ((q + 1) / 2) * 2 ^ 63 := by ring
    have hq_bd : (q + 1) / 2 ≤ 2 ^ 63 := by dsimp only [q]; omega_safe
    refine ⟨?_, hq_bd⟩
    have hz : (2 : ℝ) ^ (-(s1 + s2 - 63)) = (2 : ℝ) ^ (63 : ℕ) * (2 : ℝ) ^ (-(s1 + s2)) := by
      have hexp : -(s1 + s2 - 63) = (63 : ℤ) + -(s1 + s2) := by ring
      rw [hexp, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    rw [hz, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hceil) (zpow_nonneg (by norm_num) _)
  · dsimp only
    simp only [nat_shiftRight_eq_div_pow, pow_one, hm62, hm63, hm125] at hp hq2 ⊢
    set q := (m1 * m2 + 2 ^ 62 - 1) / 2 ^ 62
    have hceil : m1 * m2 ≤ q * 2 ^ 62 := by dsimp only [q]; omega_safe
    refine ⟨?_, by omega_safe⟩
    have hz : (2 : ℝ) ^ (-(s1 + s2 - 62)) = (2 : ℝ) ^ (62 : ℕ) * (2 : ℝ) ^ (-(s1 + s2)) := by
      have hexp : -(s1 + s2 - 62) = (62 : ℤ) + -(s1 + s2) := by ring
      rw [hexp, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    rw [hz, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hceil) (zpow_nonneg (by norm_num) _)

lemma powMantLoStrict_le :
    ∀ (fuel bm : ℕ) (bs : ℤ) (e rm : ℕ) (rs : ℤ) {b r : ℝ},
      0 ≤ b → 0 ≤ r →
      valMant bm bs ≤ b → valMant rm rs ≤ r → e < 2 ^ fuel →
      valMant (pow63LoStrict fuel bm bs e rm rs).mant (pow63LoStrict fuel bm bs e rm rs).exp ≤
        r * b ^ e
  | 0, _, _, e, rm, rs, _, r, _, _, _, hr, he => by
      have he0 : e = 0 := by simpa using he
      subst he0; simpa [pow63LoStrict] using hr
  | fuel + 1, bm, bs, e, rm, rs, b, r, hb_nn, hr_nn, hb, hr, he => by
      unfold pow63LoStrict
      by_cases he0 : (e == 0) = true
      · simp only [he0, ↓reduceIte]
        have : e = 0 := beq_iff_eq.mp he0
        subst this; simpa using hr
      · simp only [he0, Bool.false_eq_true, ↓reduceIte]
        have he_shr : e >>> 1 < 2 ^ fuel := by
          rw [nat_shiftRight_eq_div_pow, pow_one]
          rw [pow_succ] at he; omega_safe
        by_cases hodd : ((e &&& 1) == 1) = true
        · simp only [hodd, ↓reduceIte]
          have hmod : e % 2 = 1 := by
            have := beq_iff_eq.mp hodd
            rwa [Nat.and_one_is_mod] at this
          have hdecomp : e = 2 * (e >>> 1) + 1 := by
            rw [nat_shiftRight_eq_div_pow, pow_one]; omega_safe
          have hrm' : valMant (mul63LoStrict rm rs bm bs).mant (mul63LoStrict rm rs bm bs).exp ≤
              r * b :=
            (mulMantLoStrict_le rm rs bm bs).trans
              (mul_le_mul hr hb (valMant_nonneg _ _) hr_nn)
          have hbm' : valMant (mul63LoStrict bm bs bm bs).mant (mul63LoStrict bm bs bm bs).exp ≤
              b ^ 2 := by
            rw [sq]
            exact (mulMantLoStrict_le bm bs bm bs).trans
              (mul_le_mul hb hb (valMant_nonneg _ _) hb_nn)
          have ih := powMantLoStrict_le fuel
            (mul63LoStrict bm bs bm bs).mant (mul63LoStrict bm bs bm bs).exp
            (e >>> 1)
            (mul63LoStrict rm rs bm bs).mant (mul63LoStrict rm rs bm bs).exp
            (sq_nonneg b) (mul_nonneg hr_nn hb_nn) hbm' hrm' he_shr
          have hpow : (r * b) * (b ^ 2) ^ (e >>> 1) = r * b ^ e := by
            conv_rhs => rw [hdecomp, pow_add, pow_one, pow_mul]
            ring
          exact ih.trans_eq hpow
        · simp only [hodd, Bool.false_eq_true, ↓reduceIte]
          have hmod : e % 2 = 0 := by
            have : (e &&& 1) ≠ 1 := fun hc => hodd (beq_iff_eq.mpr hc)
            rw [Nat.and_one_is_mod] at this; omega_safe
          have hdecomp : e = 2 * (e >>> 1) := by
            rw [nat_shiftRight_eq_div_pow, pow_one]; omega_safe
          have hbm' : valMant (mul63LoStrict bm bs bm bs).mant (mul63LoStrict bm bs bm bs).exp ≤
              b ^ 2 := by
            rw [sq]
            exact (mulMantLoStrict_le bm bs bm bs).trans
              (mul_le_mul hb hb (valMant_nonneg _ _) hb_nn)
          have ih := powMantLoStrict_le fuel
            (mul63LoStrict bm bs bm bs).mant (mul63LoStrict bm bs bm bs).exp
            (e >>> 1) rm rs
            (sq_nonneg b) hr_nn hbm' hr he_shr
          have hpow : r * (b ^ 2) ^ (e >>> 1) = r * b ^ e := by
            conv_rhs => rw [hdecomp, pow_mul]
          exact ih.trans_eq hpow

lemma le_powMantHiStrict :
    ∀ (fuel bm : ℕ) (bs : ℤ) (e rm : ℕ) (rs : ℤ) {b r : ℝ},
      0 ≤ b → 0 ≤ r →
      b ≤ valMant bm bs → r ≤ valMant rm rs →
      bm ≤ 2 ^ 63 → rm ≤ 2 ^ 63 → e < 2 ^ fuel →
      r * b ^ e ≤
        valMant (pow63HiStrict fuel bm bs e rm rs).mant (pow63HiStrict fuel bm bs e rm rs).exp ∧
      (pow63HiStrict fuel bm bs e rm rs).mant ≤ 2 ^ 63
  | 0, _, _, e, rm, rs, _, _, _, _, _, hr, _, hrm, he => by
      have he0 : e = 0 := by simpa using he
      subst he0; simpa [pow63HiStrict] using ⟨hr, hrm⟩
  | fuel + 1, bm, bs, e, rm, rs, b, r, hb_nn, hr_nn, hb, hr, hbm, hrm, he => by
      unfold pow63HiStrict
      by_cases he0 : (e == 0) = true
      · simp only [he0, ↓reduceIte]
        have : e = 0 := beq_iff_eq.mp he0
        subst this; simpa using ⟨hr, hrm⟩
      · simp only [he0, Bool.false_eq_true, ↓reduceIte]
        have he_shr : e >>> 1 < 2 ^ fuel := by
          rw [nat_shiftRight_eq_div_pow, pow_one]; rw [pow_succ] at he; omega_safe
        obtain ⟨hbm_sq, hbm_cap⟩ := le_mulMantHiStrict bm bs bm bs hbm hbm
        have hbm' : b ^ 2 ≤ valMant (mul63HiStrict bm bs bm bs).mant (mul63HiStrict bm bs bm bs).exp := by
          rw [sq]; exact (mul_le_mul hb hb hb_nn (valMant_nonneg _ _)).trans hbm_sq
        by_cases hodd : ((e &&& 1) == 1) = true
        · simp only [hodd, ↓reduceIte]
          have hmod : e % 2 = 1 := by
            have := beq_iff_eq.mp hodd; rwa [Nat.and_one_is_mod] at this
          have hdecomp : e = 2 * (e >>> 1) + 1 := by
            rw [nat_shiftRight_eq_div_pow, pow_one]; omega_safe
          obtain ⟨hrm_mul, hrm_cap⟩ := le_mulMantHiStrict rm rs bm bs hrm hbm
          have hrm' : r * b ≤ valMant (mul63HiStrict rm rs bm bs).mant (mul63HiStrict rm rs bm bs).exp :=
            (mul_le_mul hr hb hb_nn (valMant_nonneg _ _)).trans hrm_mul
          obtain ⟨ih_le, ih_cap⟩ := le_powMantHiStrict fuel
            (mul63HiStrict bm bs bm bs).mant (mul63HiStrict bm bs bm bs).exp
            (e >>> 1)
            (mul63HiStrict rm rs bm bs).mant (mul63HiStrict rm rs bm bs).exp
            (sq_nonneg b) (mul_nonneg hr_nn hb_nn) hbm' hrm' hbm_cap hrm_cap he_shr
          have hpow : r * b ^ e = (r * b) * (b ^ 2) ^ (e >>> 1) := by
            conv_lhs => rw [hdecomp, pow_add, pow_one, pow_mul]
            ring
          exact ⟨hpow ▸ ih_le, ih_cap⟩
        · simp only [hodd, Bool.false_eq_true, ↓reduceIte]
          have hmod : e % 2 = 0 := by
            have : (e &&& 1) ≠ 1 := fun hc => hodd (beq_iff_eq.mpr hc)
            rw [Nat.and_one_is_mod] at this; omega_safe
          have hdecomp : e = 2 * (e >>> 1) := by
            rw [nat_shiftRight_eq_div_pow, pow_one]; omega_safe
          obtain ⟨ih_le, ih_cap⟩ := le_powMantHiStrict fuel
            (mul63HiStrict bm bs bm bs).mant (mul63HiStrict bm bs bm bs).exp
            (e >>> 1) rm rs (sq_nonneg b) hr_nn hbm' hr hbm_cap hrm he_shr
          have hpow : r * b ^ e = r * (b ^ 2) ^ (e >>> 1) := by
            conv_lhs => rw [hdecomp, pow_mul]
          exact ⟨hpow ▸ ih_le, ih_cap⟩

lemma toScaleLo_le (m : ℕ) (s : ℤ) :
    (toSf64Lo m s : ℝ) / (2 : ℝ) ^ 64 ≤ valMant m s := by
  unfold toSf64Lo valMant
  dsimp only
  split_ifs with hs hsh
  · simp only [Nat.cast_zero, zero_div]
    exact mul_nonneg (Nat.cast_nonneg m) (zpow_nonneg (by norm_num) _)
  · rw [nat_shiftRight_eq_div_pow]
    set sh := (s - 64).toNat
    have hsh_eq : (sh : ℤ) = s - 64 := Int.toNat_of_nonneg (by omega_safe)
    have hdiv : ((m / 2 ^ sh : ℕ) : ℝ) * (2 : ℝ) ^ sh ≤ (m : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self m (2 ^ sh)
    rw [div_le_iff₀ (by positivity)]
    have hz : (2 : ℝ) ^ (-s) * (2 : ℝ) ^ (64 : ℕ) = ((2 : ℝ) ^ sh)⁻¹ := by
      rw [← zpow_natCast (2 : ℝ) 64, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      have hexp : -s + ((64 : ℕ) : ℤ) = -(sh : ℤ) := by push_cast; omega_safe
      rw [hexp, zpow_neg, zpow_natCast]
    rw [mul_assoc, hz]
    exact (le_div_iff₀ (by positivity)).mpr hdiv
  · rw [Nat.shiftLeft_eq]
    set sh := (64 - s).toNat
    have hsh_eq : (sh : ℤ) = 64 - s := Int.toNat_of_nonneg (by omega_safe)
    push_cast
    rw [div_le_iff₀ (by positivity), mul_assoc, ← zpow_natCast (2 : ℝ) 64,
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    have hexp : -s + ((64 : ℕ) : ℤ) = (sh : ℤ) := by push_cast; omega_safe
    rw [hexp, zpow_natCast]

lemma le_toScaleHi (m : ℕ) (s : ℤ) (hm : m ≤ 2 ^ 63) :
    valMant m s ≤ (toSf64Hi m s : ℝ) / (2 : ℝ) ^ 64 := by
  unfold toSf64Hi valMant
  dsimp only
  split_ifs with hs hsh
  · rw [Nat.cast_one, le_div_iff₀ (by positivity), mul_assoc]
    have h64 : (2 : ℝ) ^ (-s) * (2 : ℝ) ^ (64 : ℕ) = (2 : ℝ) ^ (64 - s) := by
      rw [← zpow_natCast (2 : ℝ) 64, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1; push_cast; ring
    rw [h64]
    have hs128 : 128 ≤ s := by omega_safe
    have hm_le : (m : ℝ) ≤ (2 : ℝ) ^ (64 : ℤ) := by
      have h1 : (m : ℝ) ≤ ((2 ^ 64 : ℕ) : ℝ) := Nat.cast_le.mpr (le_trans hm (by decide))
      norm_num at h1 ⊢
      exact h1
    have hz_le : (2 : ℝ) ^ (64 - s) ≤ (2 : ℝ) ^ (-64 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega_safe)
    calc (m : ℝ) * (2 : ℝ) ^ (64 - s)
        ≤ (2 : ℝ) ^ (64 : ℤ) * (2 : ℝ) ^ (-64 : ℤ) :=
          mul_le_mul hm_le hz_le (zpow_nonneg (by norm_num) _) (by positivity)
      _ = 1 := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
  · rw [nat_shiftRight_eq_div_pow, Nat.shiftLeft_eq, one_mul]
    set sh := (s - 64).toNat
    have hsh_eq : (sh : ℤ) = s - 64 := Int.toNat_of_nonneg (by omega_safe)
    have hceil : (m : ℝ) ≤ (((m + 2 ^ sh - 1) / 2 ^ sh : ℕ) : ℝ) * (2 : ℝ) ^ sh := by
      have hn : m ≤ ((m + 2 ^ sh - 1) / 2 ^ sh) * 2 ^ sh := by
        have hpos : 0 < 2 ^ sh := by positivity
        have hmod := Nat.div_add_mod (m + 2 ^ sh - 1) (2 ^ sh)
        have hlt := Nat.mod_lt (m + 2 ^ sh - 1) hpos
        rw [mul_comm ((m + 2 ^ sh - 1) / 2 ^ sh)]
        omega_safe
      exact_mod_cast hn
    rw [le_div_iff₀ (by positivity), mul_assoc]
    have hz : (2 : ℝ) ^ (-s) * (2 : ℝ) ^ (64 : ℕ) = ((2 : ℝ) ^ sh)⁻¹ := by
      rw [← zpow_natCast (2 : ℝ) 64, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      have hexp : -s + ((64 : ℕ) : ℤ) = -(sh : ℤ) := by push_cast; omega_safe
      rw [hexp, zpow_neg, zpow_natCast]
    rw [hz]
    exact (div_le_iff₀ (by positivity)).mpr hceil
  · rw [Nat.shiftLeft_eq]
    set sh := (64 - s).toNat
    have hsh_eq : (sh : ℤ) = 64 - s := Int.toNat_of_nonneg (by omega_safe)
    push_cast
    rw [le_div_iff₀ (by positivity), mul_assoc, ← zpow_natCast (2 : ℝ) 64,
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    have hexp : -s + ((64 : ℕ) : ℤ) = (sh : ℤ) := by push_cast; omega_safe
    rw [hexp, zpow_natCast]

lemma normSmallModeMant_sound (m : ℕ) (hm : m ≤ 511) :
    valMant (normSmallMode63 m).1 (normSmallMode63 m).2 = (m : ℝ) ∧
    (normSmallMode63 m).1 ≤ 2 ^ 63 := by
  have hval : ∀ (fuel sh : ℕ),
      valMant (normSmallMode63.findSh m fuel sh).1 (normSmallMode63.findSh m fuel sh).2 = (m : ℝ) := by
    intro fuel
    induction fuel with
    | zero =>
        intro sh
        unfold normSmallMode63.findSh valMant
        rw [Nat.shiftLeft_eq]; push_cast
        rw [zpow_neg, zpow_natCast, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
    | succ fuel ih =>
        intro sh
        unfold normSmallMode63.findSh
        split_ifs
        · unfold valMant; rw [Nat.shiftLeft_eq]; push_cast
          rw [zpow_neg, zpow_natCast, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
        · exact ih (sh + 1)
  have hcap : ∀ (fuel sh : ℕ), m * 2 ^ sh ≤ 2 ^ 63 →
      (normSmallMode63.findSh m fuel sh).1 ≤ 2 ^ 63 := by
    intro fuel
    induction fuel with
    | zero =>
        intro sh hle
        simpa [normSmallMode63.findSh, Nat.shiftLeft_eq] using hle
    | succ fuel ih =>
        intro sh hle
        unfold normSmallMode63.findSh
        split_ifs with hge
        · simpa [Nat.shiftLeft_eq] using hle
        · refine ih (sh + 1) ?_
          have hlt : m * 2 ^ sh < 2 ^ 62 := by
            have hm62 : (1 <<< 62 : ℕ) = 2 ^ 62 := by decide
            rw [Nat.shiftLeft_eq, hm62] at hge
            omega_safe
          rw [pow_succ, ← mul_assoc]; omega_safe
  refine ⟨hval 12 53, hcap 12 53 ?_⟩
  omega_safe

lemma exp_neg_step_bounds :
    valMant innerExpNeg128Lo63 63 ≤ Real.exp (-1 / 128) ∧
    Real.exp (-1 / 128) ≤ valMant innerExpNeg128Hi63 63 ∧
    innerExpNeg128Hi63 ≤ 2 ^ 63 := by
  have habs := abs_exp_sub_taylor_eleven_le (w := (-1 / 128 : ℝ)) (by norm_num)
  rw [abs_le] at habs
  set S : ℝ := ∑ j ∈ Finset.range 11, (-1 / 128 : ℝ) ^ j / (j.factorial : ℝ)
  have hlo : valMant innerExpNeg128Lo63 63 ≤ S - 1 / 10 ^ 24 := by
    dsimp only [valMant, S, innerExpNeg128Lo63]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num
  have hhi : S + 1 / 10 ^ 24 ≤ valMant innerExpNeg128Hi63 63 := by
    dsimp only [valMant, S, innerExpNeg128Hi63]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num
  exact ⟨by linarith [habs.1], by linarith [habs.2], by decide⟩

attribute [local irreducible]
  mul63LoStrict mul63HiStrict pow63LoStrict pow63HiStrict toSf64Lo toSf64Hi


/-! ### 3b. Active-Window `68`-Bit Gaussian Mode Table Soundness (`1 ≤ m ≤ 511`) -/

def allInnerGaussEvenRows : List (ℕ × ℕ) :=
  innerGaussEvenSubharmonic68 ++ innerGaussEvenLowerCarrier68 ++
    innerGaussEvenMidCarrier68 ++ innerGaussEvenUpperCarrier68

def allInnerGaussOddRows : List (ℕ × ℕ) :=
  innerGaussOddSubharmonic68 ++ innerGaussOddLowerCarrier68 ++
    innerGaussOddMidCarrier68 ++ innerGaussOddUpperCarrier68

def lookupGaussRowPacked (row : ℕ × ℕ) (r : ℕ) : ℕ :=
  if r < row.1 then 0 else natLimb 68 row.2 (r - row.1)

lemma hermiteGaussMode_nonneg_of_nonneg {α : ℝ} (hα : 0 ≤ α) :
    ∀ k : ℕ, 0 ≤ hermiteGaussMode α k
  | 0 => by rw [hermiteGaussMode_zero]; exact (Real.exp_pos _).le
  | k + 1 => by
      rw [hermiteGaussMode_succ]
      exact mul_nonneg (div_nonneg hα (Real.sqrt_nonneg _)) (hermiteGaussMode_nonneg_of_nonneg hα k)

lemma hermiteGaussMode_sq_eq (α : ℝ) :
    ∀ k : ℕ, (hermiteGaussMode α k) ^ 2 =
      ((α ^ 2) ^ k / (k.factorial : ℝ)) * Real.exp (-α ^ 2)
  | 0 => by
      rw [hermiteGaussMode_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul,
        sq, ← Real.exp_add]
      congr 1; ring
  | k + 1 => by
      rw [hermiteGaussMode_succ, mul_pow, hermiteGaussMode_sq_eq α k, div_pow,
        Real.sq_sqrt (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ)),
        Nat.factorial_succ, Nat.cast_mul]
      ring

lemma hermiteGaussMode_le_one {α : ℝ} (hα : 0 ≤ α) (k : ℕ) :
    hermiteGaussMode α k ≤ 1 := by
  have hnn := hermiteGaussMode_nonneg_of_nonneg hα k
  have hsq : (hermiteGaussMode α k) ^ 2 ≤ 1 := by
    rw [hermiteGaussMode_sq_eq]
    have hterm : (α ^ 2) ^ k / (k.factorial : ℝ) ≤ Real.exp (α ^ 2) := by
      have hsingle : (α ^ 2) ^ k / (k.factorial : ℝ) ≤
          ∑ j ∈ Finset.range (k + 1), (α ^ 2) ^ j / (j.factorial : ℝ) :=
        Finset.single_le_sum
          (fun j _ => div_nonneg (pow_nonneg (sq_nonneg α) j) (Nat.cast_nonneg _))
          (Finset.mem_range.mpr (Nat.lt_succ_self k))
      exact hsingle.trans (Real.sum_le_exp_of_nonneg (sq_nonneg α) (k + 1))
    calc ((α ^ 2) ^ k / (k.factorial : ℝ)) * Real.exp (-α ^ 2)
        ≤ Real.exp (α ^ 2) * Real.exp (-α ^ 2) :=
          mul_le_mul_of_nonneg_right hterm (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  nlinarith

lemma invEightSqrtNorm_bounds {k : ℕ} (hk : k < 2943) :
    let (lo, hi, sh) := innerInv8SqrtNorm.getD k (0, 0, 0)
    valMant lo (sh : ℤ) ≤ 1 / (8 * √((k + 1 : ℕ) : ℝ)) ∧
    1 / (8 * √((k + 1 : ℕ) : ℝ)) ≤ valMant hi (sh : ℤ) ∧
    hi ≤ 2 ^ 63 := by
  have h := innerStaticHeader_facts.2.2.2.1 k hk
  rcases h_eq : innerInv8SqrtNorm.getD k (0, 0, 0) with ⟨lo, hi, sh⟩
  rw [h_eq] at h
  dsimp only at h ⊢
  rcases h with ⟨_, _, hhi63, hlo_sq, hhi_sq⟩
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hden_pos : (0 : ℝ) < 64 * ((k + 1 : ℕ) : ℝ) := by positivity
  have h2sh_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * sh) := by positivity
  have hlo_r : ((lo : ℝ) * (2 : ℝ) ^ (-(sh : ℤ))) ^ 2 ≤ (1 / (8 * √((k + 1 : ℕ) : ℝ))) ^ 2 := by
    have hcast : (lo : ℝ) ^ 2 * (64 * ((k + 1 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (2 * sh) := by
      have hc : ((lo * lo * (64 * (k + 1)) : ℕ) : ℝ) ≤ ((2 ^ (2 * sh) : ℕ) : ℝ) :=
        by exact_mod_cast hlo_sq
      push_cast at hc ⊢; ring_nf at hc ⊢; linarith
    have hval_sq : ((lo : ℝ) * (2 : ℝ) ^ (-(sh : ℤ))) ^ 2 = (lo : ℝ) ^ 2 / (2 : ℝ) ^ (2 * sh) := by
      rw [mul_pow, zpow_neg, zpow_natCast, inv_pow, ← pow_mul, mul_comm sh 2, div_eq_mul_inv]
    have hrhs_sq : (1 / (8 * √((k + 1 : ℕ) : ℝ))) ^ 2 = 1 / (64 * ((k + 1 : ℕ) : ℝ)) := by
      rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hk_pos.le]; norm_num
    rw [hval_sq, hrhs_sq, div_le_div_iff₀ h2sh_pos hden_pos, one_mul]
    exact hcast
  have hhi_r : (1 / (8 * √((k + 1 : ℕ) : ℝ))) ^ 2 ≤ ((hi : ℝ) * (2 : ℝ) ^ (-(sh : ℤ))) ^ 2 := by
    have hcast : (2 : ℝ) ^ (2 * sh) ≤ (hi : ℝ) ^ 2 * (64 * ((k + 1 : ℕ) : ℝ)) := by
      have hc : ((2 ^ (2 * sh) : ℕ) : ℝ) ≤ ((hi * hi * (64 * (k + 1)) : ℕ) : ℝ) :=
        by exact_mod_cast hhi_sq
      push_cast at hc ⊢; ring_nf at hc ⊢; linarith
    have hval_sq : ((hi : ℝ) * (2 : ℝ) ^ (-(sh : ℤ))) ^ 2 = (hi : ℝ) ^ 2 / (2 : ℝ) ^ (2 * sh) := by
      rw [mul_pow, zpow_neg, zpow_natCast, inv_pow, ← pow_mul, mul_comm sh 2, div_eq_mul_inv]
    have hrhs_sq : (1 / (8 * √((k + 1 : ℕ) : ℝ))) ^ 2 = 1 / (64 * ((k + 1 : ℕ) : ℝ)) := by
      rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hk_pos.le]; norm_num
    rw [hval_sq, hrhs_sq, div_le_div_iff₀ hden_pos h2sh_pos, one_mul]
    exact hcast
  have hv_lo_nn : 0 ≤ valMant lo (sh : ℤ) := valMant_nonneg _ _
  have hv_hi_nn : 0 ≤ valMant hi (sh : ℤ) := valMant_nonneg _ _
  have ht_nn : (0 : ℝ) ≤ 1 / (8 * √((k + 1 : ℕ) : ℝ)) := by positivity
  refine ⟨?_, ?_, le_of_lt hhi63⟩
  · rw [← Real.sqrt_sq hv_lo_nn, ← Real.sqrt_sq ht_nn]; exact Real.sqrt_le_sqrt hlo_r
  · rw [← Real.sqrt_sq ht_nn, ← Real.sqrt_sq hv_hi_nn]; exact Real.sqrt_le_sqrt hhi_r

private lemma buildBlockFactors_fold_sound :
    ∀ (xs : List (ℕ × ℕ × ℕ)) (base : ℕ) (mlo : ℕ) (slo : ℤ) (mhi : ℕ) (shi : ℤ) (acc : ℝ),
      0 ≤ acc →
      valMant mlo slo ≤ acc → acc ≤ valMant mhi shi → mhi ≤ 2 ^ 63 →
      (∀ i < xs.length,
        let (ilo, ihi, ish) := xs.getD i (0, 0, 0)
        valMant ilo (ish : ℤ) ≤ 1 / (8 * √((base + i + 1 : ℕ) : ℝ)) ∧
        1 / (8 * √((base + i + 1 : ℕ) : ℝ)) ≤ valMant ihi (ish : ℤ) ∧
        ihi ≤ 2 ^ 63) →
      let res := buildBlock16Factors.fold16 xs mlo slo mhi shi
      valMant res.1.1 res.1.2 ≤
        acc * (∏ i ∈ Finset.range xs.length, (1 / (8 * √((base + i + 1 : ℕ) : ℝ)))) ∧
      acc * (∏ i ∈ Finset.range xs.length, (1 / (8 * √((base + i + 1 : ℕ) : ℝ)))) ≤
        valMant res.2.1 res.2.2 ∧
      res.2.1 ≤ 2 ^ 63 := by
  intro xs
  induction xs with
  | nil =>
      intro base mlo slo mhi shi acc _ hlo hhi hcap _
      simpa [buildBlock16Factors.fold16] using ⟨hlo, hhi, hcap⟩
  | cons x rest ih =>
      rcases x with ⟨ilo, ihi, ish⟩
      intro base mlo slo mhi shi acc hacc_nn hlo hhi hcap hxs
      have hx0 := hxs 0 (by simp)
      simp only [List.getD, List.getElem?_cons_zero, Option.getD_some, Nat.add_zero] at hx0
      rcases hx0 with ⟨hilo, hihi, hihi_cap⟩
      set nlo := mul63LoStrict mlo slo ilo (ish : ℤ)
      set nhi := mul63HiStrict mhi shi ihi (ish : ℤ)
      have hnlo_le : valMant nlo.mant nlo.exp ≤ acc * (1 / (8 * √((base + 1 : ℕ) : ℝ))) :=
        (mulMantLoStrict_le mlo slo ilo (ish : ℤ)).trans
          (mul_le_mul hlo hilo (valMant_nonneg _ _) hacc_nn)
      obtain ⟨hnhi_mul, hnhi_cap⟩ := le_mulMantHiStrict mhi shi ihi (ish : ℤ) hcap hihi_cap
      have hnhi_ge : acc * (1 / (8 * √((base + 1 : ℕ) : ℝ))) ≤ valMant nhi.mant nhi.exp :=
        (mul_le_mul hhi hihi (by positivity) (valMant_nonneg _ _)).trans hnhi_mul
      have hrest : ∀ i < rest.length,
          let (ilo', ihi', ish') := rest.getD i (0, 0, 0)
          valMant ilo' (ish' : ℤ) ≤ 1 / (8 * √((base + 1 + i + 1 : ℕ) : ℝ)) ∧
          1 / (8 * √((base + 1 + i + 1 : ℕ) : ℝ)) ≤ valMant ihi' (ish' : ℤ) ∧
          ihi' ≤ 2 ^ 63 := by
        intro i hi
        have hs := hxs (i + 1) (Nat.succ_lt_succ hi)
        simp only [List.getD, List.getElem?_cons_succ] at hs
        have hadd : base + (i + 1) + 1 = base + 1 + i + 1 := by omega_safe
        rwa [← hadd]
      have hsub := ih (base + 1) nlo.mant nlo.exp nhi.mant nhi.exp
        (acc * (1 / (8 * √((base + 1 : ℕ) : ℝ))))
        (mul_nonneg hacc_nn (by positivity)) hnlo_le hnhi_ge hnhi_cap hrest
      have hprod :
          acc * (1 / (8 * √((base + 1 : ℕ) : ℝ))) *
            (∏ i ∈ Finset.range rest.length, (1 / (8 * √((base + 1 + i + 1 : ℕ) : ℝ)))) =
          acc * (∏ i ∈ Finset.range (rest.length + 1), (1 / (8 * √((base + i + 1 : ℕ) : ℝ)))) := by
        rw [Finset.prod_range_succ', Nat.add_zero, mul_comm (∏ _ ∈ _, _), ← mul_assoc]
        congr 1; refine Finset.prod_congr rfl fun i _ => by
          rw [show base + 1 + i + 1 = base + (i + 1) + 1 by omega_safe]
      unfold buildBlock16Factors.fold16
      dsimp only
      rwa [hprod] at hsub

private lemma buildBlockFactors_sound :
    buildBlock16Factors.length = 183 ∧
    ∀ b < 183,
      let ((bloM, bloS), (bhiM, bhiS)) := buildBlock16Factors.getD b ((0, 0), (0, 0))
      valMant bloM bloS ≤ ∏ j ∈ Finset.range 16, (1 / (8 * √((16 * b + j + 1 : ℕ) : ℝ))) ∧
      (∏ j ∈ Finset.range 16, (1 / (8 * √((16 * b + j + 1 : ℕ) : ℝ)))) ≤ valMant bhiM bhiS ∧
      bhiM ≤ 2 ^ 63 := by
  have hinv_len : innerInv8SqrtNorm.length = 2943 := innerStaticHeader_facts.2.2.1
  have hval_one : valMant (1 <<< 62) 62 = 1 := by
    unfold valMant; norm_num
  have hcap_one : (1 <<< 62 : ℕ) ≤ 2 ^ 63 := by decide
  have hgo : ∀ (rem baseBlk : ℕ) (xs : List (ℕ × ℕ × ℕ)),
      xs = innerInv8SqrtNorm.drop (16 * baseBlk) →
      baseBlk + rem ≤ 183 →
      (buildBlock16Factors.go rem xs).length = rem ∧
      ∀ j < rem,
        let ((bloM, bloS), (bhiM, bhiS)) := (buildBlock16Factors.go rem xs).getD j ((0, 0), (0, 0))
        valMant bloM bloS ≤
          ∏ i ∈ Finset.range 16, (1 / (8 * √((16 * (baseBlk + j) + i + 1 : ℕ) : ℝ))) ∧
        (∏ i ∈ Finset.range 16, (1 / (8 * √((16 * (baseBlk + j) + i + 1 : ℕ) : ℝ)))) ≤
          valMant bhiM bhiS ∧
        bhiM ≤ 2 ^ 63 := by
    intro rem
    induction rem with
    | zero =>
        intro _ _ _ _
        exact ⟨rfl, fun j hj => by omega_safe⟩
    | succ rem ih =>
        intro baseBlk xs hxs hle
        unfold buildBlock16Factors.go
        have hxs_len : 16 ≤ xs.length := by
          rw [hxs, List.length_drop, hinv_len]; omega_safe
        have htake_len : (xs.take 16).length = 16 := List.length_take_of_le hxs_len
        obtain ⟨sub_len, sub_bd⟩ := ih (baseBlk + 1) (xs.drop 16)
          (by rw [hxs, List.drop_drop]; congr 1) (by omega_safe)
        refine ⟨by simp [sub_len], fun j hj => ?_⟩
        rcases j with _ | j
        · simp only [List.getD, List.getElem?_cons_zero, Option.getD_some, Nat.add_zero]
          have hchunk := buildBlockFactors_fold_sound (xs.take 16) (16 * baseBlk)
            (1 <<< 62) 62 (1 <<< 62) 62 1 zero_le_one hval_one.le hval_one.ge hcap_one
            (fun i hi => by
              rw [htake_len] at hi
              have hget : (xs.take 16).getD i (0, 0, 0) =
                  innerInv8SqrtNorm.getD (16 * baseBlk + i) (0, 0, 0) := by
                rw [hxs]
                simp [List.getD, List.getElem?_take_of_lt hi, List.getElem?_drop]
              rw [hget]
              exact invEightSqrtNorm_bounds (by omega_safe))
          rw [htake_len, one_mul] at hchunk
          exact hchunk
        · simp only [List.getD, List.getElem?_cons_succ]
          have hs := sub_bd j (Nat.lt_of_succ_lt_succ hj)
          have hadd : baseBlk + 1 + j = baseBlk + (j + 1) := by omega_safe
          rwa [hadd] at hs
  have hmain := hgo 183 0 innerInv8SqrtNorm (by simp) (by omega_safe)
  simpa [buildBlock16Factors] using hmain

attribute [local irreducible]
  normSmallMode63 innerInv8SqrtNorm innerGaussWindowSpecs buildBlock16Factors
  innerGaussEvenSubharmonic68 innerGaussOddSubharmonic68
  innerGaussEvenLowerCarrier68 innerGaussOddLowerCarrier68
  innerGaussEvenMidCarrier68 innerGaussOddMidCarrier68
  innerGaussEvenUpperCarrier68 innerGaussOddUpperCarrier68

private lemma hermiteGaussMode_blockStep (m b : ℕ) :
    hermiteGaussMode ((m : ℝ) / 8) (16 * (b + 1)) =
      hermiteGaussMode ((m : ℝ) / 8) (16 * b) * ((m : ℝ) ^ 16) *
        ∏ j ∈ Finset.range 16, (1 / (8 * √((16 * b + j + 1 : ℕ) : ℝ))) := by
  have hstep : ∀ n : ℕ,
      hermiteGaussMode ((m : ℝ) / 8) (16 * b + n) =
        hermiteGaussMode ((m : ℝ) / 8) (16 * b) * ((m : ℝ) ^ n) *
          ∏ j ∈ Finset.range n, (1 / (8 * √((16 * b + j + 1 : ℕ) : ℝ))) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [show 16 * b + (n + 1) = (16 * b + n) + 1 by omega_safe,
          hermiteGaussMode_succ, ih, pow_succ, Finset.prod_range_succ]
        ring
  simpa [Nat.mul_succ] using hstep 16

private lemma pairInv_drop_cons :
    ∀ (r : ℕ) (xs : List (ℕ × ℕ × ℕ)),
      2 * r < xs.length →
      ∃ rest,
        (buildCertifiedGaussSlice64CPS.pairInv xs).drop r =
          (xs.getD (2 * r) (0, 0, 0),
            if 2 * r + 1 < xs.length then xs.getD (2 * r + 1) (0, 0, 0)
            else (1 <<< 62, 1 <<< 62, 62)) :: rest := by
  intro r
  induction r with
  | zero =>
      intro xs hlen
      rcases xs with _ | ⟨a, _ | ⟨b, tl⟩⟩
      · simp at hlen
      · refine ⟨[], ?_⟩
        simp [buildCertifiedGaussSlice64CPS.pairInv, List.getD]
      · refine ⟨buildCertifiedGaussSlice64CPS.pairInv tl, ?_⟩
        simp [buildCertifiedGaussSlice64CPS.pairInv, List.getD]
  | succ r ih =>
      intro xs hlen
      rcases xs with _ | ⟨a, _ | ⟨b, tl⟩⟩
      · simp at hlen
      · simp at hlen
      · obtain ⟨rest, hrest⟩ := ih tl (by simp at hlen; omega_safe)
        refine ⟨rest, ?_⟩
        simp only [buildCertifiedGaussSlice64CPS.pairInv, List.drop_succ_cons]
        rw [hrest]
        congr 1
        have h1 : tl.getD (2 * r) (0, 0, 0) = (a :: b :: tl).getD (2 * (r + 1)) (0, 0, 0) := by
          rw [show 2 * (r + 1) = 2 * r + 2 by omega_safe]
          simp [List.getD]
        have h2 : (2 * r + 1 < tl.length) ↔ (2 * (r + 1) + 1 < (a :: b :: tl).length) := by
          simp; omega_safe
        have h3 : tl.getD (2 * r + 1) (0, 0, 0) = (a :: b :: tl).getD (2 * (r + 1) + 1) (0, 0, 0) := by
          rw [show 2 * (r + 1) + 1 = (2 * r + 1) + 2 by omega_safe]
          simp [List.getD]
        rw [h1, h3]
        by_cases hc : 2 * r + 1 < tl.length
        · rw [if_pos hc, if_pos (h2.mp hc)]
        · rw [if_neg hc, if_neg (h2.not.mp hc)]

@[simp] lemma strictRevPairs_eq {α : Type} :
    ∀ (xs acc : List (ℕ × ℕ)) (f : List (ℕ × ℕ) → α),
      strictRevPairs xs acc f = f (xs.reverse ++ acc)
  | [], acc, f => by simp [strictRevPairs]
  | (a, b) :: xs, acc, f => by
      simp [strictRevPairs, strictRevPairs_eq xs ((a, b) :: acc) f, List.append_assoc]

@[simp] lemma withStrictPairList_eq {α : Type} (xs : List (ℕ × ℕ)) (f : List (ℕ × ℕ) → α) :
    withStrictPairList xs f = f xs := by
  simp [withStrictPairList]

def gaussRowValid (m : ℕ) (evRow odRow : ℕ × ℕ) : Prop :=
  evRow.1 = odRow.1 ∧
  evRow.1 ≤ 1472 ∧
  (∀ j, natLimb 68 evRow.2 j < 2 ^ 65) ∧
  (∀ j, natLimb 68 odRow.2 j < 2 ^ 65) ∧
  evRow.2 < (2 ^ 68) ^ (1472 - evRow.1) ∧
  odRow.2 < (2 ^ 68) ^ (1472 - odRow.1) ∧
  (∀ r < 1472,
    |(lookupGaussRowPacked evRow r : ℝ) / (2 : ℝ) ^ 64 -
      hermiteGaussMode ((m : ℝ) / 8) (2 * r)| ≤ 65535 / (2 : ℝ) ^ 64) ∧
  (∀ r < 1472,
    |(lookupGaussRowPacked odRow r : ℝ) / (2 : ℝ) ^ 64 -
      hermiteGaussMode ((m : ℝ) / 8) (2 * r + 1)| ≤ 65535 / (2 : ℝ) ^ 64)

private lemma stepBlocks_sound (m : ℕ) :
    ∀ (rem bBase : ℕ) (bs : List ((ℕ × ℤ) × (ℕ × ℤ)))
      (m16Lo : ℕ) (s16Lo : ℤ) (m16Hi : ℕ) (s16Hi : ℤ)
      (mlo : ℕ) (slo : ℤ) (mhi : ℕ) (shi : ℤ),
      bs = buildBlock16Factors.drop bBase →
      bBase + rem ≤ 183 →
      valMant m16Lo s16Lo ≤ (m : ℝ) ^ 16 →
      (m : ℝ) ^ 16 ≤ valMant m16Hi s16Hi →
      m16Hi ≤ 2 ^ 63 →
      valMant mlo slo ≤ hermiteGaussMode ((m : ℝ) / 8) (16 * bBase) →
      hermiteGaussMode ((m : ℝ) / 8) (16 * bBase) ≤ valMant mhi shi →
      mhi ≤ 2 ^ 63 →
      let res := buildCertifiedGaussSlice64CPS.stepBlocks rem bs m16Lo s16Lo m16Hi s16Hi mlo slo mhi shi
      valMant res.mlo res.slo ≤ hermiteGaussMode ((m : ℝ) / 8) (16 * (bBase + rem)) ∧
      hermiteGaussMode ((m : ℝ) / 8) (16 * (bBase + rem)) ≤ valMant res.mhi res.shi ∧
      res.mhi ≤ 2 ^ 63 := by
  intro rem
  induction rem with
  | zero =>
      intro bBase bs _ _ _ _ mlo slo mhi shi _ _ _ _ _ hlo hhi hcap
      simpa [buildCertifiedGaussSlice64CPS.stepBlocks] using ⟨hlo, hhi, hcap⟩
  | succ rem ih =>
      intro bBase bs m16Lo s16Lo m16Hi s16Hi mlo slo mhi shi hbs hle hm16_lo hm16_hi hm16_cap
        hlo hhi hcap
      obtain ⟨hblk_len, hblk_bd⟩ := buildBlockFactors_sound
      have hb_lt : bBase < buildBlock16Factors.length := by omega_safe
      have hbs_cons : bs = buildBlock16Factors.getD bBase ((0, 0), (0, 0)) ::
          buildBlock16Factors.drop (bBase + 1) := by
        rw [hbs, List.drop_eq_getElem_cons hb_lt]
        simp [List.getD, hb_lt]
      rcases hget : buildBlock16Factors.getD bBase ((0, 0), (0, 0)) with ⟨⟨bloM, bloS⟩, ⟨bhiM, bhiS⟩⟩
      have hbbd := hblk_bd bBase (by omega_safe)
      rw [hget] at hbs_cons hbbd
      dsimp only at hbbd
      rcases hbbd with ⟨hblo, hbhi, hbhi_cap⟩
      rw [hbs_cons]
      unfold buildCertifiedGaussSlice64CPS.stepBlocks
      dsimp only
      set nlo1 := mul63LoStrict mlo slo m16Lo s16Lo
      set nlo2 := mul63LoStrict nlo1.mant nlo1.exp bloM bloS
      set nhi1 := mul63HiStrict mhi shi m16Hi s16Hi
      set nhi2 := mul63HiStrict nhi1.mant nhi1.exp bhiM bhiS
      have hg_nn := hermiteGaussMode_nonneg_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) / 8) (16 * bBase)
      have hp_nn : (0 : ℝ) ≤ ∏ j ∈ Finset.range 16, (1 / (8 * √((16 * bBase + j + 1 : ℕ) : ℝ))) :=
        Finset.prod_nonneg fun _ _ => by positivity
      have hnlo1 : valMant nlo1.mant nlo1.exp ≤
          hermiteGaussMode ((m : ℝ) / 8) (16 * bBase) * (m : ℝ) ^ 16 :=
        (mulMantLoStrict_le _ _ _ _).trans (mul_le_mul hlo hm16_lo (valMant_nonneg _ _) hg_nn)
      have hnlo2 : valMant nlo2.mant nlo2.exp ≤ hermiteGaussMode ((m : ℝ) / 8) (16 * (bBase + 1)) := by
        rw [hermiteGaussMode_blockStep]
        exact (mulMantLoStrict_le _ _ _ _).trans
          (mul_le_mul hnlo1 hblo (valMant_nonneg _ _) (mul_nonneg hg_nn (by positivity)))
      obtain ⟨hnhi1_m, hnhi1_c⟩ := le_mulMantHiStrict mhi shi m16Hi s16Hi hcap hm16_cap
      have hnhi1 : hermiteGaussMode ((m : ℝ) / 8) (16 * bBase) * (m : ℝ) ^ 16 ≤
          valMant nhi1.mant nhi1.exp :=
        (mul_le_mul hhi hm16_hi (by positivity) (valMant_nonneg _ _)).trans hnhi1_m
      obtain ⟨hnhi2_m, hnhi2_c⟩ := le_mulMantHiStrict nhi1.mant nhi1.exp bhiM bhiS hnhi1_c hbhi_cap
      have hnhi2 : hermiteGaussMode ((m : ℝ) / 8) (16 * (bBase + 1)) ≤ valMant nhi2.mant nhi2.exp := by
        rw [hermiteGaussMode_blockStep]
        exact (mul_le_mul hnhi1 hbhi hp_nn (valMant_nonneg _ _)).trans hnhi2_m
      have hsub := ih (bBase + 1) (buildBlock16Factors.drop (bBase + 1))
        m16Lo s16Lo m16Hi s16Hi nlo2.mant nlo2.exp nhi2.mant nhi2.exp
        rfl (by omega_safe) hm16_lo hm16_hi hm16_cap hnlo2 hnhi2 hnhi2_c
      have hadd : bBase + 1 + rem = bBase + (rem + 1) := by omega_safe
      rwa [hadd] at hsub

private lemma midpointScale_sound {glo ghi : ℕ} {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hlo : (glo : ℝ) / (2 : ℝ) ^ 64 ≤ x)
    (hhi : x ≤ (ghi : ℝ) / (2 : ℝ) ^ 64)
    (hrad : (if ghi - ((glo + ghi) >>> 1) ≥ ((glo + ghi) >>> 1) - glo
             then ghi - ((glo + ghi) >>> 1) else ((glo + ghi) >>> 1) - glo) ≤ 65535) :
    let mid := (glo + ghi) >>> 1
    mid < 2 ^ 65 ∧ |((mid : ℝ) / (2 : ℝ) ^ 64) - x| ≤ 65535 / (2 : ℝ) ^ 64 := by
  intro mid
  have hmid_div : mid = (glo + ghi) / 2 := by
    dsimp only [mid]; rw [nat_shiftRight_eq_div_pow, pow_one]
  have hglo_le_ghi : glo ≤ ghi := by
    have h1 : (glo : ℝ) ≤ (ghi : ℝ) := by
      have := hlo.trans hhi
      rwa [div_le_div_iff_of_pos_right (by positivity)] at this
    exact_mod_cast h1
  have hglo_le_sf : glo ≤ 2 ^ 64 := by
    have h1 : (glo : ℝ) ≤ ((2 ^ 64 : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat]
      have := hlo.trans hx1
      rwa [div_le_one (by positivity)] at this
    exact Nat.cast_le.mp h1
  have hr1 : ghi - mid ≤ 65535 := by
    split_ifs at hrad with hge
    · exact hrad
    · omega_safe
  have hr2 : mid - glo ≤ 65535 := by
    split_ifs at hrad with hge
    · omega_safe
    · exact hrad
  have hmid_ge : glo ≤ mid := by omega_safe
  have hmid_le : mid ≤ ghi := by omega_safe
  refine ⟨by omega_safe, ?_⟩
  rw [abs_le]
  have hd1 : (mid : ℝ) - (glo : ℝ) ≤ 65535 := by
    have : ((mid - glo : ℕ) : ℝ) ≤ 65535 := by exact_mod_cast hr2
    rw [Nat.cast_sub hmid_ge] at this; exact this
  have hd2 : (ghi : ℝ) - (mid : ℝ) ≤ 65535 := by
    have : ((ghi - mid : ℕ) : ℝ) ≤ 65535 := by exact_mod_cast hr1
    rw [Nat.cast_sub hmid_le] at this; exact this
  constructor
  · have : (mid : ℝ) / (2 : ℝ) ^ 64 - x ≤ ((mid : ℝ) - (glo : ℝ)) / (2 : ℝ) ^ 64 := by
      rw [sub_div]; linarith
    have : ((mid : ℝ) - (glo : ℝ)) / (2 : ℝ) ^ 64 ≤ 65535 / (2 : ℝ) ^ 64 :=
      div_le_div_of_nonneg_right hd1 (by positivity)
    linarith
  · have : x - (mid : ℝ) / (2 : ℝ) ^ 64 ≤ ((ghi : ℝ) - (mid : ℝ)) / (2 : ℝ) ^ 64 := by
      rw [sub_div]; linarith
    have : ((ghi : ℝ) - (mid : ℝ)) / (2 : ℝ) ^ 64 ≤ 65535 / (2 : ℝ) ^ 64 :=
      div_le_div_of_nonneg_right hd2 (by positivity)
    linarith

private lemma runActiveWindow_okAcc :
    ∀ (rem rCur mn : ℕ) (ms : ℤ) (ps : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)))
      (mlo : ℕ) (slo : ℤ) (mhi : ℕ) (shi : ℤ) (evRev odRev : List ℕ) (okAcc : Bool),
      (buildCertifiedGaussSlice64CPS.runActiveWindow rem rCur mn ms ps mlo slo mhi shi
        evRev odRev okAcc).ok = true → okAcc = true := by
  intro rem
  induction rem with
  | zero =>
      intro _ _ _ _ _ _ _ _ _ _ okAcc h; simpa [buildCertifiedGaussSlice64CPS.runActiveWindow] using h
  | succ rem ih =>
      intro rCur mn ms ps mlo slo mhi shi evRev odRev okAcc h
      rcases ps with _ | ⟨⟨⟨ilo0, ihi0, ish0⟩, ⟨ilo1, ihi1, ish1⟩⟩, pRest⟩
      · simpa [buildCertifiedGaussSlice64CPS.runActiveWindow] using h
      · unfold buildCertifiedGaussSlice64CPS.runActiveWindow at h
        rcases h1a : mul63LoStrict mlo slo mn ms with ⟨mloA, sloA⟩
        rcases h1b : mul63LoStrict mloA sloA ilo0 (ish0 : ℤ) with ⟨mlo1, slo1⟩
        rcases h2a : mul63HiStrict mhi shi mn ms with ⟨mhiA, shiA⟩
        rcases h2b : mul63HiStrict mhiA shiA ihi0 (ish0 : ℤ) with ⟨mhi1, shi1⟩
        rw [h1a] at h; dsimp only at h
        rw [h1b, h2a] at h; dsimp only at h
        rw [h2b] at h; dsimp only at h
        by_cases hlt : rCur + 1 < 1472
        · simp only [hlt, ↓reduceIte] at h
          rcases h3a : mul63LoStrict mlo1 slo1 mn ms with ⟨mloB, sloB⟩
          rcases h3b : mul63LoStrict mloB sloB ilo1 (ish1 : ℤ) with ⟨nlo2, nslo2⟩
          rcases h4a : mul63HiStrict mhi1 shi1 mn ms with ⟨mhiB, shiB⟩
          rcases h4b : mul63HiStrict mhiB shiB ihi1 (ish1 : ℤ) with ⟨nhi2, nshi2⟩
          rw [h3a] at h; dsimp only at h
          rw [h3b, h4a] at h; dsimp only at h
          rw [h4b] at h; simp only [withStrictNat_eq] at h
          have h1 := ih _ _ _ _ _ _ _ _ _ _ _ h
          simp only [Bool.and_eq_true] at h1
          exact h1.1.1
        · simp only [hlt, ↓reduceIte, withStrictNat_eq, Bool.and_eq_true] at h
          exact h.1.1

private lemma runActiveWindow_sound (m : ℕ) (hm : m ≤ 511) :
    ∀ (rem rCur : ℕ) (ps : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)))
      (mlo : ℕ) (slo : ℤ) (mhi : ℕ) (shi : ℤ) (evRev odRev : List ℕ) (okAcc : Bool),
      ps = (buildCertifiedGaussSlice64CPS.pairInv innerInv8SqrtNorm).drop rCur →
      rCur + rem ≤ 1472 →
      valMant mlo slo ≤ hermiteGaussMode ((m : ℝ) / 8) (2 * rCur) →
      hermiteGaussMode ((m : ℝ) / 8) (2 * rCur) ≤ valMant mhi shi →
      mhi ≤ 2 ^ 63 →
      (buildCertifiedGaussSlice64CPS.runActiveWindow rem rCur
        (normSmallMode63 m).1 (normSmallMode63 m).2 ps
        mlo slo mhi shi evRev odRev okAcc).ok = true →
      ∃ evTail odTail : List ℕ,
        (buildCertifiedGaussSlice64CPS.runActiveWindow rem rCur
          (normSmallMode63 m).1 (normSmallMode63 m).2 ps
          mlo slo mhi shi evRev odRev okAcc).evOut = evRev.reverse ++ evTail ∧
        (buildCertifiedGaussSlice64CPS.runActiveWindow rem rCur
          (normSmallMode63 m).1 (normSmallMode63 m).2 ps
          mlo slo mhi shi evRev odRev okAcc).odOut = odRev.reverse ++ odTail ∧
        evTail.length = rem ∧
        odTail.length = rem ∧
        (∀ j < rem,
          evTail.getD j 0 < 2 ^ 65 ∧
          |((evTail.getD j 0 : ℝ) / (2 : ℝ) ^ 64) -
            hermiteGaussMode ((m : ℝ) / 8) (2 * (rCur + j))| ≤ 65535 / (2 : ℝ) ^ 64) ∧
        (∀ j < rem,
          odTail.getD j 0 < 2 ^ 65 ∧
          |((odTail.getD j 0 : ℝ) / (2 : ℝ) ^ 64) -
            hermiteGaussMode ((m : ℝ) / 8) (2 * (rCur + j) + 1)| ≤ 65535 / (2 : ℝ) ^ 64) ∧
        (0 < rem → rCur + rem < 1472 →
          hermiteGaussMode ((m : ℝ) / 8) (2 * (rCur + rem)) ≤
            valMant (buildCertifiedGaussSlice64CPS.runActiveWindow rem rCur
              (normSmallMode63 m).1 (normSmallMode63 m).2 ps
              mlo slo mhi shi evRev odRev okAcc).endM
              (buildCertifiedGaussSlice64CPS.runActiveWindow rem rCur
                (normSmallMode63 m).1 (normSmallMode63 m).2 ps
                mlo slo mhi shi evRev odRev okAcc).endS ∧
          (buildCertifiedGaussSlice64CPS.runActiveWindow rem rCur
            (normSmallMode63 m).1 (normSmallMode63 m).2 ps
            mlo slo mhi shi evRev odRev okAcc).endM ≤ 2 ^ 63) := by
  obtain ⟨hmn_val, hmn_cap⟩ := normSmallModeMant_sound m hm
  set mn := (normSmallMode63 m).1
  set ms := (normSmallMode63 m).2
  have hinv_len : innerInv8SqrtNorm.length = 2943 := innerStaticHeader_facts.2.2.1
  have hα_nn : (0 : ℝ) ≤ (m : ℝ) / 8 := by positivity
  intro rem
  induction rem with
  | zero =>
      intro rCur ps mlo slo mhi shi evRev odRev okAcc _ _ _ _ _ _
      refine ⟨[], [], ?_, ?_, rfl, rfl, fun _ h => by omega_safe, fun _ h => by omega_safe,
        fun h => by omega_safe⟩ <;> simp [buildCertifiedGaussSlice64CPS.runActiveWindow]
  | succ rem ih =>
      intro rCur ps mlo slo mhi shi evRev odRev okAcc hps hle hlo hhi hcap hok
      have hr_lt : rCur < 1472 := by omega_safe
      have h2r_lt : 2 * rCur < innerInv8SqrtNorm.length := by omega_safe
      obtain ⟨rest0, hcons0⟩ := pairInv_drop_cons rCur innerInv8SqrtNorm h2r_lt
      have hrest_eq : rest0 = (buildCertifiedGaussSlice64CPS.pairInv innerInv8SqrtNorm).drop (rCur + 1) := by
        have hd := congrArg (List.drop 1) hcons0
        rw [List.drop_drop] at hd
        simpa using hd.symm
      rw [hrest_eq] at hcons0
      set p0 := innerInv8SqrtNorm.getD (2 * rCur) (0, 0, 0)
      set p1 := if 2 * rCur + 1 < innerInv8SqrtNorm.length
                then innerInv8SqrtNorm.getD (2 * rCur + 1) (0, 0, 0)
                else (1 <<< 62, 1 <<< 62, 62)
      rcases hp0 : p0 with ⟨ilo0, ihi0, ish0⟩
      rcases hp1 : p1 with ⟨ilo1, ihi1, ish1⟩
      change _ = (p0, p1) :: _ at hcons0
      rw [hp0, hp1] at hcons0
      have hps_cons : ps = ((ilo0, ihi0, ish0), (ilo1, ihi1, ish1)) ::
          (buildCertifiedGaussSlice64CPS.pairInv innerInv8SqrtNorm).drop (rCur + 1) :=
        hps.trans hcons0
      -- Bounds for step `2 * rCur -> 2 * rCur + 1`
      have hinv0 := invEightSqrtNorm_bounds (k := 2 * rCur) (by omega_safe)
      have hp0_def : innerInv8SqrtNorm.getD (2 * rCur) (0, 0, 0) = (ilo0, ihi0, ish0) := hp0
      rw [hp0_def] at hinv0
      dsimp only at hinv0
      rcases hinv0 with ⟨hilo0, hihi0, hihi0_cap⟩
      have hg_2r_succ : hermiteGaussMode ((m : ℝ) / 8) (2 * rCur + 1) =
          hermiteGaussMode ((m : ℝ) / 8) (2 * rCur) * (m : ℝ) *
            (1 / (8 * √((2 * rCur + 1 : ℕ) : ℝ))) := by
        rw [hermiteGaussMode_succ]; ring
      set mloA := mul63LoStrict mlo slo mn ms
      set mlo1 := mul63LoStrict mloA.mant mloA.exp ilo0 (ish0 : ℤ)
      set mhiA := mul63HiStrict mhi shi mn ms
      set mhi1 := mul63HiStrict mhiA.mant mhiA.exp ihi0 (ish0 : ℤ)
      have hmloA : valMant mloA.mant mloA.exp ≤ hermiteGaussMode ((m : ℝ) / 8) (2 * rCur) * (m : ℝ) := by
        have := mulMantLoStrict_le mlo slo mn ms
        rw [hmn_val] at this
        exact this.trans (mul_le_mul_of_nonneg_right hlo (Nat.cast_nonneg m))
      have hmlo1 : valMant mlo1.mant mlo1.exp ≤ hermiteGaussMode ((m : ℝ) / 8) (2 * rCur + 1) := by
        rw [hg_2r_succ]
        exact (mulMantLoStrict_le _ _ _ _).trans (mul_le_mul hmloA hilo0 (valMant_nonneg _ _)
          (mul_nonneg (hermiteGaussMode_nonneg_of_nonneg hα_nn _) (Nat.cast_nonneg m)))
      obtain ⟨hmhiA_m, hmhiA_c⟩ := le_mulMantHiStrict mhi shi mn ms hcap hmn_cap
      have hmhiA : hermiteGaussMode ((m : ℝ) / 8) (2 * rCur) * (m : ℝ) ≤ valMant mhiA.mant mhiA.exp := by
        have h1 := (mul_le_mul_of_nonneg_right hhi (valMant_nonneg mn ms)).trans hmhiA_m
        rwa [hmn_val] at h1
      obtain ⟨hmhi1_m, hmhi1_c⟩ := le_mulMantHiStrict mhiA.mant mhiA.exp ihi0 (ish0 : ℤ) hmhiA_c hihi0_cap
      have hmhi1 : hermiteGaussMode ((m : ℝ) / 8) (2 * rCur + 1) ≤ valMant mhi1.mant mhi1.exp := by
        rw [hg_2r_succ]
        exact (mul_le_mul hmhiA hihi0 (by positivity) (valMant_nonneg _ _)).trans hmhi1_m
      -- Midpoints `mid0` and `mid1`
      set glo0 := toSf64Lo mlo slo
      set ghi0 := toSf64Hi mhi shi
      set mid0 := (glo0 + ghi0) >>> 1
      set glo1 := toSf64Lo mlo1.mant mlo1.exp
      set ghi1 := toSf64Hi mhi1.mant mhi1.exp
      set mid1 := (glo1 + ghi1) >>> 1
      have hmk63 : ∀ z : MantExp63, z = ⟨z.mant, z.exp⟩ := fun z => by cases z; rfl
      have hloA_mk : mul63LoStrict mlo slo mn ms = ⟨mloA.mant, mloA.exp⟩ := hmk63 mloA
      have hlo1_mk : mul63LoStrict mloA.mant mloA.exp ilo0 (ish0 : ℤ) = ⟨mlo1.mant, mlo1.exp⟩ := hmk63 mlo1
      have hhiA_mk : mul63HiStrict mhi shi mn ms = ⟨mhiA.mant, mhiA.exp⟩ := hmk63 mhiA
      have hhi1_mk : mul63HiStrict mhiA.mant mhiA.exp ihi0 (ish0 : ℤ) = ⟨mhi1.mant, mhi1.exp⟩ := hmk63 mhi1
      rw [hps_cons] at hok ⊢
      unfold buildCertifiedGaussSlice64CPS.runActiveWindow at hok ⊢
      rw [hloA_mk] at hok ⊢; dsimp only at hok ⊢
      rw [hlo1_mk, hhiA_mk] at hok ⊢; dsimp only at hok ⊢
      rw [hhi1_mk] at hok ⊢; dsimp only at hok ⊢
      by_cases hlt1472 : rCur + 1 < 1472
      · simp only [hlt1472, ↓reduceIte] at hok ⊢
        -- Bounds for step `2 * rCur + 1 -> 2 * (rCur + 1)`
        have h2r1_lt : 2 * rCur + 1 < innerInv8SqrtNorm.length := by omega_safe
        have hp1_def : innerInv8SqrtNorm.getD (2 * rCur + 1) (0, 0, 0) = (ilo1, ihi1, ish1) := by
          dsimp only [p1] at hp1; rwa [if_pos h2r1_lt] at hp1
        have hinv1 := invEightSqrtNorm_bounds (k := 2 * rCur + 1) (by omega_safe)
        rw [hp1_def] at hinv1; dsimp only at hinv1
        rcases hinv1 with ⟨hilo1, hihi1, hihi1_cap⟩
        have hg_2r1_succ : hermiteGaussMode ((m : ℝ) / 8) (2 * (rCur + 1)) =
            hermiteGaussMode ((m : ℝ) / 8) (2 * rCur + 1) * (m : ℝ) *
              (1 / (8 * √((2 * rCur + 1 + 1 : ℕ) : ℝ))) := by
          rw [show 2 * (rCur + 1) = (2 * rCur + 1) + 1 by omega_safe, hermiteGaussMode_succ]; ring
        set mloB := mul63LoStrict mlo1.mant mlo1.exp mn ms
        set nlo2 := mul63LoStrict mloB.mant mloB.exp ilo1 (ish1 : ℤ)
        set mhiB := mul63HiStrict mhi1.mant mhi1.exp mn ms
        set nhi2 := mul63HiStrict mhiB.mant mhiB.exp ihi1 (ish1 : ℤ)
        simp only [withStrictNat_eq] at hok ⊢
        have hok_here := runActiveWindow_okAcc rem (rCur + 1) mn ms _ _ _ _ _ _ _ _ hok
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok_here
        rcases hok_here with ⟨⟨_, hrad0⟩, hrad1⟩
        have hmid0 := midpointScale_sound (hermiteGaussMode_nonneg_of_nonneg hα_nn _)
          (hermiteGaussMode_le_one hα_nn _)
          ((toScaleLo_le mlo slo).trans hlo) (hhi.trans (le_toScaleHi mhi shi hcap)) hrad0
        have hmid1 := midpointScale_sound (hermiteGaussMode_nonneg_of_nonneg hα_nn _)
          (hermiteGaussMode_le_one hα_nn _)
          ((toScaleLo_le _ _).trans hmlo1) (hmhi1.trans (le_toScaleHi _ _ hmhi1_c)) hrad1
        have hmloB : valMant mloB.mant mloB.exp ≤
            hermiteGaussMode ((m : ℝ) / 8) (2 * rCur + 1) * (m : ℝ) := by
          have := mulMantLoStrict_le mlo1.mant mlo1.exp mn ms
          rw [hmn_val] at this
          exact this.trans (mul_le_mul_of_nonneg_right hmlo1 (Nat.cast_nonneg m))
        have hnlo2 : valMant nlo2.mant nlo2.exp ≤
            hermiteGaussMode ((m : ℝ) / 8) (2 * (rCur + 1)) := by
          rw [hg_2r1_succ]
          exact (mulMantLoStrict_le _ _ _ _).trans (mul_le_mul hmloB hilo1 (valMant_nonneg _ _)
            (mul_nonneg (hermiteGaussMode_nonneg_of_nonneg hα_nn _) (Nat.cast_nonneg m)))
        obtain ⟨hmhiB_m, hmhiB_c⟩ := le_mulMantHiStrict mhi1.mant mhi1.exp mn ms hmhi1_c hmn_cap
        have hmhiB : hermiteGaussMode ((m : ℝ) / 8) (2 * rCur + 1) * (m : ℝ) ≤
            valMant mhiB.mant mhiB.exp := by
          have h1 := (mul_le_mul_of_nonneg_right hmhi1 (valMant_nonneg mn ms)).trans hmhiB_m
          rwa [hmn_val] at h1
        obtain ⟨hnhi2_m, hnhi2_c⟩ := le_mulMantHiStrict mhiB.mant mhiB.exp ihi1 (ish1 : ℤ) hmhiB_c hihi1_cap
        have hnhi2 : hermiteGaussMode ((m : ℝ) / 8) (2 * (rCur + 1)) ≤
            valMant nhi2.mant nhi2.exp := by
          rw [hg_2r1_succ]
          exact (mul_le_mul hmhiB hihi1 (by positivity) (valMant_nonneg _ _)).trans hnhi2_m
        obtain ⟨evT, odT, hev_out, hod_out, hev_len, hod_len, hev_bd, hod_bd, hend_bd⟩ :=
          ih (rCur + 1) _ nlo2.mant nlo2.exp nhi2.mant nhi2.exp
            (mid0 :: evRev) (mid1 :: odRev) _ rfl (by omega_safe) hnlo2 hnhi2 hnhi2_c hok
        refine ⟨mid0 :: evT, mid1 :: odT, ?_, ?_, by simp [hev_len], by simp [hod_len], ?_, ?_, ?_⟩
        · simpa [List.append_assoc, mid0, glo0, ghi0] using hev_out
        · simpa [List.append_assoc, mid1, glo1, ghi1] using hod_out
        · intro j hj
          rcases j with _ | j
          · simpa [List.getD] using hmid0
          · have hs := hev_bd j (Nat.lt_of_succ_lt_succ hj)
            have hadd : rCur + 1 + j = rCur + (j + 1) := by omega_safe
            simpa [List.getD, hadd] using hs
        · intro j hj
          rcases j with _ | j
          · simpa [List.getD] using hmid1
          · have hs := hod_bd j (Nat.lt_of_succ_lt_succ hj)
            have hadd : rCur + 1 + j = rCur + (j + 1) := by omega_safe
            simpa [List.getD, hadd] using hs
        · intro _ hlt_end
          rcases rem with _ | rem'
          · simp only [buildCertifiedGaussSlice64CPS.runActiveWindow, Nat.add_one]
            exact ⟨hnhi2, hnhi2_c⟩
          · have hs := hend_bd (Nat.succ_pos _) (by omega_safe)
            have hadd : rCur + 1 + (rem' + 1) = rCur + (rem' + 1 + 1) := by omega_safe
            rwa [hadd] at hs
      · have hrem0 : rem = 0 := by omega_safe
        subst hrem0
        simp only [hlt1472, ↓reduceIte, withStrictNat_eq] at hok ⊢
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        rcases hok with ⟨⟨_, hrad0⟩, hrad1⟩
        have hmid0 := midpointScale_sound (hermiteGaussMode_nonneg_of_nonneg hα_nn _)
          (hermiteGaussMode_le_one hα_nn _)
          ((toScaleLo_le mlo slo).trans hlo) (hhi.trans (le_toScaleHi mhi shi hcap)) hrad0
        have hmid1 := midpointScale_sound (hermiteGaussMode_nonneg_of_nonneg hα_nn _)
          (hermiteGaussMode_le_one hα_nn _)
          ((toScaleLo_le _ _).trans hmlo1) (hmhi1.trans (le_toScaleHi _ _ hmhi1_c)) hrad1
        refine ⟨[mid0], [mid1], by simp [mid0, glo0, ghi0], by simp [mid1, glo1, ghi1], rfl, rfl,
          ?_, ?_, fun _ h => False.elim h⟩
        · intro j hj; have hj0 : j = 0 := by omega_safe
          subst hj0; simpa [List.getD] using hmid0
        · intro j hj; have hj0 : j = 0 := by omega_safe
          subst hj0; simpa [List.getD] using hmid1

private lemma hermiteGaussMode_mono_left {m K : ℕ} (hK : 64 * K ≤ m * m) :
    ∀ k ≤ K, hermiteGaussMode ((m : ℝ) / 8) k ≤ hermiteGaussMode ((m : ℝ) / 8) K := by
  induction K with
  | zero =>
      intro k hk; have : k = 0 := by omega_safe
      subst this; exact le_rfl
  | succ K ih =>
      intro k hk
      by_cases hkeq : k = K + 1
      · subst hkeq; exact le_rfl
      · have hle : k ≤ K := by omega_safe
        refine (ih (by omega_safe) k hle).trans ?_
        rw [hermiteGaussMode_succ]
        have hg_nn := hermiteGaussMode_nonneg_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) / 8) K
        have hge1 : 1 ≤ ((m : ℝ) / 8) / √((K + 1 : ℕ) : ℝ) := by
          rw [le_div_iff₀ (by positivity), one_mul, le_div_iff₀ (by norm_num)]
          have hsq : (√((K + 1 : ℕ) : ℝ) * 8) ^ 2 ≤ (m : ℝ) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]
            have hc : ((64 * (K + 1) : ℕ) : ℝ) ≤ ((m * m : ℕ) : ℝ) := by exact_mod_cast hK
            push_cast at hc ⊢; ring_nf at hc ⊢; linarith
          rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ √((K + 1 : ℕ) : ℝ) * 8),
              ← Real.sqrt_sq (Nat.cast_nonneg m)]
          exact Real.sqrt_le_sqrt hsq
        exact le_mul_of_one_le_left hg_nn hge1

private lemma hermiteGaussMode_antitone_right {m K : ℕ} (hK : m * m ≤ 64 * (K + 1)) :
    ∀ d : ℕ, hermiteGaussMode ((m : ℝ) / 8) (K + d) ≤ hermiteGaussMode ((m : ℝ) / 8) K
  | 0 => le_rfl
  | d + 1 => by
      refine (le_of_le_of_eq ?_ (by ring : 1 * hermiteGaussMode ((m : ℝ) / 8) (K + d) = _)).trans
        (hermiteGaussMode_antitone_right hK d)
      rw [show K + (d + 1) = (K + d) + 1 by omega_safe, hermiteGaussMode_succ]
      refine mul_le_mul_of_nonneg_right ?_
        (hermiteGaussMode_nonneg_of_nonneg (by positivity) _)
      rw [div_le_one (by positivity), div_le_iff₀ (by norm_num)]
      have hsq : (m : ℝ) ^ 2 ≤ (√((K + d + 1 : ℕ) : ℝ) * 8) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        have hnat : m * m ≤ 64 * (K + d + 1) := le_trans hK (by omega_safe)
        have hc : ((m * m : ℕ) : ℝ) ≤ ((64 * (K + d + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at hc ⊢; ring_nf at hc ⊢; linarith
      rw [← Real.sqrt_sq (Nat.cast_nonneg m),
          ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ √((K + d + 1 : ℕ) : ℝ) * 8)]
      exact Real.sqrt_le_sqrt hsq

private lemma packSlotsTreeGauss_limbs {vals : List ℕ}
    (hlen : vals.length ≤ 1472) (hbd : ∀ j < vals.length, vals.getD j 0 < 2 ^ 65) :
    let packed := packSlotsTree 68 12 vals
    packed < (2 ^ 68) ^ vals.length ∧
    (∀ j, natLimb 68 packed j < 2 ^ 65) ∧
    (∀ j, natLimb 68 packed j = if j < vals.length then vals.getD j 0 else 0) := by
  intro packed
  have hbd68 : ∀ x ∈ vals, x < 2 ^ 68 := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have h1 := hbd i hi
    simp only [List.getD, List.getElem?_eq_getElem hi, Option.getD_some] at h1
    exact lt_trans h1 (by decide)
  have hsum := packSlotsTree_eq_sum 68 12 vals (by omega_safe) hbd68
  change packed = _ at hsum
  have hlt : packed < (2 ^ 68) ^ vals.length := by
    rw [hsum, ← pow_mul, mul_comm 68 vals.length]
    exact sum_lt_pow_mul 68 vals.length (fun i => vals.getD i 0)
      (fun i hi => lt_trans (hbd i hi) (by decide))
  have hlimb : ∀ j, natLimb 68 packed j = if j < vals.length then vals.getD j 0 else 0 := by
    intro j
    by_cases hj : j < vals.length
    · rw [if_pos hj, hsum]
      exact natLimb_sum_pow_eq 68 vals.length (by decide) (fun i => vals.getD i 0)
        (fun i hi => lt_trans (hbd i hi) (by decide)) j hj
    · rw [if_neg hj]
      have hge : (2 ^ 68) ^ vals.length ≤ (2 ^ 68) ^ j :=
        Nat.pow_le_pow_right (by positivity) (by omega_safe)
      unfold natLimb
      rw [mul_comm j 68, pow_mul, Nat.div_eq_of_lt (lt_of_lt_of_le hlt hge), Nat.zero_mod]
  refine ⟨hlt, fun j => ?_, hlimb⟩
  rw [hlimb j]
  split_ifs with hj
  · exact hbd j hj
  · decide

attribute [local irreducible]
  packSlotsTree
  buildCertifiedGaussSlice64CPS.pairInv
  buildCertifiedGaussSlice64CPS.stepBlocks
  buildCertifiedGaussSlice64CPS.runActiveWindow

lemma buildCertifiedGaussSliceCPS_sound {mStart count : ℕ} {targetEv targetOd : List (ℕ × ℕ)}
    (hm_pos : 1 ≤ mStart) (hm_end : mStart + count ≤ 512)
    (hok : (buildCertifiedGaussSlice64CPS mStart count fun ok e o =>
      ok && (e == targetEv) && (o == targetOd)) = true) :
    targetEv.length = count ∧
    targetOd.length = count ∧
    ∀ i < count, gaussRowValid (mStart + i) (targetEv.getD i (0, 0)) (targetOd.getD i (0, 0)) := by
  unfold buildCertifiedGaussSlice64CPS at hok
  dsimp only at hok
  set blocks := buildBlock16Factors
  set invPairs := buildCertifiedGaussSlice64CPS.pairInv innerInv8SqrtNorm
  set slice := (innerGaussWindowSpecs.drop (mStart - 1)).take count
  -- First show `loopModes` propagates `okAll = true`
  have hloop_ok : ∀ (m : ℕ) (ws : List (ℕ × ℕ)) (okA : Bool) (evR odR : List (ℕ × ℕ)),
      buildCertifiedGaussSlice64CPS.loopModes (fun ok e o =>
        ok && (e == targetEv) && (o == targetOd)) blocks invPairs m ws okA evR odR = true →
      okA = true := by
    intro m ws
    induction ws generalizing m with
    | nil =>
        intro okA evR odR h
        simp only [buildCertifiedGaussSlice64CPS.loopModes, withStrictPairList_eq,
          Bool.and_eq_true] at h
        exact h.1.1
    | cons w rest ih =>
        rcases w with ⟨bLo, rHi⟩
        intro okA evR odR h
        unfold buildCertifiedGaussSlice64CPS.loopModes at h
        dsimp only at h
        simp only [withStrictNat_eq, withStrictBool_eq] at h
        have h1 := ih (m + 1) _ _ _ h
        simp only [Bool.and_eq_true] at h1
        exact h1.1.1.1
  have hslice_len : slice.length = count :=
    beq_iff_eq.mp (hloop_ok mStart slice (slice.length == count) [] [] hok)
  -- Walk `loopModes` maintaining `evAccRev.reverse` and `odAccRev.reverse` invariants
  have hval_one : valMant (1 <<< 62) 62 = 1 := by
    unfold valMant; norm_num
  have hcap_one : (1 <<< 62 : ℕ) ≤ 2 ^ 63 := by decide
  obtain ⟨hexp_lo, hexp_hi, hexp_cap⟩ := exp_neg_step_bounds
  have hwalk : ∀ (ws : List (ℕ × ℕ)) (m : ℕ) (okA : Bool) (evR odR : List (ℕ × ℕ)),
      m = mStart + evR.length → m + ws.length ≤ 512 →
      evR.length = odR.length →
      (∀ i < evR.length,
        gaussRowValid (mStart + i) (evR.reverse.getD i (0, 0)) (odR.reverse.getD i (0, 0))) →
      buildCertifiedGaussSlice64CPS.loopModes (fun ok e o =>
        ok && (e == targetEv) && (o == targetOd)) blocks invPairs m ws okA evR odR = true →
      targetEv.length = evR.length + ws.length ∧
      targetOd.length = odR.length + ws.length ∧
      ∀ i < evR.length + ws.length,
        gaussRowValid (mStart + i) (targetEv.getD i (0, 0)) (targetOd.getD i (0, 0)) := by
    intro ws
    induction ws with
    | nil =>
        intro m okA evR odR _ _ _ hprev h
        simp only [buildCertifiedGaussSlice64CPS.loopModes, withStrictPairList_eq,
          Bool.and_eq_true, beq_iff_eq] at h
        rcases h with ⟨⟨_, he_eq⟩, ho_eq⟩
        subst he_eq; subst ho_eq
        refine ⟨by simp, by simp, ?_⟩
        simpa using hprev
    | cons w rest ih =>
        rcases w with ⟨bLo, rHi⟩
        intro m okA evR odR hm_eq hm_end hlen_eo hprev h
        have hm511 : m ≤ 511 := by simp at hm_end; omega_safe
        unfold buildCertifiedGaussSlice64CPS.loopModes at h
        dsimp only at h
        simp only [withStrictNat_eq, withStrictBool_eq] at h
        have hok_next := hloop_ok (m + 1) rest _ _ _ h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok_next
        rcases hok_next with ⟨⟨⟨_, hleft⟩, hmid⟩, hright⟩
        rcases hleft with ⟨⟨⟨hbLo183, hrLo_lt⟩, hrHi_le⟩, hleft_tail⟩
        -- Prove `gaussRowValid m (8 * bLo, evPack68) (8 * bLo, odPack68)`
        obtain ⟨hmn_val, hmn_cap⟩ := normSmallModeMant_sound m hm511
        set mn := (normSmallMode63 m).1
        set ms := (normSmallMode63 m).2
        have hm16_lo : valMant (pow63LoStrict 24 mn ms 16 (1 <<< 62) 62).mant
            (pow63LoStrict 24 mn ms 16 (1 <<< 62) 62).exp ≤ (m : ℝ) ^ 16 := by
          have := powMantLoStrict_le 24 mn ms 16 (1 <<< 62) 62 (b := (m : ℝ)) (r := 1)
            (Nat.cast_nonneg m) zero_le_one hmn_val.le hval_one.le (by decide)
          simpa using this
        obtain ⟨hm16_hi0, hm16_cap⟩ := le_powMantHiStrict 24 mn ms 16 (1 <<< 62) 62
          (b := (m : ℝ)) (r := 1)
          (Nat.cast_nonneg m) zero_le_one hmn_val.ge hval_one.ge hmn_cap hcap_one (by decide)
        have hm16_hi : (m : ℝ) ^ 16 ≤
            valMant (pow63HiStrict 24 mn ms 16 (1 <<< 62) 62).mant
              (pow63HiStrict 24 mn ms 16 (1 <<< 62) 62).exp := by simpa using hm16_hi0
        have hexp_m_eq : (Real.exp (-1 / 128)) ^ (m * m) = hermiteGaussMode ((m : ℝ) / 8) 0 := by
          rw [hermiteGaussMode_zero, ← Real.exp_nat_mul]
          congr 1; push_cast; ring
        have hm2_lt : m * m < 2 ^ 24 := by nlinarith
        have hi0_lo : valMant (pow63LoStrict 24 innerExpNeg128Lo63 63 (m * m) (1 <<< 62) 62).mant
            (pow63LoStrict 24 innerExpNeg128Lo63 63 (m * m) (1 <<< 62) 62).exp ≤
            hermiteGaussMode ((m : ℝ) / 8) 0 := by
          rw [← hexp_m_eq]
          have := powMantLoStrict_le 24 innerExpNeg128Lo63 63 (m * m) (1 <<< 62) 62
            (b := Real.exp (-1 / 128)) (r := 1)
            (Real.exp_pos _).le zero_le_one hexp_lo hval_one.le hm2_lt
          simpa using this
        obtain ⟨hi0_hi0, hi0_cap⟩ := le_powMantHiStrict 24 innerExpNeg128Hi63 63 (m * m)
          (1 <<< 62) 62 (b := Real.exp (-1 / 128)) (r := 1)
          (Real.exp_pos _).le zero_le_one hexp_hi hval_one.ge hexp_cap hcap_one hm2_lt
        have hi0_hi : hermiteGaussMode ((m : ℝ) / 8) 0 ≤
            valMant (pow63HiStrict 24 innerExpNeg128Hi63 63 (m * m) (1 <<< 62) 62).mant
              (pow63HiStrict 24 innerExpNeg128Hi63 63 (m * m) (1 <<< 62) 62).exp := by
          rw [← hexp_m_eq]; simpa using hi0_hi0
        set stepRes := buildCertifiedGaussSlice64CPS.stepBlocks bLo blocks
          (pow63LoStrict 24 mn ms 16 (1 <<< 62) 62).mant
          (pow63LoStrict 24 mn ms 16 (1 <<< 62) 62).exp
          (pow63HiStrict 24 mn ms 16 (1 <<< 62) 62).mant
          (pow63HiStrict 24 mn ms 16 (1 <<< 62) 62).exp
          (pow63LoStrict 24 innerExpNeg128Lo63 63 (m * m) (1 <<< 62) 62).mant
          (pow63LoStrict 24 innerExpNeg128Lo63 63 (m * m) (1 <<< 62) 62).exp
          (pow63HiStrict 24 innerExpNeg128Hi63 63 (m * m) (1 <<< 62) 62).mant
          (pow63HiStrict 24 innerExpNeg128Hi63 63 (m * m) (1 <<< 62) 62).exp
        have hstep_bd := stepBlocks_sound m bLo 0 blocks _ _ _ _ _ _ _ _
          (by simp [blocks]) (by omega_safe) hm16_lo hm16_hi hm16_cap
          (by simpa using hi0_lo) (by simpa using hi0_hi) hi0_cap
        simp only [Nat.zero_add] at hstep_bd
        rcases hstep_bd with ⟨hw_lo, hw_hi, hw_cap⟩
        have h16b : 16 * bLo = 2 * (8 * bLo) := by omega_safe
        rw [h16b] at hw_lo hw_hi
        set winRes := buildCertifiedGaussSlice64CPS.runActiveWindow (rHi - 8 * bLo) (8 * bLo)
          mn ms (invPairs.drop (8 * bLo)) stepRes.mlo stepRes.slo stepRes.mhi stepRes.shi [] [] true
        obtain ⟨evVals, odVals, hev_eq, hod_eq, hev_len, hod_len, hev_bd, hod_bd, hend_bd⟩ :=
          runActiveWindow_sound m hm511 (rHi - 8 * bLo) (8 * bLo) _
            stepRes.mlo stepRes.slo stepRes.mhi stepRes.shi [] [] true
            rfl (by omega_safe) hw_lo hw_hi hw_cap hmid
        simp only [List.reverse_nil, List.nil_append] at hev_eq hod_eq
        change winRes.evOut = evVals at hev_eq
        change winRes.odOut = odVals at hod_eq
        rw [← hev_eq] at hev_len hev_bd
        rw [← hod_eq] at hod_len hod_bd
        obtain ⟨hev_pack_lt, hev_limbs, hev_limb_eq⟩ :=
          packSlotsTreeGauss_limbs (vals := winRes.evOut) (by omega_safe) (fun j hj => (hev_bd j (hev_len ▸ hj)).1)
        obtain ⟨hod_pack_lt, hod_limbs, hod_limb_eq⟩ :=
          packSlotsTreeGauss_limbs (vals := winRes.odOut) (by omega_safe) (fun j hj => (hod_bd j (hod_len ▸ hj)).1)
        set evPack := packSlotsTree 68 12 winRes.evOut
        set odPack := packSlotsTree 68 12 winRes.odOut
        have hvalid_m : gaussRowValid m (8 * bLo, evPack) (8 * bLo, odPack) := by
          have hpow_le : (2 ^ 68) ^ (rHi - 8 * bLo) ≤ (2 ^ 68) ^ (1472 - 8 * bLo) :=
            Nat.pow_le_pow_right (by positivity) (by omega_safe)
          have hα_nn : (0 : ℝ) ≤ (m : ℝ) / 8 := by positivity
          refine ⟨rfl, by omega_safe, hev_limbs, hod_limbs,
            lt_of_lt_of_le (hev_len ▸ hev_pack_lt) hpow_le,
            lt_of_lt_of_le (hod_len ▸ hod_pack_lt) hpow_le, ?_, ?_⟩
          · intro r hr
            unfold lookupGaussRowPacked; dsimp only
            by_cases hlt_lo : r < 8 * bLo
            · rw [if_pos hlt_lo, Nat.cast_zero, zero_div, zero_sub, abs_neg,
                abs_of_nonneg (hermiteGaussMode_nonneg_of_nonneg hα_nn _)]
              have hb_ne : (bLo == 0) = false := by
                apply Bool.eq_false_iff.mpr; intro hc
                have := beq_iff_eq.mp hc; omega_safe
              rw [hb_ne] at hleft_tail
              simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hleft_tail
              have hmono := hermiteGaussMode_mono_left (m := m) (K := 16 * bLo)
                (by have := hleft_tail.1; omega_safe) (2 * r) (by omega_safe)
              rw [h16b] at hmono
              have hhi1 : hermiteGaussMode ((m : ℝ) / 8) (2 * (8 * bLo)) ≤ 1 / (2 : ℝ) ^ 64 := by
                refine hw_hi.trans ((le_toScaleHi _ _ hw_cap).trans ?_)
                exact div_le_div_of_nonneg_right (by exact_mod_cast hleft_tail.2) (by positivity)
              linarith [show (1 : ℝ) / (2 : ℝ) ^ 64 ≤ 65535 / (2 : ℝ) ^ 64 by norm_num]
            · rw [if_neg hlt_lo, hev_limb_eq, hev_len]
              by_cases hlt_hi : r - 8 * bLo < rHi - 8 * bLo
              · rw [if_pos hlt_hi]
                have h2 := (hev_bd (r - 8 * bLo) hlt_hi).2
                have hadd : 8 * bLo + (r - 8 * bLo) = r := by omega_safe
                rwa [hadd] at h2
              · rw [if_neg hlt_hi, Nat.cast_zero, zero_div, zero_sub, abs_neg,
                  abs_of_nonneg (hermiteGaussMode_nonneg_of_nonneg hα_nn _)]
                have hrHi_lt : rHi < 1472 := by omega_safe
                have hr_ne : (rHi == 1472) = false := by
                  apply Bool.eq_false_iff.mpr; intro hc
                  have := beq_iff_eq.mp hc; omega_safe
                rw [hr_ne] at hright
                simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hright
                obtain ⟨hend_ge, hend_cap⟩ := hend_bd (by omega_safe) (by omega_safe)
                have hadd_hi : 8 * bLo + (rHi - 8 * bLo) = rHi := by omega_safe
                rw [hadd_hi] at hend_ge
                have hanti := hermiteGaussMode_antitone_right (K := 2 * rHi) hright.1 (2 * (r - rHi))
                have h2r : 2 * rHi + 2 * (r - rHi) = 2 * r := by omega_safe
                rw [h2r] at hanti
                have hhi1 : hermiteGaussMode ((m : ℝ) / 8) (2 * rHi) ≤ 1 / (2 : ℝ) ^ 64 := by
                  refine hend_ge.trans ((le_toScaleHi _ _ hend_cap).trans ?_)
                  exact div_le_div_of_nonneg_right (by exact_mod_cast hright.2) (by positivity)
                linarith [show (1 : ℝ) / (2 : ℝ) ^ 64 ≤ 65535 / (2 : ℝ) ^ 64 by norm_num]
          · intro r hr
            unfold lookupGaussRowPacked; dsimp only
            by_cases hlt_lo : r < 8 * bLo
            · rw [if_pos hlt_lo, Nat.cast_zero, zero_div, zero_sub, abs_neg,
                abs_of_nonneg (hermiteGaussMode_nonneg_of_nonneg hα_nn _)]
              have hb_ne : (bLo == 0) = false := by
                apply Bool.eq_false_iff.mpr; intro hc
                have := beq_iff_eq.mp hc; omega_safe
              rw [hb_ne] at hleft_tail
              simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hleft_tail
              have hmono := hermiteGaussMode_mono_left (m := m) (K := 16 * bLo)
                (by have := hleft_tail.1; omega_safe) (2 * r + 1) (by omega_safe)
              rw [h16b] at hmono
              have hhi1 : hermiteGaussMode ((m : ℝ) / 8) (2 * (8 * bLo)) ≤ 1 / (2 : ℝ) ^ 64 := by
                refine hw_hi.trans ((le_toScaleHi _ _ hw_cap).trans ?_)
                exact div_le_div_of_nonneg_right (by exact_mod_cast hleft_tail.2) (by positivity)
              linarith [show (1 : ℝ) / (2 : ℝ) ^ 64 ≤ 65535 / (2 : ℝ) ^ 64 by norm_num]
            · rw [if_neg hlt_lo, hod_limb_eq, hod_len]
              by_cases hlt_hi : r - 8 * bLo < rHi - 8 * bLo
              · rw [if_pos hlt_hi]
                have h2 := (hod_bd (r - 8 * bLo) hlt_hi).2
                have hadd : 8 * bLo + (r - 8 * bLo) = r := by omega_safe
                rwa [hadd] at h2
              · rw [if_neg hlt_hi, Nat.cast_zero, zero_div, zero_sub, abs_neg,
                  abs_of_nonneg (hermiteGaussMode_nonneg_of_nonneg hα_nn _)]
                have hrHi_lt : rHi < 1472 := by omega_safe
                have hr_ne : (rHi == 1472) = false := by
                  apply Bool.eq_false_iff.mpr; intro hc
                  have := beq_iff_eq.mp hc; omega_safe
                rw [hr_ne] at hright
                simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hright
                obtain ⟨hend_ge, hend_cap⟩ := hend_bd (by omega_safe) (by omega_safe)
                have hadd_hi : 8 * bLo + (rHi - 8 * bLo) = rHi := by omega_safe
                rw [hadd_hi] at hend_ge
                have hanti := hermiteGaussMode_antitone_right (K := 2 * rHi) hright.1
                  (2 * (r - rHi) + 1)
                have h2r : 2 * rHi + (2 * (r - rHi) + 1) = 2 * r + 1 := by omega_safe
                rw [h2r] at hanti
                have hhi1 : hermiteGaussMode ((m : ℝ) / 8) (2 * rHi) ≤ 1 / (2 : ℝ) ^ 64 := by
                  refine hend_ge.trans ((le_toScaleHi _ _ hend_cap).trans ?_)
                  exact div_le_div_of_nonneg_right (by exact_mod_cast hright.2) (by positivity)
                linarith [show (1 : ℝ) / (2 : ℝ) ^ 64 ≤ 65535 / (2 : ℝ) ^ 64 by norm_num]
        -- Invoke IH on `rest`
        have hprev_next : ∀ i < ((8 * bLo, evPack) :: evR).length,
            gaussRowValid (mStart + i) (((8 * bLo, evPack) :: evR).reverse.getD i (0, 0))
              (((8 * bLo, odPack) :: odR).reverse.getD i (0, 0)) := by
          intro i hi
          simp only [List.length_cons, List.reverse_cons] at hi ⊢
          by_cases hlt : i < evR.length
          · have hlt_e : i < evR.reverse.length := by simpa using hlt
            have hlt_o : i < odR.reverse.length := by simpa [← hlen_eo] using hlt
            simp only [List.getD, List.getElem?_append_left hlt_e, List.getElem?_append_left hlt_o]
            exact hprev i hlt
          · have hi_eq : i = evR.length := by omega_safe
            subst hi_eq
            have he_len : evR.reverse.length = evR.length := List.length_reverse
            have ho_len : odR.reverse.length = evR.length := by simp [hlen_eo]
            simp only [List.getD, List.getElem?_append_right (le_of_eq he_len),
              List.getElem?_append_right (le_of_eq ho_len), he_len, ho_len, Nat.sub_self,
              List.getElem?_cons_zero, Option.getD_some, ← hm_eq]
            exact hvalid_m
        have hsub := ih (m + 1) _ ((8 * bLo, evPack) :: evR) ((8 * bLo, odPack) :: odR)
          (by simp [hm_eq]; omega_safe) (by simp at hm_end ⊢; omega_safe) (by simp [hlen_eo]) hprev_next h
        simp only [List.length_cons] at hsub ⊢
        have hlen1 : evR.length + 1 + rest.length = evR.length + (rest.length + 1) := by omega_safe
        have hlen2 : odR.length + 1 + rest.length = odR.length + (rest.length + 1) := by omega_safe
        rw [hlen1, hlen2] at hsub
        exact hsub
  have hres := hwalk slice mStart (slice.length == count) [] []
    (by simp) (by rw [hslice_len]; exact hm_end) rfl (fun _ h => by simp at h) hok
  simpa [hslice_len] using hres

private lemma stitch_gauss_slice {eL oL : List (ℕ × ℕ)} {mBase off cnt : ℕ}
    (hprev : ∀ i < off, gaussRowValid (mBase + i) (eL.getD i (0, 0)) (oL.getD i (0, 0)))
    (hcur : ((eL.drop off).take cnt).length = cnt ∧
            ((oL.drop off).take cnt).length = cnt ∧
            ∀ j < cnt, gaussRowValid (mBase + off + j)
              (((eL.drop off).take cnt).getD j (0, 0))
              (((oL.drop off).take cnt).getD j (0, 0)))
    (hcnt : 0 < cnt := by decide) :
    off + cnt ≤ eL.length ∧ off + cnt ≤ oL.length ∧
    ∀ i < off + cnt, gaussRowValid (mBase + i) (eL.getD i (0, 0)) (oL.getD i (0, 0)) := by
  rcases hcur with ⟨hle_t, hlo_t, hbd⟩
  have he_le : off + cnt ≤ eL.length := by
    rw [List.length_take, List.length_drop] at hle_t; omega_safe
  have ho_le : off + cnt ≤ oL.length := by
    rw [List.length_take, List.length_drop] at hlo_t; omega_safe
  refine ⟨he_le, ho_le, fun i hi => ?_⟩
  by_cases hlt : i < off
  · exact hprev i hlt
  · have hj : i - off < cnt := by omega_safe
    have h1 := hbd (i - off) hj
    have hadd : mBase + off + (i - off) = mBase + i := by omega_safe
    rw [hadd] at h1
    have hge_e : ((eL.drop off).take cnt).getD (i - off) (0, 0) = eL.getD i (0, 0) := by
      simp only [List.getD, List.getElem?_take_of_lt hj, List.getElem?_drop,
        show off + (i - off) = i by omega_safe]
    have hge_o : ((oL.drop off).take cnt).getD (i - off) (0, 0) = oL.getD i (0, 0) := by
      simp only [List.getD, List.getElem?_take_of_lt hj, List.getElem?_drop,
        show off + (i - off) = i by omega_safe]
    rwa [hge_e, hge_o] at h1

lemma innerGaussSubharmonic_certified :
    128 ≤ innerGaussEvenSubharmonic68.length ∧
    128 ≤ innerGaussOddSubharmonic68.length ∧
    ∀ i < 128, gaussRowValid (1 + i)
      (innerGaussEvenSubharmonic68.getD i (0, 0))
      (innerGaussOddSubharmonic68.getD i (0, 0)) := by
  have s0 : ∀ i < 0, gaussRowValid (1 + i)
      (innerGaussEvenSubharmonic68.getD i (0, 0))
      (innerGaussOddSubharmonic68.getD i (0, 0)) := fun _ h => by omega_safe
  have s1 := stitch_gauss_slice (off := 0) (cnt := 32) s0
    (by simpa using buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussSubharmonicLowest_ok)
  have s2 := stitch_gauss_slice (off := 32) (cnt := 32) s1.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussSubharmonicLowerBase_ok)
  have s3 := stitch_gauss_slice (off := 64) (cnt := 32) s2.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussSubharmonicMidBase_ok)
  exact stitch_gauss_slice (off := 96) (cnt := 32) s3.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussSubharmonicUpperBase_ok)

lemma innerGaussLowerCarrier_certified :
    128 ≤ innerGaussEvenLowerCarrier68.length ∧
    128 ≤ innerGaussOddLowerCarrier68.length ∧
    ∀ i < 128, gaussRowValid (129 + i)
      (innerGaussEvenLowerCarrier68.getD i (0, 0))
      (innerGaussOddLowerCarrier68.getD i (0, 0)) := by
  have s0 : ∀ i < 0, gaussRowValid (129 + i)
      (innerGaussEvenLowerCarrier68.getD i (0, 0))
      (innerGaussOddLowerCarrier68.getD i (0, 0)) := fun _ h => by omega_safe
  have s1 := stitch_gauss_slice (off := 0) (cnt := 31) s0
    (by simpa using buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussLowerCarrierLowest_ok)
  have s2 := stitch_gauss_slice (off := 31) (cnt := 23) s1.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussLowerCarrierLowerBase_ok)
  have s3 := stitch_gauss_slice (off := 54) (cnt := 18) s2.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussLowerCarrierMidBase_ok)
  have s4 := stitch_gauss_slice (off := 72) (cnt := 16) s3.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussLowerCarrierUpperBase_ok)
  have s5 := stitch_gauss_slice (off := 88) (cnt := 14) s4.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussLowerCarrierSubLow_ok)
  have s6 := stitch_gauss_slice (off := 102) (cnt := 12) s5.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussLowerCarrierLow_ok)
  have s7 := stitch_gauss_slice (off := 114) (cnt := 11) s6.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussLowerCarrierUpperLow_ok)
  exact stitch_gauss_slice (off := 125) (cnt := 3) s7.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussLowerCarrierPreCentral_ok)

lemma innerGaussMidCarrier_certified :
    128 ≤ innerGaussEvenMidCarrier68.length ∧
    128 ≤ innerGaussOddMidCarrier68.length ∧
    ∀ i < 128, gaussRowValid (257 + i)
      (innerGaussEvenMidCarrier68.getD i (0, 0))
      (innerGaussOddMidCarrier68.getD i (0, 0)) := by
  have s0 : ∀ i < 0, gaussRowValid (257 + i)
      (innerGaussEvenMidCarrier68.getD i (0, 0))
      (innerGaussOddMidCarrier68.getD i (0, 0)) := fun _ h => by omega_safe
  have s1 := stitch_gauss_slice (off := 0) (cnt := 10) s0
    (by simpa using buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussMidCarrierLowest_ok)
  have s2 := stitch_gauss_slice (off := 10) (cnt := 10) s1.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussMidCarrierLowerBase_ok)
  have s3 := stitch_gauss_slice (off := 20) (cnt := 9) s2.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussMidCarrierMidBase_ok)
  have s4 := stitch_gauss_slice (off := 29) (cnt := 8) s3.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussMidCarrierUpperBase_ok)
  have s5 := stitch_gauss_slice (off := 37) (cnt := 8) s4.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussMidCarrierSubLow_ok)
  have s6 := stitch_gauss_slice (off := 45) (cnt := 8) s5.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussMidCarrierLow_ok)
  have s7 := stitch_gauss_slice (off := 53) (cnt := 7) s6.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussMidCarrierUpperLow_ok)
  have s8 := stitch_gauss_slice (off := 60) (cnt := 7) s7.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussMidCarrierPreCentral_ok)
  have s9 := stitch_gauss_slice (off := 67) (cnt := 7) s8.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussMidCarrierCentral_ok)
  have s10 := stitch_gauss_slice (off := 74) (cnt := 6) s9.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussMidCarrierPostCentral_ok)
  have s11 := stitch_gauss_slice (off := 80) (cnt := 6) s10.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussMidCarrierLowerMid_ok)
  have s12 := stitch_gauss_slice (off := 86) (cnt := 6) s11.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussMidCarrierMid_ok)
  have s13 := stitch_gauss_slice (off := 92) (cnt := 6) s12.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussMidCarrierUpperMid_ok)
  have s14 := stitch_gauss_slice (off := 98) (cnt := 6) s13.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussMidCarrierLowerHigh_ok)
  have s15 := stitch_gauss_slice (off := 104) (cnt := 5) s14.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussMidCarrierMidHigh_ok)
  have s16 := stitch_gauss_slice (off := 109) (cnt := 5) s15.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussMidCarrierUpperHigh_ok)
  have s17 := stitch_gauss_slice (off := 114) (cnt := 5) s16.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussMidCarrierNearTop_ok)
  have s18 := stitch_gauss_slice (off := 119) (cnt := 5) s17.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussMidCarrierSubTop_ok)
  exact stitch_gauss_slice (off := 124) (cnt := 4) s18.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussMidCarrierTop_ok)

lemma innerGaussUpperCarrier_certified :
    127 ≤ innerGaussEvenUpperCarrier68.length ∧
    127 ≤ innerGaussOddUpperCarrier68.length ∧
    ∀ i < 127, gaussRowValid (385 + i)
      (innerGaussEvenUpperCarrier68.getD i (0, 0))
      (innerGaussOddUpperCarrier68.getD i (0, 0)) := by
  have s0 : ∀ i < 0, gaussRowValid (385 + i)
      (innerGaussEvenUpperCarrier68.getD i (0, 0))
      (innerGaussOddUpperCarrier68.getD i (0, 0)) := fun _ h => by omega_safe
  have s1 := stitch_gauss_slice (off := 0) (cnt := 5) s0
    (by simpa using buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussUpperCarrierLowest_ok)
  have s2 := stitch_gauss_slice (off := 5) (cnt := 5) s1.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussUpperCarrierLowerBase_ok)
  have s3 := stitch_gauss_slice (off := 10) (cnt := 5) s2.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussUpperCarrierMidBase_ok)
  have s4 := stitch_gauss_slice (off := 15) (cnt := 5) s3.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussUpperCarrierUpperBase_ok)
  have s5 := stitch_gauss_slice (off := 20) (cnt := 5) s4.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussUpperCarrierSubLow_ok)
  have s6 := stitch_gauss_slice (off := 25) (cnt := 5) s5.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussUpperCarrierLow_ok)
  have s7 := stitch_gauss_slice (off := 30) (cnt := 5) s6.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussUpperCarrierUpperLow_ok)
  have s8 := stitch_gauss_slice (off := 35) (cnt := 4) s7.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussUpperCarrierPreCentral_ok)
  have s9 := stitch_gauss_slice (off := 39) (cnt := 4) s8.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussUpperCarrierCentral_ok)
  have s10 := stitch_gauss_slice (off := 43) (cnt := 4) s9.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussUpperCarrierPostCentral_ok)
  have s11 := stitch_gauss_slice (off := 47) (cnt := 4) s10.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussUpperCarrierLowerMid_ok)
  have s12 := stitch_gauss_slice (off := 51) (cnt := 4) s11.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussUpperCarrierMid_ok)
  have s13 := stitch_gauss_slice (off := 55) (cnt := 4) s12.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussUpperCarrierUpperMid_ok)
  have s14 := stitch_gauss_slice (off := 59) (cnt := 4) s13.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussUpperCarrierLowerHigh_ok)
  have s15 := stitch_gauss_slice (off := 63) (cnt := 4) s14.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussUpperCarrierMidHigh_ok)
  have s16 := stitch_gauss_slice (off := 67) (cnt := 4) s15.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussUpperCarrierUpperHigh_ok)
  have s17 := stitch_gauss_slice (off := 71) (cnt := 4) s16.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussUpperCarrierNearTop_ok)
  have s18 := stitch_gauss_slice (off := 75) (cnt := 4) s17.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussUpperCarrierSubTop_ok)
  have s19 := stitch_gauss_slice (off := 79) (cnt := 4) s18.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussUpperCarrierTop_ok)
  have s20 := stitch_gauss_slice (off := 83) (cnt := 4) s19.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussUpperCarrierApex_ok)
  have s21 := stitch_gauss_slice (off := 87) (cnt := 4) s20.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussUpperCarrierCrown_ok)
  have s22 := stitch_gauss_slice (off := 91) (cnt := 4) s21.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussUpperCarrierZenith_ok)
  have s23 := stitch_gauss_slice (off := 95) (cnt := 4) s22.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussUpperCarrierCrest_ok)
  have s24 := stitch_gauss_slice (off := 99) (cnt := 4) s23.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussUpperCarrierPeak_ok)
  have s25 := stitch_gauss_slice (off := 103) (cnt := 4) s24.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussUpperCarrierAlpha_ok)
  have s26 := stitch_gauss_slice (off := 107) (cnt := 4) s25.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussUpperCarrierBeta_ok)
  have s27 := stitch_gauss_slice (off := 111) (cnt := 4) s26.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussUpperCarrierGamma_ok)
  have s28 := stitch_gauss_slice (off := 115) (cnt := 4) s27.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussUpperCarrierDelta_ok)
  have s29 := stitch_gauss_slice (off := 119) (cnt := 4) s28.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussUpperCarrierEpsilon_ok)
  exact stitch_gauss_slice (off := 123) (cnt := 4) s29.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussUpperCarrierZeta_ok)

lemma nat_div_mod_eq_mod_mul_div (a b c : ℕ) : (a / b) % c = (a % (b * c)) / b := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  · rcases Nat.eq_zero_or_pos c with rfl | hc
    · simp
    · have hdiv := (Nat.div_add_mod a (b * c)).symm
      have hrew : b * c * (a / (b * c)) + a % (b * c) =
          a % (b * c) + b * (c * (a / (b * c))) := by ring
      have ha_div : a / b = (a % (b * c)) / b + c * (a / (b * c)) := by
        conv_lhs => rw [hdiv, hrew]
        exact Nat.add_mul_div_left _ _ hb
      rw [ha_div, Nat.add_mul_mod_self_left]
      have hlt : (a % (b * c)) / b < c := by
        rw [Nat.div_lt_iff_lt_mul hb, mul_comm c b]
        exact Nat.mod_lt a (Nat.mul_pos hb hc)
      exact Nat.mod_eq_of_lt hlt



end

end TruthMines.RealGrothendieckConstant
