import TruthMines.RealGrothendieckConstant.MixtureBudgetTransfer
import TruthMines.RealGrothendieckConstant.PeriodicKernelTailBounds
import TruthMines.RealGrothendieckConstant.InnerWaveHermiteCertificate
import TruthMines.RealGrothendieckConstant.HeadContractionSoundness

/-!
# Certificate-Reduced Strict Upper Bounds on the Real Grothendieck Constant

Combines the 5-stream doubly-periodic Gaussian rounding kernel
`(doublyPeriodicShift, pengPreprocessorPoly)`, the unnormalized odd-parity `ℓ²`-to-`ℓ¹` head
perturbation theorem (`sum_range_succ_abs_multiGaussianPolyCoeff_sub_le_odd_unnormalized`),
the certified Hermite–Fourier table bound (`sum_sq_hermiteSignCoeff_sub_tableHermiteApprox_le`),
the single-band `(0, 633)` exact fixed-point polynomial head contraction reduction
(`cTableApprox_head_surplus_ge`, reducing to the closed finite integer certificate
`HeadContractionSurplusCertified` discharged by `certificates/real-grothendieck-constant`),
and the near-`1` fourth radial-angular derivative tail bound (`tail_pengPreprocessorPoly_2943`)
inside `realGrothendieckConstant_lt_of_mixtureBudgets` to prove:

* `realGrothendieckConstant_lt_1779685_div_1000000`:
  `HeadContractionSurplusCertified → realGrothendieckConstant < 1779685 / 1000000` (`= 1.779685`)
* `realGrothendieckConstant_lt_1779688_div_1000000`:
  `HeadContractionSurplusCertified → realGrothendieckConstant < 1779688 / 1000000` (`= 1.779688`)
* `realGrothendieckConstant_lt_henry`:
  `HeadContractionSurplusCertified → realGrothendieckConstant < 17796992 / 10000000`
  (`= 1.7796992`, Henry Dec 2026)
* `realGrothendieckConstant_lt_uyar`:
  `HeadContractionSurplusCertified → realGrothendieckConstant < 1779706143292 / 1000000000000`
  (`= 1.779706143292`, Uyar Dec 2026)
* `realGrothendieckConstant_lt_peng`:
  `HeadContractionSurplusCertified → realGrothendieckConstant < 44496791 / 25000000`
  (`= 1.77987164`, Peng Oct 2026)
-/

set_option maxRecDepth 200000

open scoped BigOperators Real

namespace TruthMines.RealGrothendieckConstant

attribute [local irreducible]
  hevFundamentalRows36 hevLowerCarrierRows36 hevCentralCarrierRows36
  hevUpperCarrierRows36 hevEvanescentRows36
  hodFundamentalRows36 hodLowerCarrierRows36 hodCentralCarrierRows36
  hodUpperCarrierRows36 hodEvanescentRows36
  allInnerEvenRows36 allInnerOddRows36
  uePackedRows36 uoPackedRows36 vePackedRows36 voPackedRows36
  tableHermiteApprox

/-- Certified `1..2944` `ℓ¹` head error budget `≤ 123 / 10^8 = 1.23 × 10⁻⁶` for
`(doublyPeriodicShift, pengPreprocessorPoly)` against `cTableApprox`. -/
theorem head_l1_error_pengPreprocessorPoly_2943 :
    (∑ k ∈ Finset.range 2944,
      |multiGaussianPolyCoeff doublyPeriodicShift pengPreprocessorPoly (k + 1) -
        cTableApprox (k + 1)|) ≤ 123 / 100000000 := by
  have hprop := sum_range_succ_abs_multiGaussianPolyCoeff_sub_le_odd_unnormalized
    measurable_doublyPeriodicShift doublyPeriodicShift_neg
    pengPreprocessorPoly_coeff_zero polyL1Norm_pengPreprocessorPoly_le_one
    2943 headOddIndexSet mem_headOddIndexSet tableHermiteApprox
    (by norm_num : (0 : ℝ) ≤ 39 / 100000000)
    sum_sq_hermiteSignCoeff_sub_tableHermiteApprox_le
  have hpi_lt : π < (31415927 / 10000000 : ℝ) := by linarith [Real.pi_lt_d20]
  have hnum : (π / 2) * (39 / 100000000 : ℝ) * (2 + 39 / 100000000) ≤ 123 / 100000000 := by
    nlinarith
  exact hprop.trans hnum

attribute [local irreducible] cTableApprox HeadContractionSurplusCertified

/-- **Upper Bound `K_G^ℝ < 1.779685`** (`1779685 / 1000000`), conditional solely on the
closed finite integer premise `HeadContractionSurplusCertified` discharged by
`certificates/real-grothendieck-constant`. -/
theorem realGrothendieckConstant_lt_1779685_div_1000000
    (hcert : HeadContractionSurplusCertified) :
    realGrothendieckConstant < 1779685 / 1000000 := by
  rcases multiGaussianPolyChannel_series doublyPeriodicShift
      measurable_doublyPeriodicShift doublyPeriodicShift_neg
      pengPolyDeg pengPolyCoeff odd_pengPolyDeg sum_abs_pengPolyCoeff_le_one
      pengPreprocessorPoly rfl with
    ⟨hreal, _, hc0, hsum, _, hseries⟩
  let w : Fin 1 → ℝ := fun _ => 1
  let H : Fin 1 → ℝ → ℝ := fun _ t =>
    (π / 2) * multiGaussianSignKernel doublyPeriodicShift (pengPreprocessorPoly.eval t) (-t)
  let c : Fin 1 → ℕ → ℝ := fun _ k =>
    multiGaussianPolyCoeff doublyPeriodicShift pengPreprocessorPoly k
  let cAppr : Fin 1 → ℕ → ℝ := fun _ k => cTableApprox k
  let hErr : Fin 1 → ℝ := fun _ => 123 / 100000000
  let tBd : Fin 1 → ℝ := fun _ => 40 / 10000000
  have hpi_hi : π < (314159265359 / 100000000000 : ℝ) := by linarith [Real.pi_lt_d20]
  refine realGrothendieckConstant_lt_of_mixtureBudgets
    w (fun _ => by norm_num) (by simp [w])
    H c cAppr 2943 hErr tBd
    (Γ₀ := (88262625 / 100000000 : ℝ))
    (piHi := (314159265359 / 100000000000 : ℝ))
    (B := (1779685 / 1000000 : ℝ))
    (fun _ => hreal)
    (fun _ => hsum)
    (fun _ => hc0)
    (fun _ t ht => hseries t ht)
    (fun _ => head_l1_error_pengPreprocessorPoly_2943)
    (fun _ => tail_pengPreprocessorPoly_2943)
    (by norm_num)
    ?_
    hpi_hi
    (by norm_num)
  simp only [Fin.sum_univ_one, w, cAppr, hErr, tBd, one_mul]
  have hsurp := cTableApprox_head_surplus_ge hcert
  linarith

/-- **Upper Bound `K_G^ℝ < 1.779688`** (`1779688 / 1000000`). -/
theorem realGrothendieckConstant_lt_1779688_div_1000000
    (hcert : HeadContractionSurplusCertified) :
    realGrothendieckConstant < 1779688 / 1000000 :=
  (realGrothendieckConstant_lt_1779685_div_1000000 hcert).trans (by norm_num)

/-- **Strict Improvement over Kias Henry's December 2026 Certificate (`1.7796992`)**. -/
theorem realGrothendieckConstant_lt_henry
    (hcert : HeadContractionSurplusCertified) :
    realGrothendieckConstant < 17796992 / 10000000 :=
  (realGrothendieckConstant_lt_1779685_div_1000000 hcert).trans (by norm_num)

/-- **Strict Improvement over Ali Uyar's December 2026 Certificate (`1.779706143292`)**. -/
theorem realGrothendieckConstant_lt_uyar
    (hcert : HeadContractionSurplusCertified) :
    realGrothendieckConstant < 1779706143292 / 1000000000000 :=
  (realGrothendieckConstant_lt_1779685_div_1000000 hcert).trans (by norm_num)

/-- **Strict Improvement over Bo Peng's October 2026 Bound (`44496791 / 25000000 = 1.77987164`)**. -/
theorem realGrothendieckConstant_lt_peng
    (hcert : HeadContractionSurplusCertified) :
    realGrothendieckConstant < 44496791 / 25000000 :=
  (realGrothendieckConstant_lt_1779685_div_1000000 hcert).trans (by norm_num)

end TruthMines.RealGrothendieckConstant
