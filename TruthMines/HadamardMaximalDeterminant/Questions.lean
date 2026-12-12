import TruthMines.Frontier
import TruthMines.HadamardMaximalDeterminant.MultiplierOrbits
import TruthMines.HadamardMaximalDeterminant.PafObstructions
import TruthMines.HadamardMaximalDeterminant.WitnessOrderOneHundredTwentyThree
import TruthMines.HadamardMaximalDeterminant.WitnessOrderOneHundredThirtyFive
import TruthMines.HadamardMaximalDeterminant.WitnessOrderOneHundredThirtyNine
import TruthMines.HadamardMaximalDeterminant.WitnessOrderOneHundredFortyThree

/-!
# Named Frontier Questions for the Hadamard Maximal Determinant Problem (`n ≡ 3 mod 4`)

The order-123 witness in `MultiplierOrbits` settles the four-fifths question below.
That module certifies exact determinants at thirteen orders, including improved
bounds at orders 123, 135, 139 and 143. The earlier interval bounds and the
length-67 Paley construction remain available under their original names.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.HadamardMaximalDeterminant

/-! ## Supporting Summary Theorems (Orders `123`, `143`, and Paley Length `67`) -/

/-- Pure-kernel certified Ehlich-admissible (`±2`-PAF) length-`61` bordered bicirculant at order `123`
exceeding `0.691432 · Ehlich(123)`. -/
theorem ehlichAdmissibleBicirculant_oneHundredTwentyThree_summary :
    HadamardMaxDetLowerBound 123 recordBoundOneHundredTwentyThree ∧
    (∃ a b : Fin 61 → ℤ,
      (∀ j, a j = 1 ∨ a j = -1) ∧ (∀ j, b j = 1 ∨ b j = -1) ∧ EhlichAdmissible a b) ∧
    691432 ^ 2 * ehlichSquaredNumerator 123 <
      1000000 ^ 2 * ehlichSquaredDenominator * recordBoundOneHundredTwentyThree ^ 2 :=
  ⟨hadamardMaxDetLowerBound_oneHundredTwentyThree,
   ⟨signVecOfBools 61 aBoolsOneHundredTwentyThree,
    signVecOfBools 61 bBoolsOneHundredTwentyThree,
    signVecOfBools_isSign 61 aBoolsOneHundredTwentyThree,
    signVecOfBools_isSign 61 bBoolsOneHundredTwentyThree,
    ehlichAdmissible_oneHundredTwentyThree⟩,
   ehlichRatioLowerBound_oneHundredTwentyThree⟩

/-- Supporting bordered-bicirculant summary at order `143` (`> 0.517802 · Ehlich(143)`). -/
theorem borderedBicirculant_oneHundredFortyThree_summary :
    HadamardMaxDetLowerBound 143 certifiedBoundOneHundredFortyThree ∧
    517802 ^ 2 * ehlichSquaredNumerator 143 <
      1000000 ^ 2 * ehlichSquaredDenominator * certifiedBoundOneHundredFortyThree ^ 2 ∧
    (144 ^ 71 < certifiedBoundOneHundredFortyThree ∧
      16 * 140 ^ 143 < 27 * certifiedBoundOneHundredFortyThree ^ 2) :=
  ⟨hadamardMaxDetLowerBound_oneHundredFortyThree,
   ehlichRatioLowerBound_oneHundredFortyThree,
   strictlyBeatsPriorGeneralBounds_oneHundredFortyThree⟩

/-- Existence of an `EhlichAdmissible` `{±1}` pair of length `67`, witnessed by the quadratic
character modulo `67` (`a = b = χ_67` with value `+1` at `0`, yielding `pafSum a b s = -2` at all
nonzero shifts). -/
theorem ehlichAdmissiblePairLengthSixtySeven_paley :
    ∃ a b : Fin 67 → ℤ,
      (∀ j, a j = 1 ∨ a j = -1) ∧ (∀ j, b j = 1 ∨ b j = -1) ∧ EhlichAdmissible a b :=
  ⟨signVecOfBools 67 paleyBoolsSixtySeven,
   signVecOfBools 67 paleyBoolsSixtySeven,
   signVecOfBools_isSign 67 paleyBoolsSixtySeven,
   signVecOfBools_isSign 67 paleyBoolsSixtySeven,
   ehlichAdmissible_paleySixtySeven⟩

/-! ## Earlier Lower Bounds -/

/-- **Order-`135` Hadamard Maximal Determinant Record:**
There exists a `135 × 135` sign matrix with `|det M| ≥ recordBoundOneHundredThirtyFive >
0.526327 · Ehlich(135)`, strictly exceeding both the `136`-Hadamard minor bound `136 ^ 67` and
the `132`-Hadamard augmentation envelope `(4 / √27) · 132 ^ (135 / 2)`. -/
@[open_question, search_keys "Hadamard maximal determinant problem" "order 135" "Ehlich bound" "bordered bicirculant" "2104.06756" "2608.22518"]
def HadamardMaxDetRecordOrderOneHundredThirtyFive : Prop :=
  HadamardMaxDetLowerBound 135 recordBoundOneHundredThirtyFive ∧
  526327 ^ 2 * ehlichSquaredNumerator 135 <
    1000000 ^ 2 * ehlichSquaredDenominator * recordBoundOneHundredThirtyFive ^ 2 ∧
  (136 ^ 67 < recordBoundOneHundredThirtyFive ∧
    16 * 132 ^ 135 < 27 * recordBoundOneHundredThirtyFive ^ 2)

/-- Unconditional pure-kernel proof of `HadamardMaxDetRecordOrderOneHundredThirtyFive`. -/
theorem hadamardMaxDetRecordOrderOneHundredThirtyFive_proved :
    HadamardMaxDetRecordOrderOneHundredThirtyFive :=
  ⟨hadamardMaxDetLowerBound_oneHundredThirtyFive,
   ehlichRatioLowerBound_oneHundredThirtyFive,
   strictlyBeatsPriorGeneralBounds_oneHundredThirtyFive⟩

/-- **Order-`139` Hadamard Maximal Determinant Record:**
There exists a `139 × 139` sign matrix with `|det M| ≥ recordBoundOneHundredThirtyNine >
0.556077 · Ehlich(139)`, strictly exceeding the Đoković–Kotsireas `(69, 31, 27, 24)` SDS +
Browne–Egan–Hegarty–Ó Catháin Proposition 30 (`M_2`, `r = -15`) bound `2344 · 136 ^ 68`
(`≈ 0.477008 · Ehlich(139)`), the `140`-Hadamard minor bound `140 ^ 69`, and the `136`-Hadamard
augmentation envelope `(4 / √27) · 136 ^ (139 / 2)`. -/
@[open_question, search_keys "Hadamard maximal determinant problem" "order 139" "Ehlich bound" "bordered bicirculant" "1408.6116" "2104.06756" "2608.22518"]
def HadamardMaxDetRecordOrderOneHundredThirtyNine : Prop :=
  HadamardMaxDetLowerBound 139 recordBoundOneHundredThirtyNine ∧
  556077 ^ 2 * ehlichSquaredNumerator 139 <
    1000000 ^ 2 * ehlichSquaredDenominator * recordBoundOneHundredThirtyNine ^ 2 ∧
  2344 * 136 ^ 68 < recordBoundOneHundredThirtyNine ∧
  (140 ^ 69 < recordBoundOneHundredThirtyNine ∧
    16 * 136 ^ 139 < 27 * recordBoundOneHundredThirtyNine ^ 2)

/-- Unconditional pure-kernel proof of `HadamardMaxDetRecordOrderOneHundredThirtyNine`. -/
theorem hadamardMaxDetRecordOrderOneHundredThirtyNine_proved :
    HadamardMaxDetRecordOrderOneHundredThirtyNine :=
  ⟨hadamardMaxDetLowerBound_oneHundredThirtyNine,
   ehlichRatioLowerBound_oneHundredThirtyNine,
   strictlyBeatsDjokovicKotsireasBound_oneHundredThirtyNine,
   strictlyBeatsPriorGeneralBounds_oneHundredThirtyNine⟩

/-! ## Four Fifths of the Ehlich Bound -/

/-- **Four-Fifths Ehlich Ratio Question at Order `123`:**
Does there exist a `123 × 123` `{±1}` matrix `M` satisfying `|det M| ≥ (4 / 5) · Ehlich(123)`
(i.e. `16 · Ehlich(123)^2 ≤ 25 · |det M|^2`), exceeding the `~0.691–0.694 · Ehlich(123)`
bordered-bicirculant regime? -/
@[open_question, search_keys "Hadamard maximal determinant problem" "order 123" "Ehlich upper bound" "0.8 Ehlich"]
def HadamardMaxDetOrderOneHundredTwentyThreeFourFifthsEhlich : Prop :=
  ∃ M : Matrix (Fin 123) (Fin 123) ℤ,
    IsSignMatrix M ∧
    16 * ehlichSquaredNumerator 123 ≤ 25 * ehlichSquaredDenominator * M.det.natAbs ^ 2

/-- The order-123 multiplier construction attains more than four fifths of E(123). -/
theorem hadamardMaxDetOrderOneHundredTwentyThreeFourFifthsEhlich_proved :
    HadamardMaxDetOrderOneHundredTwentyThreeFourFifthsEhlich := by
  refine ⟨order123.matrix, order123.isSign, ?_⟩
  have h := ehlichRatio_of_check (n := 123) (ratioNum := 4) (ratioDen := 5)
    (bound := order123.determinant) rfl rfl
  exact h.le.trans_eq (congrArg (fun d => 25 * ehlichSquaredDenominator * d ^ 2)
    order123_certified.1.symm)

/-! ## Comparison with previous constructions -/

/-- The new determinant exceeds Anottra's published value (Zenodo 23453414) by over 15%. -/
theorem order123_beats_anottra :
    115 * 160486245645539829645427212635710315908626709983623994571106810747482570425015123391583910308213334043926437203336382166761209856 <
      100 * order123.matrix.det.natAbs := by
  refine lt_of_lt_of_eq ?_ (congrArg (100 * ·) order123_certified.1.symm)
  decide +kernel

/-- At order 131 the positive nonzero lags are precisely the nonzero multiples
of five, and the determinant admits a short factorization. -/
theorem order131_factorization :
    order131.matrix.det.natAbs = 960 * 180 ^ 4 * 128 ^ 60 := by
  exact order131_certified.1.trans (by rfl)

/-- Improvement by over 50% on the previous certified order-135 bound. -/
theorem order135_beats_interval_bound :
    3 * recordBoundOneHundredThirtyFive < 2 * order135.matrix.det.natAbs := by
  refine lt_of_lt_of_eq ?_ (congrArg (2 * ·) order135_certified.1.symm)
  decide +kernel

/-- Improvement by over 25% on the previous certified order-139 bound. -/
theorem order139_beats_interval_bound :
    5 * recordBoundOneHundredThirtyNine < 4 * order139.matrix.det.natAbs := by
  refine lt_of_lt_of_eq ?_ (congrArg (4 * ·) order139_certified.1.symm)
  decide +kernel

/-- Compare with Browne, Egan, Hegarty and Ó Catháin, Proposition 28,
at q = 31, 35, 39. All three improvements exceed 7%. -/
theorem beat_skew_hadamard_bounds :
    107 * (4 * 124 ^ 48 * 140 ^ 15) < 100 * order127.matrix.det.natAbs ∧
    107 * (4 * 140 ^ 54 * 156 ^ 17) < 100 * order143.matrix.det.natAbs ∧
    107 * (4 * 156 ^ 60 * 172 ^ 19) < 100 * order159.matrix.det.natAbs := by
  refine ⟨lt_of_lt_of_eq ?_ (congrArg (100 * ·) order127_certified.1.symm),
    lt_of_lt_of_eq ?_ (congrArg (100 * ·) order143_certified.1.symm),
    lt_of_lt_of_eq ?_ (congrArg (100 * ·) order159_certified.1.symm)⟩ <;> decide +kernel

end TruthMines.HadamardMaximalDeterminant
