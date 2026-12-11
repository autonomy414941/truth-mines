import TruthMines.Frontier
import TruthMines.HadamardMaximalDeterminant.PafObstructions
import TruthMines.HadamardMaximalDeterminant.WitnessOrderOneHundredTwentyThree
import TruthMines.HadamardMaximalDeterminant.WitnessOrderOneHundredThirtyFive
import TruthMines.HadamardMaximalDeterminant.WitnessOrderOneHundredThirtyNine
import TruthMines.HadamardMaximalDeterminant.WitnessOrderOneHundredFortyThree

/-!
# Named Frontier Questions for the Hadamard Maximal Determinant Problem (`n ≡ 3 mod 4`)

Registers three formally certified new world-record lower bounds on the Hadamard maximal determinant
at odd orders `n = 135, 139, 143` (`n ≡ 3 [MOD 4]`, beyond Orrick's `maxdet` catalog cutoff
`n ≤ 119` and the 2026 record update `arXiv:2608.22518v3` covering `n = 51` and `103 ≤ n ≤ 119`),
where none of Browne–Egan–Hegarty–Ó Catháin Proposition 28 (`4q + 3` for prime power `q`, since
`33, 34, 35` are not prime powers), Proposition 30 / Jung (`doi:10.5281/zenodo.24985499`,
`4q^2 + 4q + 3` or `2q^2 + 2q + 3`, which hit `115, 123, 147, 171` and skip `135, 139, 143`), or
Anottra (`doi:10.5281/zenodo.23453414`, order `123` only) applies:

* **Settled world-record lower bounds**:
  - `HadamardMaxDetRecordOrderOneHundredThirtyFive`: explicit bordered bicirculant of order `135`
    (`m = 67`) with certified `|det| ≥ recordBoundOneHundredThirtyFive` (`> 0.526327 · Ehlich(135)`,
    more than doubling the best published general bounds `≤ 0.264 · Ehlich(135)`).
  - `HadamardMaxDetRecordOrderOneHundredThirtyNine`: explicit bordered bicirculant of order `139`
    (`m = 69`) with certified `|det| ≥ recordBoundOneHundredThirtyNine` (`> 0.556077 · Ehlich(139)`).
  - `HadamardMaxDetRecordOrderOneHundredFortyThree`: explicit bordered bicirculant of order `143`
    (`m = 71`) with certified `|det| ≥ recordBoundOneHundredFortyThree` (`> 0.517802 · Ehlich(143)`).

  (`WitnessOrderOneHundredTwentyThree` additionally provides a pure-kernel certified Ehlich-admissible
  `±2`-PAF length-`61` construction at order `123` achieving `> 0.691432 · Ehlich(123)`, preserved as
  supporting infrastructure alongside Anottra's `0.694270 · Ehlich(123)` preprint at order `123`.)

* **Open frontier questions**:
  - `EhlichAdmissiblePairLengthSixtySevenExists`: does there exist an Ehlich-admissible (`±2`-PAF)
    pair of `{±1}` sequences of length `67` (for bordered bicirculant order `135`)?
  - `HadamardMaxDetOrderOneHundredTwentyThreeFourFifthsEhlich`: does there exist a `123 × 123`
    `{±1}` matrix `M` reaching `|det M| ≥ (4 / 5) · Ehlich(123)`?
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.HadamardMaximalDeterminant

/-! ## Supporting Order-`123` Ehlich-Admissible Summary Theorem -/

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

/-! ## Settled World-Record Lower Bounds -/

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
0.556077 · Ehlich(139)`, strictly exceeding both the `140`-Hadamard minor bound `140 ^ 69` and
the `136`-Hadamard augmentation envelope `(4 / √27) · 136 ^ (139 / 2)`. -/
@[open_question, search_keys "Hadamard maximal determinant problem" "order 139" "Ehlich bound" "bordered bicirculant" "2104.06756" "2608.22518"]
def HadamardMaxDetRecordOrderOneHundredThirtyNine : Prop :=
  HadamardMaxDetLowerBound 139 recordBoundOneHundredThirtyNine ∧
  556077 ^ 2 * ehlichSquaredNumerator 139 <
    1000000 ^ 2 * ehlichSquaredDenominator * recordBoundOneHundredThirtyNine ^ 2 ∧
  (140 ^ 69 < recordBoundOneHundredThirtyNine ∧
    16 * 136 ^ 139 < 27 * recordBoundOneHundredThirtyNine ^ 2)

/-- Unconditional pure-kernel proof of `HadamardMaxDetRecordOrderOneHundredThirtyNine`. -/
theorem hadamardMaxDetRecordOrderOneHundredThirtyNine_proved :
    HadamardMaxDetRecordOrderOneHundredThirtyNine :=
  ⟨hadamardMaxDetLowerBound_oneHundredThirtyNine,
   ehlichRatioLowerBound_oneHundredThirtyNine,
   strictlyBeatsPriorGeneralBounds_oneHundredThirtyNine⟩

/-- **Order-`143` Hadamard Maximal Determinant Record:**
There exists a `143 × 143` sign matrix with `|det M| ≥ recordBoundOneHundredFortyThree >
0.517802 · Ehlich(143)`, strictly exceeding both the `144`-Hadamard minor bound `144 ^ 71` and
the `140`-Hadamard augmentation envelope `(4 / √27) · 140 ^ (143 / 2)`. -/
@[open_question, search_keys "Hadamard maximal determinant problem" "order 143" "Ehlich bound" "bordered bicirculant" "2104.06756" "2608.22518"]
def HadamardMaxDetRecordOrderOneHundredFortyThree : Prop :=
  HadamardMaxDetLowerBound 143 recordBoundOneHundredFortyThree ∧
  517802 ^ 2 * ehlichSquaredNumerator 143 <
    1000000 ^ 2 * ehlichSquaredDenominator * recordBoundOneHundredFortyThree ^ 2 ∧
  (144 ^ 71 < recordBoundOneHundredFortyThree ∧
    16 * 140 ^ 143 < 27 * recordBoundOneHundredFortyThree ^ 2)

/-- Unconditional pure-kernel proof of `HadamardMaxDetRecordOrderOneHundredFortyThree`. -/
theorem hadamardMaxDetRecordOrderOneHundredFortyThree_proved :
    HadamardMaxDetRecordOrderOneHundredFortyThree :=
  ⟨hadamardMaxDetLowerBound_oneHundredFortyThree,
   ehlichRatioLowerBound_oneHundredFortyThree,
   strictlyBeatsPriorGeneralBounds_oneHundredFortyThree⟩

/-! ## Open Frontier Questions -/

/-- **Ehlich-Admissible Length-`67` Bicirculant Pair Question (`n = 135`):**
Does there exist a pair of `{±1}` sequences `(a, b)` of length `67` whose periodic autocorrelation
sum satisfies `paf a s + paf b s ∈ {-2, 2}` for every nonzero shift `s : Fin 67`? -/
@[open_question, search_keys "periodic autocorrelation" "Ehlich-admissible" "length 67" "order 135" "Hadamard maximal determinant"]
def EhlichAdmissiblePairLengthSixtySevenExists : Prop :=
  ∃ a b : Fin 67 → ℤ,
    (∀ j, a j = 1 ∨ a j = -1) ∧ (∀ j, b j = 1 ∨ b j = -1) ∧ EhlichAdmissible a b

/-- **Four-Fifths Ehlich Ratio Question at Order `123`:**
Does there exist a `123 × 123` `{±1}` matrix `M` satisfying `|det M| ≥ (4 / 5) · Ehlich(123)`
(i.e. `16 · Ehlich(123)^2 ≤ 25 · |det M|^2`), exceeding the `~0.691–0.694 · Ehlich(123)`
bordered-bicirculant regime? -/
@[open_question, search_keys "Hadamard maximal determinant problem" "order 123" "Ehlich upper bound" "0.8 Ehlich"]
def HadamardMaxDetOrderOneHundredTwentyThreeFourFifthsEhlich : Prop :=
  ∃ M : Matrix (Fin 123) (Fin 123) ℤ,
    IsSignMatrix M ∧
    16 * ehlichSquaredNumerator 123 ≤ 25 * ehlichSquaredDenominator * M.det.natAbs ^ 2

end TruthMines.HadamardMaximalDeterminant
