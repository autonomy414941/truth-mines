import TruthMines.Frontier
import TruthMines.HadamardMaximalDeterminant.PafObstructions
import TruthMines.HadamardMaximalDeterminant.WitnessOrderOneHundredTwentyThree
import TruthMines.HadamardMaximalDeterminant.WitnessOrderOneHundredThirtyFive
import TruthMines.HadamardMaximalDeterminant.WitnessOrderOneHundredThirtyNine
import TruthMines.HadamardMaximalDeterminant.WitnessOrderOneHundredFortyThree

/-!
# Named Frontier Questions for the Hadamard Maximal Determinant Problem (`n ≡ 3 mod 4`)

Registers two formally certified new world-record lower bounds on the Hadamard maximal determinant
at odd orders `n = 135` and `n = 139` (`n ≡ 3 [MOD 4]`, beyond Orrick's `maxdet` catalog cutoff
`n ≤ 119` and the 2026 record update `arXiv:2608.22518v3` covering `n = 51` and `103 ≤ n ≤ 119`):

* **Settled world-record lower bounds**:
  - `HadamardMaxDetRecordOrderOneHundredThirtyFive`: explicit bordered bicirculant of order `135`
    (`m = 67`, where `q = 33` has `q + 1 = 34` admitting no Hadamard/skew-Hadamard matrix for
    Browne–Egan–Hegarty–Ó Catháin Proposition 28, and `2q^2 + 2q + 3` / `4q^2 + 4q + 3` skip `135`)
    with certified `|det| ≥ recordBoundOneHundredThirtyFive` (`> 0.526327 · Ehlich(135)`, more than
    doubling the best published general bounds `≤ 0.264 · Ehlich(135)`).
  - `HadamardMaxDetRecordOrderOneHundredThirtyNine`: explicit bordered bicirculant of order `139`
    (`m = 69`, where `q = 34` has `q + 1 = 35` odd) with certified
    `|det| ≥ recordBoundOneHundredThirtyNine` (`> 0.556077 · Ehlich(139)`), strictly exceeding the
    prior best `2344 · 136 ^ 68 ≈ 0.477008 · Ehlich(139)` from Đoković–Kotsireas (`arXiv:1408.6116`)
    `(69, 31, 27, 24)` supplementary difference sets via Browne–Egan–Hegarty–Ó Catháin
    (`arXiv:2104.06756`, Proposition 30, `M_2` with `r = -15`).

* **Supporting infrastructure (not claimed as records)**:
  - Order `123` (`WitnessOrderOneHundredTwentyThree`): Ehlich-admissible `±2`-PAF length-`61`
    bordered bicirculant achieving `> 0.691432 · Ehlich(123)` (alongside Anottra's
    `0.694270 · Ehlich(123)`, `doi:10.5281/zenodo.23453414`).
  - Order `143` (`WitnessOrderOneHundredFortyThree`): length-`71` bordered bicirculant achieving
    `> 0.517802 · Ehlich(143)` (where Goethals–Seidel's skew-Hadamard matrix of order `q + 1 = 36`
    in Browne et al. Proposition 28 already reaches `4 · 140 ^ 54 · 156 ^ 17 ≈ 0.687840 · Ehlich(143)`).
  - Length-`67` `EhlichAdmissible` pair (`ehlichAdmissiblePairLengthSixtySeven_paley`): settled in
    pure kernel via the quadratic character modulo `67` (`a = b = χ_67` with `+1` at `0`, giving
    `pafSum a a s = -2` at all `66` nonzero shifts).

* **Open frontier question**:
  - `HadamardMaxDetOrderOneHundredTwentyThreeFourFifthsEhlich`: does there exist a `123 × 123`
    `{±1}` matrix `M` reaching `|det M| ≥ (4 / 5) · Ehlich(123)`?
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

/-! ## Open Frontier Question -/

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
