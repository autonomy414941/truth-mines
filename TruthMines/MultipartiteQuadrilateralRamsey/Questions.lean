import TruthMines.Frontier
import TruthMines.MultipartiteQuadrilateralRamsey.MultipartiteBounds

/-!
# Named Questions and Frontier for Multipartite Quadrilateral Ramsey Numbers

This module registers settled theorems and open next-threshold propositions for multicolor
multipartite quadrilateral Ramsey numbers `r_p(C_4, k)`, benchmarking against Dybizbański and
Rowshan (*Australas. J. Combin.* 94(2), 258–266, 2026) and Monte Carmelo and Sanches
(*Discrete Mathematics* 339, 2775–2784, 2016).
-/

set_option autoImplicit false

namespace TruthMines.MultipartiteQuadrilateralRamsey

/-! ## Settled questions -/

/-- Universal closed-form upper bound `r_p(C_4, k) ≤ ⌊k^2 / (p - 1)⌋ + k + 1` for all `p ≥ 2, k ≥ 1`. -/
@[open_question, search_keys "multipartite Ramsey" "quadrilateral" "r_p(C_4,k)" "Dybizbanski" "Rowshan" "Australasian Journal of Combinatorics"]
def UniversalMultipartiteQuadrilateralClosedFormBound : Prop :=
  ∀ {p k : ℕ}, 2 ≤ p → 1 ≤ k →
    MultipartiteQuadrilateralRamseyUpper p k (k * k / (p - 1) + k + 1)

theorem universalMultipartiteQuadrilateralClosedFormBound_proved :
    UniversalMultipartiteQuadrilateralClosedFormBound :=
  @upper_closedForm_allParts

/-- Infinite two-parameter prime-power exact family `r_p(C_4, ell^r) = 2` for `(q^2 + q)/2 + 2 ≤ p ≤ q^2 + 1`. -/
@[open_question, search_keys "multipartite Ramsey" "C_4" "finite field polarity" "Lazebnik Woldar" "r_p(C_4,q)" "prime power"]
def InfinitePrimePowerMultipartiteQuadrilateralExactTwo : Prop :=
  ∀ (ell r p : ℕ) [Fact (Nat.Prime ell)], r ≠ 0 → 3 ≤ ell ^ r →
    ((ell ^ r) * (ell ^ r) + ell ^ r) / 2 + 2 ≤ p →
    p ≤ (ell ^ r) * (ell ^ r) + 1 →
    MultipartiteQuadrilateralRamseyExact p (ell ^ r) 2

theorem infinitePrimePowerMultipartiteQuadrilateralExactTwo_proved :
    InfinitePrimePowerMultipartiteQuadrilateralExactTwo :=
  exact_two_primePower

/-- Exact three-color five-partite value `r_5(C_4, 3) = 4`. -/
@[open_question, search_keys "multipartite Ramsey" "r_5(C_4,3)" "five-partite" "quadrilateral" "Dybizbanski Rowshan"]
def FivePartiteThreeColorQuadrilateralExactFour : Prop :=
  MultipartiteQuadrilateralRamseyExact 5 3 4

theorem fivePartiteThreeColorQuadrilateralExactFour_proved :
    FivePartiteThreeColorQuadrilateralExactFour :=
  exact_five_three_four

/-- Exact three-color six-partite value `r_6(C_4, 3) = 3`, with a witness at part size two. -/
@[open_question, search_keys "multipartite Ramsey" "r_6(C_4,3)" "six-partite" "quadrilateral" "Dybizbanski Rowshan"]
def SixPartiteThreeColorQuadrilateralExactThree : Prop :=
  MultipartiteQuadrilateralRamseyExact 6 3 3

theorem sixPartiteThreeColorQuadrilateralExactThree_proved :
    SixPartiteThreeColorQuadrilateralExactThree :=
  exact_six_three_three

/-- Exact three-color values `r_p(C_4, 3) = 2` across the entire block `7 ≤ p ≤ 10`. -/
@[open_question, search_keys "multipartite Ramsey" "r_7(C_4,3)" "r_8(C_4,3)" "ex(14,C_4)" "Clapham Flockhart Sheehan"]
def SevenToTenPartiteThreeColorQuadrilateralExactTwo : Prop :=
  ∀ {p : ℕ}, 7 ≤ p → p ≤ 10 → MultipartiteQuadrilateralRamseyExact p 3 2

theorem sevenToTenPartiteThreeColorQuadrilateralExactTwo_proved :
    SevenToTenPartiteThreeColorQuadrilateralExactTwo :=
  @exact_three_two_range

/-- Exact four-color eight-partite value `r_8(C_4, 4) = 3`. -/
@[open_question, search_keys "multipartite Ramsey" "r_8(C_4,4)" "four-color quadrilateral" "Dybizbanski Rowshan"]
def EightPartiteFourColorQuadrilateralExactThree : Prop :=
  MultipartiteQuadrilateralRamseyExact 8 4 3

theorem eightPartiteFourColorQuadrilateralExactThree_proved :
    EightPartiteFourColorQuadrilateralExactThree :=
  exact_eight_four_three

/-- Exact four-color nine-partite value `r_9(C_4, 4) = 3`. -/
@[open_question, search_keys "multipartite Ramsey" "r_9(C_4,4)" "nine-partite" "four-color quadrilateral" "Dybizbanski Rowshan"]
def NinePartiteFourColorQuadrilateralExactThree : Prop :=
  MultipartiteQuadrilateralRamseyExact 9 4 3

theorem ninePartiteFourColorQuadrilateralExactThree_proved :
    NinePartiteFourColorQuadrilateralExactThree :=
  exact_nine_four_three

/-- Exact five-color twelve-partite value `r_{12}(C_4, 5) = 3`. -/
@[open_question, search_keys "multipartite Ramsey" "r_12(C_4,5)" "five-color quadrilateral" "Dybizbanski Rowshan"]
def TwelvePartiteFiveColorQuadrilateralExactThree : Prop :=
  MultipartiteQuadrilateralRamseyExact 12 5 3

theorem twelvePartiteFiveColorQuadrilateralExactThree_proved :
    TwelvePartiteFiveColorQuadrilateralExactThree :=
  exact_twelve_five_three

/-- Improved four-color five-partite upper bound `r_5(C_4, 4) ≤ 6` (improving `7` in Dybizbański–Rowshan Table 1). -/
@[open_question, search_keys "multipartite Ramsey" "r_5(C_4,4)" "Dybizbanski Rowshan" "Table 1" "parity codegree"]
def FivePartiteFourColorQuadrilateralUpperSix : Prop :=
  MultipartiteQuadrilateralRamseyUpper 5 4 6

theorem fivePartiteFourColorQuadrilateralUpperSix_proved :
    FivePartiteFourColorQuadrilateralUpperSix :=
  upper_five_four_six

/-- Improved four-color six-partite upper bound `r_6(C_4, 4) ≤ 5` (improving `6` in Dybizbański–Rowshan Table 1). -/
@[open_question, search_keys "multipartite Ramsey" "r_6(C_4,4)" "Dybizbanski Rowshan" "Table 1" "parity codegree"]
def SixPartiteFourColorQuadrilateralUpperFive : Prop :=
  MultipartiteQuadrilateralRamseyUpper 6 4 5

theorem sixPartiteFourColorQuadrilateralUpperFive_proved :
    SixPartiteFourColorQuadrilateralUpperFive :=
  upper_six_four_five

/-- Improved five-color five-partite upper bound `r_5(C_4, 5) ≤ 9` (improving `11` in Dybizbański–Rowshan Table 1). -/
@[open_question, search_keys "multipartite Ramsey" "r_5(C_4,5)" "Dybizbanski Rowshan" "Table 1" "five colors"]
def FivePartiteFiveColorQuadrilateralUpperNine : Prop :=
  MultipartiteQuadrilateralRamseyUpper 5 5 9

theorem fivePartiteFiveColorQuadrilateralUpperNine_proved :
    FivePartiteFiveColorQuadrilateralUpperNine :=
  upper_five_five_nine

/-- Improved five-color six-partite upper bound `r_6(C_4, 5) ≤ 7` (improving `9` in Dybizbański–Rowshan Table 1). -/
@[open_question, search_keys "multipartite Ramsey" "r_6(C_4,5)" "Dybizbanski Rowshan" "Table 1" "five colors"]
def SixPartiteFiveColorQuadrilateralUpperSeven : Prop :=
  MultipartiteQuadrilateralRamseyUpper 6 5 7

theorem sixPartiteFiveColorQuadrilateralUpperSeven_proved :
    SixPartiteFiveColorQuadrilateralUpperSeven :=
  upper_six_five_seven

/-- With three colors and fixed part size two or three, the least number of parts forcing a
quadrilateral is seven or six, respectively, sharpening the intervals in Monte Carmelo–Sanches, Example 17. -/
@[open_question, search_keys "set multipartite Ramsey" "Monte Carmelo" "Sanches" "quadrilateral" "three colors"]
def ThreeColorQuadrilateralPartThresholds : Prop :=
  ∀ p : ℕ, (MultipartiteQuadrilateralRamseyUpper p 3 2 ↔ 7 ≤ p) ∧
    (MultipartiteQuadrilateralRamseyUpper p 3 3 ↔ 6 ≤ p)

theorem threeColorQuadrilateralPartThresholds_proved : ThreeColorQuadrilateralPartThresholds := by
  intro p
  constructor
  · constructor
    · intro h
      by_contra! hlt
      exact not_upper_six_three_two (h.mono_partCount (by omega))
    · intro hp
      exact multipartiteExact_seven_three_two.1.mono_partCount hp
  · constructor
    · intro h
      by_contra! hlt
      exact not_upper_five_three_three (h.mono_partCount (by omega))
    · intro hp
      exact exact_six_three_three.1.mono_partCount hp

/-- Odd-regular parity-codegree boundary Turán elimination `ex(4r^2 + 2r + 2, C_4) ≤ (2r + 1)(2r^2 + r + 1) - 1`
for every `r ≥ 1` with `¬ (12 ∣ r) ∨ ¬ IsSquare (2 * r + 1)`. -/
@[open_question, search_keys "quadrilateral Turan number" "ex(n,C_4)" "Clapham Flockhart Sheehan" "Furedi" "four-cycle" "spectral involution"]
def OddRegularBoundaryQuadrilateralTuranElimination : Prop :=
  ∀ {r : ℕ}, 1 ≤ r → (¬ (12 ∣ r) ∨ ¬ IsSquare (2 * r + 1)) →
    TuranQuadrilateralBound (4 * r ^ 2 + 2 * r + 2) ((2 * r + 1) * (2 * r ^ 2 + r + 1) - 1)

theorem oddRegularBoundaryQuadrilateralTuranElimination_proved :
    OddRegularBoundaryQuadrilateralTuranElimination :=
  @turanQuadrilateralBound_oddRegularBoundary

/-- Improved even-color two-per-part threshold `M_2(C_4; 2r) ≤ 2r^2 + r + 1` (`r_p(C_4, 2r) ≤ 2`
for `p ≥ 2r^2 + r + 1`), improving Theorem 15 of Monte Carmelo and Sanches (2016) whenever
`¬ (12 ∣ r) ∨ ¬ IsSquare (2 * r + 1)`. -/
@[open_question, search_keys "set multipartite Ramsey" "M_2(C_4;k)" "Monte Carmelo" "Sanches" "Theorem 15" "quadrilateral"]
def EvenColorSetMultipartiteTwoPartThresholdImprovement : Prop :=
  ∀ {p r : ℕ}, 1 ≤ r → (¬ (12 ∣ r) ∨ ¬ IsSquare (2 * r + 1)) →
    2 * r ^ 2 + r + 1 ≤ p → MultipartiteQuadrilateralRamseyUpper p (2 * r) 2

theorem evenColorSetMultipartiteTwoPartThresholdImprovement_proved :
    EvenColorSetMultipartiteTwoPartThresholdImprovement :=
  @upper_two_oddRegularBoundary

/-- Extended infinite even-prime-power exact family `r_p(C_4, 2^m) = 2` throughout
`(4^m + 2^m) / 2 + 1 ≤ p ≤ 4^m + 1` for all `m ≥ 2` (including `r_{11}(C_4, 4) = 2` and `r_{37}(C_4, 8) = 2`). -/
@[open_question, search_keys "multipartite Ramsey" "r_11(C_4,4)" "r_37(C_4,8)" "Monte Carmelo Sanches" "Dybizbanski Rowshan" "even prime power"]
def ExtendedEvenPrimePowerMultipartiteQuadrilateralExactTwo : Prop :=
  ∀ {m p : ℕ}, 2 ≤ m →
    ((2 ^ m) * (2 ^ m) + 2 ^ m) / 2 + 1 ≤ p →
    p ≤ (2 ^ m) * (2 ^ m) + 1 →
    MultipartiteQuadrilateralRamseyExact p (2 ^ m) 2

theorem extendedEvenPrimePowerMultipartiteQuadrilateralExactTwo_proved :
    ExtendedEvenPrimePowerMultipartiteQuadrilateralExactTwo :=
  @exact_two_evenPrimePower_extended

/-- Composite-color exact two-per-part blocks `r_p(C_4, 6) = 2` (`22 ≤ p ≤ 26`) and
`r_p(C_4, 10) = 2` (`56 ≤ p ≤ 82`). -/
@[open_question, search_keys "multipartite Ramsey" "r_22(C_4,6)" "r_56(C_4,10)" "six colors" "ten colors" "Dybizbanski Rowshan"]
def SixAndTenColorMultipartiteQuadrilateralExactTwoBlocks : Prop :=
  (∀ {p : ℕ}, 22 ≤ p → p ≤ 26 → MultipartiteQuadrilateralRamseyExact p 6 2) ∧
    (∀ {p : ℕ}, 56 ≤ p → p ≤ 82 → MultipartiteQuadrilateralRamseyExact p 10 2)

theorem sixAndTenColorMultipartiteQuadrilateralExactTwoBlocks_proved :
    SixAndTenColorMultipartiteQuadrilateralExactTwoBlocks :=
  ⟨@exact_six_two_range, @exact_ten_two_range⟩

/-- Four-partite six-color upper bound `r_4(C_4, 6) ≤ 17` via the part-cut Zarankiewicz engine. -/
@[open_question, search_keys "multipartite Ramsey" "r_4(C_4,6)" "Zarankiewicz" "four-partite" "Dybizbanski Rowshan"]
def FourPartiteSixColorQuadrilateralUpperSeventeen : Prop :=
  MultipartiteQuadrilateralRamseyUpper 4 6 17

theorem fourPartiteSixColorQuadrilateralUpperSeventeen_proved :
    FourPartiteSixColorQuadrilateralUpperSeventeen :=
  upper_four_six_seventeen

/-! ## Open thresholds -/

/-- **Remaining Four-Color Two-Per-Part Threshold (`r_{10}(C_4, 4) = 2`)**:
With `r_9(C_4, 4) = 3` (`exact_nine_four_three`) and `r_{11}(C_4, 4) = 2` (`exact_eleven_four_two`),
`p = 10` is the unique remaining undetermined part count for the four-color two-per-part threshold
`M_2(C_4; 4) ∈ {10, 11}` (`2 ≤ r_{10}(C_4, 4) ≤ 3`). Does `r_{10}(C_4, 4) = 2` hold? -/
@[open_question, search_keys "set multipartite Ramsey" "M_2(C_4;4)" "r_10(C_4,4)" "Monte Carmelo Sanches" "Dybizbanski Rowshan"]
def TenPartiteFourColorQuadrilateralExactTwo : Prop :=
  MultipartiteQuadrilateralRamseyExact 10 4 2

/-- **Remaining Three-Color Multipartite Case (`r_4(C_4, 3) = 4`)**:
With `4 ≤ r_4(C_4, 3) ≤ 5` proved (`not_upper_four_three_three` and `upper_four_three_five`),
`p = 4` is the unique remaining undetermined value of `r_p(C_4, 3)` for all `p ≥ 2`. Day et al. suggest the value 5 after their Theorem 7.
Does every `3`-coloring of `K_4^4` force a monochromatic `C_4`, which would give 4? -/
@[open_question, search_keys "multipartite Ramsey" "r_4(C_4,3)" "K_4^4" "three-color quadrilateral" "Dybizbanski Rowshan"]
def FourPartiteThreeColorQuadrilateralExactFour : Prop :=
  MultipartiteQuadrilateralRamseyExact 4 3 4

/-- **Five-Partite Four-Color Exactness Threshold (`r_5(C_4, 4) = 5`)**:
We prove `5 ≤ r_5(C_4, 4) ≤ 6` (`not_upper_five_four_four` and `upper_five_four_six`, improving
Dybizbański–Rowshan's `≤ 7`). Does `r_5(C_4, 4) = 5` hold? -/
@[open_question, search_keys "multipartite Ramsey" "r_5(C_4,4)" "K_5^5" "four-color quadrilateral" "Dybizbanski Rowshan"]
def FivePartiteFourColorQuadrilateralExactFive : Prop :=
  MultipartiteQuadrilateralRamseyExact 5 4 5

/-- **Four-Partite Five-Color Equality-Boundary Threshold (`r_4(C_4, 5) ≤ 12`)**:
At `(p, k, n) = (4, 5, 12)`, Dybizbański–Rowshan Theorem 2.2 evaluates to equality (`66 = 66`)
rather than strict inequality, so its strict inequality does not apply there. The package proves
`r_4(C_4, 5) ≤ 13` (`upper_four_five_thirteen`). Does `r_4(C_4, 5) ≤ 12` hold? -/
@[open_question, search_keys "multipartite Ramsey" "r_4(C_4,5)" "Dybizbanski Rowshan" "Theorem 2.2" "five-color quadrilateral"]
def FourPartiteFiveColorQuadrilateralUpperTwelve : Prop :=
  MultipartiteQuadrilateralRamseyUpper 4 5 12

/-- **Classical Five-Color Quadrilateral Threshold (`R_5(C_4) ≤ 28`)**:
Can the classical upper bound `R_5(C_4) ≤ 29` be lowered to `28` toward the Lazebnik–Woldar
polarity lower bound `27 ≤ R_5(C_4)` (`not_classicalQuadrilateralRamseyUpper_primePower 5 1`)? -/
@[open_question, search_keys "multicolor Ramsey" "R_5(C_4)" "Lazebnik Woldar" "Radziszowski DS1" "quadrilateral Ramsey"]
def ClassicalFiveColorQuadrilateralBelowTwentyNine : Prop :=
  ClassicalQuadrilateralRamseyUpper 5 28

end TruthMines.MultipartiteQuadrilateralRamsey
