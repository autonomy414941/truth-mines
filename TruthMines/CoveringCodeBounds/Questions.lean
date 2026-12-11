import TruthMines.Frontier
import TruthMines.CoveringCodeBounds.CompositeSplitRadixRecords
import TruthMines.CoveringCodeBounds.FifteenSixThreeRecord

/-!
# Named Questions and Frontier for Composite `q`-ary Covering Codes `K_q(n, R)`

Registers three candidate new composite covering-code upper-bound improvements (`K_6(8, 3) ≤ 864`,
`K_{15}(6, 2) ≤ 10,125`, and `K_{15}(6, 3) ≤ 675`), five pure-kernel split-radix formalizations of
prior public bounds (`K_6(6, 2) ≤ 216` and `K_6(7, 3) ≤ 216` from `AlexOnGidhup/improved-code-bounds`,
25 November 2026; `K_6(9, 3) ≤ 3,888` and `K_6(10, 3) ≤ 15,552` from Quantavane, 15 November 2026,
and `AlexOnGidhup/improved-code-bounds`, 25 November 2026; and `K_{14}(7, 2) ≤ 76,832` from
Arhan Canli / Quantavane, November 2026), one refuted binary-rank-five split-radix kernel ansatz
for `K_6(7, 2)` (demonstrating the primary-component projection obstruction), and two open
threshold questions on `K_6(7, 2)` and `K_{12}(6, 2)`.
-/

set_option autoImplicit false

namespace TruthMines.CoveringCodeBounds

/-- **Senary Length-Six Radius-Two Covering Bound (`K_6(6, 2) ≤ 216`)**:
there exists a `6`-ary code of length `6`, covering radius `2`, and size `≤ 216`
(formalizing via a `ℤ_2^3 × ℤ_3^3` split-radix quotient the `216`-word bound of
`AlexOnGidhup/improved-code-bounds`, 25 November 2026, over Rivas Soriano's Kéri-table bound `274`). -/
@[open_question, search_keys "covering-code-bounds" "covering codes" "K_6(6, 2)" "K_6(6,2)" "216" "improved-code-bounds"]
def CoveringBoundSenarySixTwo : Prop :=
  HasCoveringBound 6 6 2 216

theorem coveringBoundSenarySixTwo_proved : CoveringBoundSenarySixTwo :=
  hasCoveringBound_senary_six_two

/-- **Senary Length-Seven Radius-Three Covering Bound (`K_6(7, 3) ≤ 216`)**:
there exists a `6`-ary code of length `7`, covering radius `3`, and size `≤ 216`
(direct `ℤ_2^4 × ℤ_3^4` split-radix certificate matching the `216`-word extension bound of
`AlexOnGidhup/improved-code-bounds`, 25 November 2026, over Marosi's September 2026 bound `227`). -/
@[open_question, search_keys "covering-code-bounds" "covering codes" "K_6(7, 3)" "K_6(7,3)" "216" "improved-code-bounds"]
def CoveringBoundSenarySevenThree : Prop :=
  HasCoveringBound 6 7 3 216

theorem coveringBoundSenarySevenThree_proved : CoveringBoundSenarySevenThree :=
  hasCoveringBound_senary_seven_three

/-- **Senary Length-Eight Radius-Three Split-Radix Covering Bound (`K_6(8, 3) ≤ 864`)**:
there exists a `6`-ary code of length `8`, covering radius `3`, and size `≤ 864`
(candidate new improvement over Marosi's September 2026 bound `1,005`). -/
@[open_question, search_keys "covering-code-bounds" "covering codes" "K_6(8, 3)" "K_6(8,3)" "864" "1005"]
def CoveringBoundSenaryEightThree : Prop :=
  HasCoveringBound 6 8 3 864

theorem coveringBoundSenaryEightThree_proved : CoveringBoundSenaryEightThree :=
  hasCoveringBound_senary_eight_three

/-- **Senary Length-Nine Radius-Three Covering Bound (`K_6(9, 3) ≤ 3,888`)**:
there exists a `6`-ary code of length `9`, covering radius `3`, and size `≤ 3,888`
(direct-sum formalization `216 * 18` of the bound reported by Quantavane, 15 November 2026, and
`AlexOnGidhup/improved-code-bounds`, 25 November 2026, over Kéri's table bound `4,752`). -/
@[open_question, search_keys "covering-code-bounds" "covering codes" "K_6(9, 3)" "K_6(9,3)" "3888" "improved-code-bounds"]
def CoveringBoundSenaryNineThree : Prop :=
  HasCoveringBound 6 9 3 3888

theorem coveringBoundSenaryNineThree_proved : CoveringBoundSenaryNineThree :=
  hasCoveringBound_senary_nine_three

/-- **Senary Length-Ten Radius-Three Covering Bound (`K_6(10, 3) ≤ 15,552`)**:
there exists a `6`-ary code of length `10`, covering radius `3`, and size `≤ 15,552`
(direct-sum formalization `216 * 72` of the bound reported by Quantavane, 15 November 2026, and
`AlexOnGidhup/improved-code-bounds`, 25 November 2026, over Kéri's table bound `19,347`). -/
@[open_question, search_keys "covering-code-bounds" "covering codes" "K_6(10, 3)" "K_6(10,3)" "15552" "improved-code-bounds"]
def CoveringBoundSenaryTenThree : Prop :=
  HasCoveringBound 6 10 3 15552

theorem coveringBoundSenaryTenThree_proved : CoveringBoundSenaryTenThree :=
  hasCoveringBound_senary_ten_three

/-- **Base-Fourteen Length-Seven Radius-Two Split-Radix Covering Bound (`K_{14}(7, 2) ≤ 76,832`)**:
there exists a `14`-ary code of length `7`, covering radius `2`, and size `≤ 76,832`
(formalizing via a `ℤ_2^2 × ℤ_7^3` split-radix quotient the `76,832` bound reported by
Arhan Canli / Quantavane, November 2026, over Rivas Soriano's 2008 bound `78,934`). -/
@[open_question, search_keys "covering-code-bounds" "covering codes" "K_14(7, 2)" "K_14(7,2)" "76832" "Quantavane"]
def CoveringBoundFourteenSevenTwo : Prop :=
  HasCoveringBound 14 7 2 76832

theorem coveringBoundFourteenSevenTwo_proved : CoveringBoundFourteenSevenTwo :=
  hasCoveringBound_fourteen_seven_two

/-- **Base-Fifteen Length-Six Radius-Two Split-Radix Covering Bound (`K_{15}(6, 2) ≤ 10,125`)**:
there exists a `15`-ary code of length `6`, covering radius `2`, and size `≤ 10,125`
(candidate new improvement over Kéri's table bound `10,625`). -/
@[open_question, search_keys "covering-code-bounds" "covering codes" "K_15(6, 2)" "K_15(6,2)" "10125" "10625"]
def CoveringBoundFifteenSixTwo : Prop :=
  HasCoveringBound 15 6 2 10125

theorem coveringBoundFifteenSixTwo_proved : CoveringBoundFifteenSixTwo :=
  hasCoveringBound_fifteen_six_two

/-- **Base-Fifteen Length-Six Radius-Three Split-Radix Covering Bound (`K_{15}(6, 3) ≤ 675`)**:
there exists a `15`-ary code of length `6`, covering radius `3`, and size `≤ 675`
(candidate new improvement over Kéri's table bound `730`). -/
@[open_question, search_keys "covering-code-bounds" "covering codes" "K_15(6, 3)" "K_15(6,3)" "675" "730"]
def CoveringBoundFifteenSixThree : Prop :=
  HasCoveringBound 15 6 3 675

theorem coveringBoundFifteenSixThree_proved : CoveringBoundFifteenSixThree :=
  hasCoveringBound_fifteen_six_three

/-- **Binary-Rank-Five Split-Radix Kernel Ansatz for `K_6(7, 2)`** (refuted via the primary-component
projection obstruction, despite naive `6`-ary sphere-covering slack `2^5 * 3^2 = 288 < 561 = V_6(7, 2)`
and code size `972 > 534`): asks whether there exist a surjective additive homomorphism
`πL : (Fin 7 → ZMod 2) →+ (Fin 5 → ZMod 2)` and a radius-`2` covering code `C ⊆ Word 6 7`
contained in the binary kernel of `πL`. -/
@[open_question, search_keys "covering-code-bounds" "K_6(7, 2)" "split-radix covering code" "primary projection obstruction"]
def SenarySevenTwoFiveBinaryRankKernelAnsatz : Prop :=
  ∃ (πL : (Fin 7 → ZMod 2) →+ (Fin 5 → ZMod 2)),
    Function.Surjective πL ∧
    ∃ C : Finset (Word 6 7),
      (∀ c ∈ C, πL (fun j => (wordEquivSplit 2 3 7 c j).1) = 0) ∧
      IsCoveringCode 2 C

theorem senarySevenTwoFiveBinaryRankKernelAnsatz_refuted :
    ¬ SenarySevenTwoFiveBinaryRankKernelAnsatz := by
  rintro ⟨πL, hSurj, C, hZeroL, hCov⟩
  exact no_senary_seven_two_fiveBinaryRank_splitKernel πL hSurj C hZeroL hCov

/-- **Open Frontier Threshold (`K_6(7, 2) < 1,296`)**:
whether `K_6(7, 2)` (currently bounded by `534 ≤ K_6(7, 2) ≤ 1,296`, with binary-rank-five
split-radix kernels ruled out above) admits a `6`-ary radius-`2` covering code of size `≤ 1,295`. -/
@[open_question, search_keys "covering-code-bounds" "covering codes" "K_6(7, 2)" "K_6(7,2)" "1296" "534"]
def CoveringBoundSenarySevenTwoSubThousandTwoHundredNinetySix : Prop :=
  HasCoveringBound 6 7 2 1295

/-- **Open Frontier Threshold (`K_{12}(6, 2) ≤ 3,456`)**:
whether `K_{12}(6, 2)` (currently bounded by `1,764 ≤ K_{12}(6, 2) ≤ 3,884`) admits a `12`-ary
radius-`2` covering code of size `≤ 3,456`. -/
@[open_question, search_keys "covering-code-bounds" "covering codes" "K_12(6, 2)" "K_12(6,2)" "3456" "3884"]
def CoveringBoundDuodecimalSixTwoThreeThousandFourHundredFiftySix : Prop :=
  HasCoveringBound 12 6 2 3456

end TruthMines.CoveringCodeBounds
