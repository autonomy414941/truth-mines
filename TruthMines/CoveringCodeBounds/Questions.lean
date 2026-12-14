import TruthMines.CoveringCodeBounds.CompositeSplitRadixRecords
import TruthMines.CoveringCodeBounds.Record15_6_3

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

/-- **Covering Bound (`K_6(6, 2) ≤ 216`)**:
there exists a `6`-ary code of length `6`, covering radius `2`, and size `≤ 216`
(formalizing via a `ℤ_2^3 × ℤ_3^3` split-radix quotient the `216`-word bound of
`AlexOnGidhup/improved-code-bounds`, 25 November 2026, over Rivas Soriano's Kéri-table bound `274`). -/
def CoveringBound6_6_2 : Prop :=
  HasCoveringBound 6 6 2 216

theorem coveringBound6_6_2_proved : CoveringBound6_6_2 :=
  hasCoveringBound_6_6_2

/-- **Covering Bound (`K_6(7, 3) ≤ 216`)**:
there exists a `6`-ary code of length `7`, covering radius `3`, and size `≤ 216`
(direct `ℤ_2^4 × ℤ_3^4` split-radix certificate matching the `216`-word extension bound of
`AlexOnGidhup/improved-code-bounds`, 25 November 2026, over Marosi's September 2026 bound `227`). -/
def CoveringBound6_7_3 : Prop :=
  HasCoveringBound 6 7 3 216

theorem coveringBound6_7_3_proved : CoveringBound6_7_3 :=
  hasCoveringBound_6_7_3

/-- **Split-Radix Covering Bound (`K_6(8, 3) ≤ 864`)**:
there exists a `6`-ary code of length `8`, covering radius `3`, and size `≤ 864`
(candidate new improvement over Marosi's September 2026 bound `1,005`). -/
def CoveringBound6_8_3 : Prop :=
  HasCoveringBound 6 8 3 864

theorem coveringBound6_8_3_proved : CoveringBound6_8_3 :=
  hasCoveringBound_6_8_3

/-- **Covering Bound (`K_6(9, 3) ≤ 3,888`)**:
there exists a `6`-ary code of length `9`, covering radius `3`, and size `≤ 3,888`
(direct-sum formalization `216 * 18` of the bound reported by Quantavane, 15 November 2026, and
`AlexOnGidhup/improved-code-bounds`, 25 November 2026, over Kéri's table bound `4,752`). -/
def CoveringBound6_9_3 : Prop :=
  HasCoveringBound 6 9 3 3888

theorem coveringBound6_9_3_proved : CoveringBound6_9_3 :=
  hasCoveringBound_6_9_3

/-- **Covering Bound (`K_6(10, 3) ≤ 15,552`)**:
there exists a `6`-ary code of length `10`, covering radius `3`, and size `≤ 15,552`
(direct-sum formalization `216 * 72` of the bound reported by Quantavane, 15 November 2026, and
`AlexOnGidhup/improved-code-bounds`, 25 November 2026, over Kéri's table bound `19,347`). -/
def CoveringBound6_10_3 : Prop :=
  HasCoveringBound 6 10 3 15552

theorem coveringBound6_10_3_proved : CoveringBound6_10_3 :=
  hasCoveringBound_6_10_3

/-- **Split-Radix Covering Bound (`K_{14}(7, 2) ≤ 76,832`)**:
there exists a `14`-ary code of length `7`, covering radius `2`, and size `≤ 76,832`
(formalizing via a `ℤ_2^2 × ℤ_7^3` split-radix quotient the `76,832` bound reported by
Arhan Canli / Quantavane, November 2026, over Rivas Soriano's 2008 bound `78,934`). -/
def CoveringBound14_7_2 : Prop :=
  HasCoveringBound 14 7 2 76832

theorem coveringBound14_7_2_proved : CoveringBound14_7_2 :=
  hasCoveringBound_14_7_2

/-- **Split-Radix Covering Bound (`K_{15}(6, 2) ≤ 10,125`)**:
there exists a `15`-ary code of length `6`, covering radius `2`, and size `≤ 10,125`
(candidate new improvement over Kéri's table bound `10,625`). -/
def CoveringBound15_6_2 : Prop :=
  HasCoveringBound 15 6 2 10125

theorem coveringBound15_6_2_proved : CoveringBound15_6_2 :=
  hasCoveringBound_15_6_2

/-- **Split-Radix Covering Bound (`K_{15}(6, 3) ≤ 675`)**:
there exists a `15`-ary code of length `6`, covering radius `3`, and size `≤ 675`
(candidate new improvement over Kéri's table bound `730`). -/
def CoveringBound15_6_3 : Prop :=
  HasCoveringBound 15 6 3 675

theorem coveringBound15_6_3_proved : CoveringBound15_6_3 :=
  hasCoveringBound_15_6_3

/-- **Binary-Rank-Five Split-Radix Kernel Ansatz for `K_6(7, 2)`** (refuted via the primary-component
projection obstruction, despite naive `6`-ary sphere-covering slack `2^5 * 3^2 = 288 < 561 = V_6(7, 2)`
and code size `972 > 534`): asks whether there exist a surjective additive homomorphism
`πL : (Fin 7 → ZMod 2) →+ (Fin 5 → ZMod 2)` and a radius-`2` covering code `C ⊆ Word 6 7`
contained in the binary kernel of `πL`. -/
def KernelAnsatz6_7_2BinaryRank5 : Prop :=
  ∃ (πL : (Fin 7 → ZMod 2) →+ (Fin 5 → ZMod 2)),
    Function.Surjective πL ∧
    ∃ C : Finset (Word 6 7),
      (∀ c ∈ C, πL (fun j => (wordEquivSplit 2 3 7 c j).1) = 0) ∧
      IsCoveringCode 2 C

theorem kernelAnsatz6_7_2BinaryRank5_refuted :
    ¬ KernelAnsatz6_7_2BinaryRank5 := by
  rintro ⟨πL, hSurj, C, hZeroL, hCov⟩
  exact no_6_7_2_rank5_splitKernel πL hSurj C hZeroL hCov

/-- **Open Frontier Threshold (`K_6(7, 2) < 1,296`)**:
whether `K_6(7, 2)` (currently bounded by `534 ≤ K_6(7, 2) ≤ 1,296`, with binary-rank-five
split-radix kernels ruled out above) admits a `6`-ary radius-`2` covering code of size `≤ 1,295`. -/
def CoveringBound6_7_2Below1296 : Prop :=
  HasCoveringBound 6 7 2 1295

/-- **Open Frontier Threshold (`K_{12}(6, 2) ≤ 3,456`)**:
whether `K_{12}(6, 2)` (currently bounded by `1,764 ≤ K_{12}(6, 2) ≤ 3,884`) admits a `12`-ary
radius-`2` covering code of size `≤ 3,456`. -/
def CoveringBound12_6_2_3456 : Prop :=
  HasCoveringBound 12 6 2 3456

end TruthMines.CoveringCodeBounds
