import TruthMines.Frontier
import TruthMines.CyclicAbelianPowers.MainBound

/-!
# Named Questions and Frontier for Cyclic Avoidance of Abelian Powers

Registers our main formally proved improvement `5 ≤ 𝒜(2) ≤ 6` on the binary cyclic abelian power
avoidance threshold of Jarkko Peltomäki and Markus A. Whiteland (*Advances in Applied Mathematics*
**121** (2020), 102095, `arXiv:2006.06307`, lowering `𝒜(2) ≤ 8` by two steps), together with the
remaining open problem `𝒜(2) = 5` and Peltomäki and Whiteland's open question on cyclic avoidance
of abelian `4`-powers at all binary lengths `n ≠ 8`.
-/

set_option autoImplicit false

namespace TruthMines.CyclicAbelianPowers

/-- **Binary Cyclic Abelian Power Avoidance Threshold Bound (`5 ≤ 𝒜(2) ≤ 6`)**:
for every length `n ≥ 1`, there exists a binary word of length `n` avoiding abelian `6`-powers
cyclically, while no binary word of length `8` avoids abelian `4`-powers cyclically, lowering the
Peltomäki–Whiteland upper bound `𝒜(2) ≤ 8` to `5 ≤ 𝒜(2) ≤ 6`. -/
@[open_question, search_keys "Avoiding abelian powers cyclically" "Peltomaki" "Whiteland" "cyclic abelian power" "A334831" "2006.06307"]
def BinaryCyclicAbelianPowerThresholdAtMostSix : Prop :=
  5 ≤ cyclicAbelianPowerThreshold 2 ∧ cyclicAbelianPowerThreshold 2 ≤ 6

theorem binaryCyclicAbelianPowerThresholdAtMostSix_proved :
    BinaryCyclicAbelianPowerThresholdAtMostSix :=
  cyclicAbelianPowerThreshold_two_bounds

/-- **Exact Binary Cyclic Abelian Power Threshold (`𝒜(2) = 5`)**:
does there exist, for every length `n ≥ 1`, a binary word of length `n` avoiding abelian `5`-powers
cyclically (equivalently, `𝒜(2) = 5`)? -/
@[open_question, search_keys "Avoiding abelian powers cyclically" "Peltomaki" "Whiteland" "abelian 5-powers" "cyclic abelian power" "2006.06307"]
def BinaryCyclicAbelianPowerThresholdEqFive : Prop :=
  cyclicAbelianPowerThreshold 2 = 5

/-- **Binary Cyclic Abelian `4`-Power Avoidance Except at Length `8` (OEIS `A334831`)**:
does there exist, for every length `n ≥ 1` with `n ≠ 8`, a binary word of length `n` avoiding
abelian `4`-powers cyclically (Peltomäki and Whiteland 2020, Section 5)? -/
@[open_question, search_keys "Avoiding abelian powers cyclically" "Peltomaki" "Whiteland" "A334831" "abelian 4-powers" "2006.06307"]
def BinaryCyclicAbelianFourPowerAvoidanceExceptEight : Prop :=
  ∀ n : Nat, 1 ≤ n → n ≠ 8 →
    ∃ w : List (Fin 2), w.length = n ∧ AvoidsAbelianPowersCyclically 4 w

end TruthMines.CyclicAbelianPowers
