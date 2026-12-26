module

public import TruthMines.Results.CyclicAbelianPowers.Statement

/-!
# Open Frontier Questions for Cyclic Avoidance of Abelian Powers

The settled bound `5 ≤ 𝒜(2) ≤ 6` lives in `Statement.lean` and `Solution.lean`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.CyclicAbelianPowers

/-- **Exact Binary Cyclic Abelian Power Threshold (`𝒜(2) = 5`)**:
does there exist, for every length `n ≥ 1`, a binary word of length `n` avoiding abelian `5`-powers
cyclically (equivalently, `𝒜(2) = 5`)? -/
def BinaryCyclicAbelianPowerThresholdEqFive : Prop :=
  cyclicAbelianPowerThreshold 2 = 5

/-- **Binary Cyclic Abelian `4`-Power Avoidance Except at Length `8` (OEIS `A334831`)**:
does there exist, for every length `n ≥ 1` with `n ≠ 8`, a binary word of length `n` avoiding
abelian `4`-powers cyclically (Peltomäki and Whiteland 2020, Section 5)? -/
def BinaryCyclicAbelianFourPowerAvoidanceExceptEight : Prop :=
  ∀ n : Nat, 1 ≤ n → n ≠ 8 →
    ∃ w : List (Fin 2), w.length = n ∧ AvoidsAbelianPowersCyclically 4 w

end TruthMines.Results.CyclicAbelianPowers
