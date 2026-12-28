module

public import Mathlib.Basic.Real.Basic
public import TruthMines.Results.MulticolorRamsey.Statement

/-!
# Eventual exponential upper bounds for three-color diagonal Ramsey numbers

This module states the eventual exponential upper-bound predicate
`EventualThreeColorUpper b` for the three-color diagonal Ramsey numbers
`R(k, k, k)`—a three-color upper-bound analogue of Erdős Problem #77 (which asks
for the limiting exponential growth rate of the two-color diagonal Ramsey numbers
`R(k, k)`), targeting the explicit three-color diagonal Ramsey upper-bound record—using
the repository's symmetric multicolor Ramsey predicate
`TruthMines.Results.MulticolorRamsey.RamseyUpperBound`.

As in `TruthMines.DiagonalRamsey.EventualUpper`, the condition `b ^ k < (n : ℝ) + 1`
is equivalent for natural numbers `n` to `⌊b ^ k⌋ ≤ n`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.ThreeColorDiagonalRamsey

/-- An eventual exponential upper bound `R(k, k, k) ≤ ⌊b ^ k⌋` on the three-color
diagonal Ramsey numbers: there exists `K` such that for all `k ≥ K` and all `n`
with `b ^ k < n + 1`, every symmetric `3`-coloring of `K_n` contains a monochromatic
clique of size `k`. -/
def EventualThreeColorUpper (b : ℝ) : Prop :=
  ∃ K : ℕ, ∀ k n : ℕ, K ≤ k → b ^ k < (n : ℝ) + 1 →
    TruthMines.Results.MulticolorRamsey.RamseyUpperBound (fun _ : Fin 3 ↦ k) n


/-- Eventual three-color diagonal Ramsey upper bound `R(k, k, k) ≤ ⌊(118 / 5) ^ k⌋`. -/
def Claim.three_color_diagonal_ramsey_proved : Prop :=
  EventualThreeColorUpper (118 / 5)

end TruthMines.Results.ThreeColorDiagonalRamsey
