module

public import TruthMines.Core.InformationTheory.BinaryAdder

/-!
# Statements for Gu's Conjecture 5.4 for four i.i.d. binary vector summands (`1 < a ≤ 2`)

Declares `copies` and the headline claims `Claim.power_sum_lower` and
`Claim.uniform_maximizes` for four summands and `1 < a ≤ 2`.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.AdderFourth

open Finset Function Real
open Core.InformationTheory Core.InformationTheory.BinaryAdder

/-- Four independent copies of a binary-word distribution `p` on `{0, 1}ⁿ`. -/
abbrev copies {n : ℕ} (p : Law (Word n)) : Laws 4 n := BinaryAdder.copies 4 p

/-- **Sharp binomial power-sum lower bound for 4-fold integer convolution (`1 < a ≤ 2`)**:
for any distribution `p` on `{0, 1}ⁿ`, any dimension `n ≥ 0`, and any order `1 < a ≤ 2`, the
`a`-power sum of the 4-fold integer sum of i.i.d. draws from `p` is minimized by the uniform
distribution on `{0, 1}ⁿ`. -/
def Claim.power_sum_lower : Prop :=
  ∀ {n : ℕ} {a : ℝ} (p : Law (Word n)), 1 < a → a ≤ 2 →
    binPowers 4 a (1 / 2) ^ n ≤ ∑ s, mass (weights (copies p)) s ^ a

/-- **Gu, Conjecture 5.4 for four i.i.d. binary vector summands (`h = 4`, `n ≥ 0`, `1 < a ≤ 2`)**:
for any probability distribution `p` on `{0, 1}ⁿ`, the Rényi entropy of order `a ∈ (1, 2]` of
the coordinatewise integer sum `X₁ + X₂ + X₃ + X₄` of four independent draws `Xᵢ ~ p` is
maximized by the uniform distribution on `{0, 1}ⁿ`. -/
def Claim.uniform_maximizes : Prop :=
  ∀ {n : ℕ} {a : ℝ} (p : Law (Word n)), 1 < a → a ≤ 2 →
    sumEntropy a (copies p) ≤ sumEntropy a (fair 4 n)

end TruthMines.Results.AdderFourth

end
