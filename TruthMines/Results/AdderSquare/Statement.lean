module

public import TruthMines.Core.InformationTheory.BinaryAdder

/-!
# Statements for the binary self-convolution problem above order one

Declares `copies` and the headline claims `Claim.power_sum_lower` and
`Claim.uniform_maximizes` for Gu's Conjecture 5.4 with two summands and `1 < a ≤ 2`.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.AdderSquare

open Finset Function Real
open scoped Classical

open TruthMines.Core.InformationTheory TruthMines.Core.InformationTheory.BinaryAdder

abbrev copies {n : ℕ} (p : Law (Word n)) : Laws 2 n := BinaryAdder.copies 2 p

/-- The sharp power-sum inequality for self-convolutions. -/
def Claim.power_sum_lower : Prop :=
  ∀ {n : ℕ} {a : ℝ} (p : Law (Word n)), 1 < a → a ≤ 2 →
    binPowers 2 a (1/2) ^ n ≤ ∑ s, mass (weights (copies p)) s ^ a

/-- Gu, Conjecture 5.4, two summands and 1 < a ≤ 2.
Both inputs are independent draws from p, an arbitrary law on binary words. -/
def Claim.uniform_maximizes : Prop :=
  ∀ {n : ℕ} {a : ℝ} (p : Law (Word n)), 1 < a → a ≤ 2 →
    sumEntropy a (copies p) ≤ sumEntropy a (fair 2 n)

end TruthMines.Results.AdderSquare

end
