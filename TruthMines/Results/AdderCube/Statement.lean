module

public import TruthMines.Core.InformationTheory.BinaryAdder

/-!
# Statements for Gu's conjecture above order one for three copies of a binary vector

Declares `copies` and the headline claims `Claim.power_sum_lower` and
`Claim.uniform_maximizes` for three summands and `1 < a ≤ 2`.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.AdderCube

open Finset Function Real
open scoped Classical

open TruthMines.Core.InformationTheory TruthMines.Core.InformationTheory.BinaryAdder

abbrev copies {n : ℕ} (p : Law (Word n)) : Laws 3 n := BinaryAdder.copies 3 p

/-- The fair binomial power sum is a sharp lower bound for triple convolution. -/
def Claim.power_sum_lower : Prop :=
  ∀ {n : ℕ} {a : ℝ} (p : Law (Word n)), 1 < a → a ≤ 2 →
    binPowers 3 a (1/2)^n ≤ ∑ s, mass (weights (copies p)) s ^ a

/-- Gu, Conjecture 5.4, three independent draws from an arbitrary common law
on binary words. Every coordinate of the output is an ordinary integer sum. -/
def Claim.uniform_maximizes : Prop :=
  ∀ {n : ℕ} {a : ℝ} (p : Law (Word n)), 1 < a → a ≤ 2 →
    sumEntropy a (copies p) ≤ sumEntropy a (fair 3 n)

end TruthMines.Results.AdderCube

end
