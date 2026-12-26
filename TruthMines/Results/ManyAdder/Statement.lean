module

public import TruthMines.Core.InformationTheory.BinaryAdder

/-!
# Statements for Rényi entropy below order one for any number of binary vectors

Declares `Claim.fair_entropy` and `Claim.uniform_maximizes` for Gu's Conjecture 5.4
below order one (`0 ≤ a < 1`) with arbitrary independent input laws.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ManyAdder

open Finset Function Real
open scoped Classical

open TruthMines.Core.InformationTheory TruthMines.Core.InformationTheory.BinaryAdder

export Core.InformationTheory.BinaryAdder (sumEntropy)

def Claim.fair_entropy : Prop :=
  ∀ (h n : ℕ) {a : ℝ}, 0 ≤ a → a < 1 →
    sumEntropy a (fair h n) = n * (log (binPowers h a (1/2)) / (1-a))

/-- Gu's Conjecture 5.4 for orders below one, allowing different input laws.
There is no independence hypothesis on the coordinates within a word. -/
def Claim.uniform_maximizes : Prop :=
  ∀ {h n : ℕ} (p : Laws h n), 0 < h → ∀ {a : ℝ}, 0 ≤ a → a < 1 →
    sumEntropy a p ≤ sumEntropy a (fair h n)

end TruthMines.Results.ManyAdder

end
