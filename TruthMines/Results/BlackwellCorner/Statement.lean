module

public import TruthMines.Results.BinaryMultiplyingChannel.Statement
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Statement: Feedback gain near a one-way corner of Blackwell's binary multiplying channel

Specification for `corner_lower`, along with `size` and the operational `Rates` predicate.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Corner

open Filter Real
open scoped Classical
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

def size (L : Labels) := log (mass L.type)

/-- Two independent, uniform messages, both recovered with vanishing
joint error. For each block size the number of uses is fixed in advance. -/
def Rates (a b t : ℝ) : Prop :=
  ∀ u : ℝ, t < u → ∀ l : ℝ, l < a → ∀ r : ℝ, r < b → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop, ∃ (L R : Labels) (k : ℕ)
      (f : L.type → R.type → R.type) (g : L.type → R.type → L.type),
      (n : ℝ) * l ≤ size L ∧ (n : ℝ) * r ≤ size R ∧ (k : ℝ) ≤ n * u ∧
        Talk k f g ∧ error f g ≤ ε

end TruthMines.BMC.Corner

namespace TruthMines.Results.BlackwellCorner

open Real TruthMines.BMC.Corner

/-- At reverse rate 1−d in bits, a coefficient arbitrarily close to
1/8 in nats (1/(8 log 2) in bits) is achievable for all small d. -/
def Claim.corner_lower : Prop :=
  ∀ {c : ℝ}, c < 1/8 →
    ∃ δ : ℝ, 0 < δ ∧ ∀ d : ℝ, 0 < d → d < δ →
      Rates (binEntropy d / 2 + c * d * √d) ((1-d)*log 2) 1

end TruthMines.Results.BlackwellCorner
