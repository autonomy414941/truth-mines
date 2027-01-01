module

public import TruthMines.Core.InformationTheory.BinaryMultiplyingChannel.RateDefinitions
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Statement: Interleaving pairs and singletons on Blackwell's binary multiplying channel

Specification for `interleaving_codes` and `le_symmetricCapacity`.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.BlackwellInterleave

open Filter Real
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

/-- Every sufficiently long block admits independent uniform
messages of rate at least 0.6331358 − ε and joint error at most ε. -/
def Claim.interleaving_codes : Prop :=
  ∀ (ε : ℝ), 0 < ε →
    ∀ᶠ n : ℕ in atTop, ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
      (0.6331358 - ε) * n * log 2 ≤ log a ∧ (0.6331358 - ε) * n * log 2 ≤ log b ∧
      ∃ (f : Fin a → Fin b → Fin b) (g : Fin a → Fin b → Fin a),
        Talk n f g ∧ error f g ≤ ε

/-- Symmetric capacity of Blackwell's binary multiplying channel, in bits per use. -/
def Claim.le_symmetricCapacity : Prop :=
  0.6331358 ≤ symmetricCapacity

end TruthMines.Results.BlackwellInterleave
