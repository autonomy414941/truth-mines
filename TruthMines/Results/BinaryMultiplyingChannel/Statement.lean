module

public import TruthMines.Core.InformationTheory.BinaryMultiplyingChannel
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Statement: Sending 0.631837 bits each way on Blackwell's binary multiplying channel

Specification for `symmetric_rate`, along with the shared `Code`, `mass`, and `Labels`
definitions used across the binary multiplying channel packages.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC

open Finset Filter
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

abbrev mass (Ω : Type) [Fintype Ω] : ℝ := Fintype.card Ω

structure Labels where
  type : Type
  finite : Fintype type
  inhabited : Nonempty type

attribute [instance] Labels.finite Labels.inhabited

/-- Both senders have `m` independent uniform message bits. -/
def Code (m k : ℕ) (ε : ℝ) : Prop :=
  ∃ p q : Word Bool m → Word Bool m → Word Bool m, Talk k p q ∧ error p q ≤ ε

end TruthMines.BMC

namespace TruthMines.Results.BinaryMultiplyingChannel

open Filter TruthMines.BMC

/-- At least 0.631837 bits per channel use in each direction on Blackwell's
binary multiplying channel, with arbitrarily small joint average error. -/
def Claim.symmetric_rate : Prop :=
  ∀ (ε : ℝ), 0 < ε →
    ∀ᶠ m : ℕ in atTop, ∃ k : ℕ, (k : ℝ) * (631837 / 1000000) ≤ m ∧ Code m k ε

end TruthMines.Results.BinaryMultiplyingChannel
