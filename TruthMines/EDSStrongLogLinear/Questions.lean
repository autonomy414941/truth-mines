module

public import TruthMines.EDSFixedAlphabet.Questions
public import Mathlib.Data.Nat.Log

/-! The exact strong EDS reset bound, proved in Main.lean. -/

@[expose] public section

namespace TruthMines.EDSStrongLogLinear

open TruthMines.Core.Automata TruthMines.EDSFixedAlphabet

universe u v

def StrongEDSLogLinear : Prop :=
  ∀ (Q : Type u) (α : Type v) [Fintype Q] [DecidableEq Q] [Nonempty Q] [Fintype α]
    (A : Automaton Q α),
    IsEDS ↥(transitionMonoid A) → A.IsStronglyConnected → A.IsSynchronizing →
      A.resetThreshold ≤ 2*(Fintype.card Q-1)*Nat.clog 2 (Fintype.card Q)

end TruthMines.EDSStrongLogLinear
