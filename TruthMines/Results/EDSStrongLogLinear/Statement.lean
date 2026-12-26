module

public import TruthMines.Results.EDSFixedAlphabet.Statement
public import Mathlib.Data.Nat.Log

/-!
# Statements for Strongly Connected EDS Automata Log-Linear Reset Bound
-/

@[expose] public section

namespace TruthMines.Results.EDSStrongLogLinear

open TruthMines.Core.Automata TruthMines.Results.EDSFixedAlphabet

universe u v

def StrongEDSLogLinear : Prop :=
  ∀ (Q : Type u) (α : Type v) [Fintype Q] [DecidableEq Q] [Nonempty Q] [Fintype α]
    (A : Automaton Q α),
    IsEDS ↥(transitionMonoid A) → A.IsStronglyConnected → A.IsSynchronizing →
      A.resetThreshold ≤ 2 * (Fintype.card Q - 1) * Nat.clog 2 (Fintype.card Q)

def Claim.strong_reset_threshold : Prop := StrongEDSLogLinear.{u, v}

end TruthMines.Results.EDSStrongLogLinear
