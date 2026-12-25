module

public import TruthMines.Core.Automata.Basic

/-!
# Claim for `k`-Avoiding Word Lower Bounds in Binary Synchronizing Automata

Declares `Claim.binary_family`: for every `1 ≤ k` and `k + 3 ≤ n`, there exists a strongly
connected synchronizing binary DFA on `Fin n` and an avoidable subset `S` of cardinality `k`
requiring at least `k * (3 * ((n - k - 1) / 2) + 2)` letters to avoid.
-/

@[expose] public section

open Finset TruthMines.Core.Automata

namespace TruthMines.Results.AvoidingLower

/-- A binary strongly connected synchronizing example at every admissible size.
The quantified avoiding word ensures the lower bound is nonvacuous. -/
def Claim.binary_family : Prop :=
  ∀ (n k : ℕ), 1 ≤ k → k + 3 ≤ n →
    ∃ (A : Automaton (Fin n) Bool) (S : Finset (Fin n)),
      A.IsStronglyConnected ∧ A.IsSynchronizing ∧ #S = k ∧
      (∃ w, Disjoint (A.image univ w) S) ∧
      ∀ w, Disjoint (A.image univ w) S → k * (3 * ((n - k - 1) / 2) + 2) ≤ w.length

end TruthMines.Results.AvoidingLower
