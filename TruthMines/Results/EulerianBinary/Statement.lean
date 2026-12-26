module

public import TruthMines.Core.Automata.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Ring.Parity

/-!
# Statement for the Binary Eulerian Lower Bound at Every Odd Order

Defines the explicit two-letter `n`-state Eulerian automaton `machine n` on `ZMod n` and states
`Claim.binary_eulerian_threshold`.
-/

@[expose] public section

open Finset TruthMines.Core.Automata

namespace TruthMines.Results.EulerianBinary

def machine (n : ℕ) : Automaton (ZMod n) Bool :=
  ⟨fun x b => if b then (if x = -1 then 1 else -1 - x) else
    (if x = 0 then 0 else 1 - x)⟩

/-- At every odd `n ≥ 3`, the explicit two-letter `n`-state automaton is strongly connected
and Eulerian with reset threshold `(n² - 5) / 2`. -/
def Claim.binary_eulerian_threshold : Prop :=
  ∀ (n : ℕ) [NeZero n], 3 ≤ n → Odd n →
    Fintype.card (ZMod n) = n ∧
    (machine n).IsStronglyConnected ∧
    (∀ x, #((machine n).preimage {x} [false]) +
      #((machine n).preimage {x} [true]) = 2) ∧
    (machine n).IsSynchronizing ∧ 2 * (machine n).resetThreshold + 5 = n ^ 2

end TruthMines.Results.EulerianBinary
