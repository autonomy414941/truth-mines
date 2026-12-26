module

public import TruthMines.Core.Automata.Basic
public import TruthMines.Results.EulerianBinary.Statement
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Ring.Parity

/-!
# Statements for Binary Eulerian Synchronization at Every Even Order

Defines the rotated automaton family `rot`, parameter predicate `Parameters`, and even-order
specialization `choice` / `exampleAt`, together with `Claim.rotation_threshold` and
`Claim.even_eulerian_threshold`.
-/

@[expose] public section

open Finset TruthMines.Core.Automata
open TruthMines.Results.EulerianBinary (machine)

namespace TruthMines.Results.EulerianRotation

def shift {n : ℕ} (s : ZMod n) (b : Bool) := if b then s + 2 else 0

def rot {n : ℕ} (s : ZMod n) : Automaton (ZMod n) Bool :=
  ⟨fun x b => (machine n).step (x - shift s b) b⟩

structure Parameters {n : ℕ} (s : ZMod n) (u : ℕ) : Prop where
  inv : s * u = 1
  pos : 1 ≤ u
  size : 2 * u + 2 ≤ n

def choice (n : ℕ) := if n % 4 = 0 then n / 2 - 1 else n / 2 - 2

def exampleAt (n : ℕ) : Automaton (ZMod n) Bool := rot ((choice n : ZMod n)⁻¹)

/-- Exact threshold as a function of the inverse rotation `u`. -/
def Claim.rotation_threshold : Prop :=
  ∀ {n u : ℕ} [NeZero n] {s : ZMod n}, Parameters s u →
    (rot s).IsStronglyConnected ∧
    (∀ x, #((rot s).preimage {x} [false]) + #((rot s).preimage {x} [true]) = 2) ∧
    (rot s).IsSynchronizing ∧
    ((rot s).resetThreshold : ℤ) + 3 = 2 * ((u : ℤ) + 1) * ((n : ℤ) - u - 1)

/-- At every even `n ≥ 4`, explicit binary Eulerian examples reach `n²/2 - 3` for `n` divisible
by four and `n²/2 - 5` otherwise. -/
def Claim.even_eulerian_threshold : Prop :=
  ∀ (n : ℕ) [NeZero n], 4 ≤ n → Even n →
    Fintype.card (ZMod n) = n ∧
    (exampleAt n).IsStronglyConnected ∧
    (∀ x, #((exampleAt n).preimage {x} [false]) +
      #((exampleAt n).preimage {x} [true]) = 2) ∧
    (exampleAt n).IsSynchronizing ∧
    2 * (exampleAt n).resetThreshold + (if n % 4 = 0 then 6 else 10) = n ^ 2

end TruthMines.Results.EulerianRotation
