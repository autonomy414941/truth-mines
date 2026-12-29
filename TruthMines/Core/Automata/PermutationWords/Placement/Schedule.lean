module

public import Mathlib.Data.Nat.Basic

/-!
# Finite support-elimination schedule

The natural-number bounds on the number of exceptions, support
elimination, orbit-size gap, and desired quadratic time saving.
The same schedule is used in transitive and non-transitive
permutation-word placement.
-/

@[expose] public section

namespace TruthMines.Core.Automata.PermutationWords.Placement

def allowance (K B D U : ℕ) := 4 * K * B * D * U ^ 2

def increase (K B D U : ℕ) := U + K * (U * allowance K B D U) * B

def finalSize (K B D : ℕ) : ℕ → ℕ → ℕ
  | U, 0 => U
  | U, h + 1 => finalSize K B D (increase K B D U) h

def step (r K B D a : ℕ) := a + (a * r) ^ 2 + finalSize K B D (B * a) K

def limit (r K B D : ℕ) : ℕ → ℕ
  | 0 => 1
  | i + 1 => step r K B D (limit r K B D i)

def saving (r q : ℕ) := 3 * 2 ^ r * q

def cut (r C q : ℕ) :=
  saving r q * limit r (2^r) (C*r) (saving r q) (2^r+1)

end TruthMines.Core.Automata.PermutationWords.Placement
