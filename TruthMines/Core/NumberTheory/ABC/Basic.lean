-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Identify the radical with Mathlib's definition.
module

public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace TruthMines.Core.NumberTheory.ABC

/-- The product of the distinct prime divisors. Only positive arguments
are used in the classical abc conjecture. -/
def radical (n : ℕ) : ℕ := n.primeFactors.prod id

/-- Identification with Mathlib's radical in the natural numbers. -/
theorem radical_eq (n : ℕ) : radical n = UniqueFactorizationMonoid.radical n :=
  (Nat.radical_eq_prod_primeFactors (n := n)).symm

/-- Theorem A for ordinary positive integers, with one constant per
positive real exponent increment. -/
def Conjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
    ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ K * (radical (a * b * c) : ℝ) ^ (1 + ε)

end TruthMines.Core.NumberTheory.ABC
