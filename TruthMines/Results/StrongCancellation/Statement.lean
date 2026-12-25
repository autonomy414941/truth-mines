module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic

/-!
# Statements for Strongly Cancellative Sets on Products of Chains

Declares strong cancellation (`Strong`), the binary-entropy primitive (`area`), the
corrected entropy summand (`corrected`), the coordinatewise cost (`cost`), the
nonuniform logarithmic bound (`Claim.bound`), and the uniform integer bound
(`Claim.strong_bound`).
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.StrongCancellation

open Finset Real

/-- Strong cancellation, with exactly the distinct triples from
Bidkhori and Huang, Definition 2.1. -/
def Strong {L : Type} [Lattice L] (C : Finset L) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, x ≠ y → x ≠ z → y ≠ z →
    x ⊓ y ≠ x ⊓ z ∧ x ⊔ y ≠ x ⊔ z

def area (x : ℝ) :=
  (x + x * negMulLog x - (1 - x) * negMulLog (1 - x)) / 2

def corrected (x : ℝ) := negMulLog x - area x

/-- An upper bound for the sum of the two conditional entropies, in nats. -/
def cost (m : ℕ) := 1 / 2 + m * corrected (1 / (m : ℝ))

/-- The alphabet-dependent bound and its comparison with the universal estimate
for possibly unequal chain sizes. -/
def Claim.bound : Prop :=
  ∀ {I : Type} [Fintype I] {m : I → ℕ} {C : Finset (∀ i, Fin (m i))},
    (∀ i, 2 ≤ m i) → Strong C → 2 ≤ C.card →
      2 * log ((C.card : ℝ) - 1) ≤ ∑ i, cost (m i) ∧
      ∑ i, cost (m i) ≤ ∑ i, (log (m i) + 1 / 2)

/-- Finite bound with no logarithms or asymptotic notation. -/
def Claim.strong_bound : Prop :=
  ∀ {m k : ℕ}, 2 ≤ m → ∀ (C : Finset (Fin k → Fin m)), Strong C →
    (C.card - 1) ^ (4 * m) * (m - 1) ^ ((m - 1) ^ 2 * k) ≤ m ^ (m ^ 2 * k)

end TruthMines.Results.StrongCancellation

end
