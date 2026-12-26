module

public import TruthMines.Core.InformationTheory.BinaryAdder
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Statements for the binary Sidon upper bound

Declares `Word`, `IsSidon`, and the headline theorem `Claim.binary_sidon_bound`.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.BinarySidon

open Real

abbrev Word := Core.InformationTheory.BinaryAdder.Word

/-- Distinct unordered pairs, with repetition allowed, have distinct
coordinatewise integer sums. In particular no reduction modulo 2 is made. -/
def IsSidon {n : ℕ} (C : Finset (Word n)) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, ∀ d ∈ C,
    (∀ i, (a i).toNat + (b i).toNat = (c i).toNat + (d i).toNat) →
      (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- Every sufficiently long binary Sidon code has size at most
2^(0.5747235 n). The threshold is uniform over all codes and all weights. -/
def Claim.binary_sidon_bound : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ C : Finset (Fin n → Bool), IsSidon C →
    (C.card : ℝ) ≤ exp (0.5747235 * n * log 2)

end TruthMines.Results.BinarySidon
