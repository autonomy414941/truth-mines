module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Card

/-!
# Statements for Additive Noise Bounds on Integer Sidon Codes

Declares integer Sidon codes (`Word`, `Sidon`) and the uniform rate upper bound
`Claim.integer_sidon_rate`.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SidonNoise

open Real

abbrev Word (q n : ℕ) := Fin n → Fin q

/-- Ordinary coordinate sums determine the unordered pair, including
pairs with equal members. -/
def Sidon {q n : ℕ} (C : Finset (Word q n)) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, ∀ d ∈ C,
    (∀ i, (a i).val + (b i).val = (c i).val + (d i).val) →
    (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- For every fixed alphabet size `q ≥ 2`, the base-`q` asymptotic rate of codes
with distinct unordered integer sums is at most `log_q(q + 0.9√q − 0.5) / 2`.
Here the exponent and its slack are given in nats. -/
def Claim.integer_sidon_rate : Prop :=
  ∀ (q : ℕ), 2 ≤ q → ∀ {ε : ℝ}, 0 < ε →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ C : Finset (Fin n → Fin q), Sidon C →
      (C.card : ℝ) ≤ exp (n * (log ((q : ℝ) + 0.9 * √(q : ℝ) - 0.5) / 2 + ε))

end TruthMines.Results.SidonNoise
