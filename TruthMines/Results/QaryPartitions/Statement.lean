module

public import Mathlib.InformationTheory.Hamming
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Field.Defs

/-!
# Statements for covering density one for every prime-power alphabet

Declares `minDensity` and the three headline claims `Claim.all_lengths_partitions`,
`Claim.all_lengths_coverings`, and `Claim.tendsto_minDensity` for every fixed finite
field alphabet and every fixed positive radius.
-/

@[expose] public section

namespace TruthMines.Results.QaryPartitions

open Filter Finset
open scoped Topology

/-- Minimum covering density over arbitrary codes on the given alphabet. -/
noncomputable def minDensity (A : Type) [Field A] [Fintype A] [DecidableEq A]
    (n r : ℕ) : ℝ :=
  sInf {t | ∃ C : Finset (Fin n → A),
    (∀ x, ∃ y ∈ C, hammingDist x y ≤ r) ∧
    t = (C.card : ℝ) * ↑(∑ k ∈ range (r+1), n.choose k * (Fintype.card A - 1)^k)
      / (Fintype.card A : ℝ)^n}

/-- Every sphere of exact radius r sees all colors, with the number of
colors asymptotic to the volume of the closed ball at fixed radius. -/
def Claim.all_lengths_partitions : Prop :=
  ∀ (A : Type) [Field A] [Fintype A] [DecidableEq A]
    (r : ℕ), 0 < r → ∀ (ε : ℝ), 0 < ε →
    ∀ᶠ n : ℕ in atTop, ∃ M : ℕ, ∃ color : (Fin n → A) → Fin M,
      (↑(∑ k ∈ range (r+1), n.choose k * (Fintype.card A - 1)^k) : ℝ) ≤ (1+ε) * M ∧
      ∀ x c, ∃ y, hammingDist x y = r ∧ color y = c

/-- Sharp upper density through every sufficiently large length,
for every fixed finite field alphabet and every fixed positive radius. -/
def Claim.all_lengths_coverings : Prop :=
  ∀ (A : Type) [Field A] [Fintype A] [DecidableEq A]
    (r : ℕ), 0 < r → ∀ (ε : ℝ), 0 < ε →
    ∀ᶠ n : ℕ in atTop, ∃ C : Finset (Fin n → A),
      (∀ x, ∃ y ∈ C, hammingDist x y ≤ r) ∧
      (C.card : ℝ) * ↑(∑ k ∈ range (r+1), n.choose k * (Fintype.card A - 1)^k) ≤
        (1+ε) * (Fintype.card A : ℝ)^n

/-- At every fixed positive radius over a prime-power alphabet the minimum density tends to one
as the length tends to infinity through all natural numbers. -/
def Claim.tendsto_minDensity : Prop :=
  ∀ (A : Type) [Field A] [Fintype A] [DecidableEq A]
    (r : ℕ), 0 < r →
    Tendsto (fun n => minDensity A n r) atTop (𝓝 1)

end TruthMines.Results.QaryPartitions
