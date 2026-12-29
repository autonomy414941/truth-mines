module

public import Mathlib.InformationTheory.Hamming
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.ZMod.Defs

/-!
# Statements for optimal binary coverings at every length

Declares `minDensity` and the three headline claims `Claim.all_lengths_partitions`,
`Claim.all_lengths_coverings`, and `Claim.tendsto_minDensity` resolving
Krivelevich–Sudakov–Vu Conjecture 1.1 / Green Problem 40 for arbitrary centers
through all sufficiently large lengths.
-/

@[expose] public section

namespace TruthMines.Results.HypercubePartitions

open Filter Finset
open scoped Topology

/-- Minimum covering density of radius-`r` Hamming balls over arbitrary codes
in the binary hypercube `{0, 1}^n`. -/
noncomputable def minDensity (n r : ℕ) : ℝ :=
  sInf {t | ∃ C : Finset (Fin n → ZMod 2),
    (∀ x, ∃ y ∈ C, hammingDist x y ≤ r) ∧
    t = (C.card : ℝ) * ↑(∑ k ∈ range (r+1), n.choose k) / 2^n}

/-- At every sufficiently large binary length there is a coloring in which
each sphere of radius exactly `r` sees every color. The number of colors
matches even the volume bound for the closed ball up to any fixed loss. -/
def Claim.all_lengths_partitions : Prop :=
  ∀ (r : ℕ), 0 < r → ∀ (ε : ℝ), 0 < ε →
    ∀ᶠ n : ℕ in atTop, ∃ M : ℕ, ∃ color : (Fin n → ZMod 2) → Fin M,
      (↑(∑ k ∈ range (r+1), n.choose k) : ℝ) ≤ (1+ε) * M ∧
      ∀ x c, ∃ y, hammingDist x y = r ∧ color y = c

/-- The all-length upper bound for binary covering density
at every fixed positive radius, allowing arbitrary sets of centers. -/
def Claim.all_lengths_coverings : Prop :=
  ∀ (r : ℕ), 0 < r → ∀ (ε : ℝ), 0 < ε →
    ∀ᶠ n : ℕ in atTop, ∃ C : Finset (Fin n → ZMod 2),
      (∀ x, ∃ y ∈ C, hammingDist x y ≤ r) ∧
      (C.card : ℝ) * ↑(∑ k ∈ range (r+1), n.choose k) ≤ (1+ε) * 2^n

/-- At every fixed positive radius the minimum binary covering density tends to one
as the length tends to infinity through all natural numbers. -/
def Claim.tendsto_minDensity : Prop :=
  ∀ (r : ℕ), 0 < r → Tendsto (fun n => minDensity n r) atTop (𝓝 1)

end TruthMines.Results.HypercubePartitions
