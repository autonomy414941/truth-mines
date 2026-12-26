module

public import TruthMines.Core.InformationTheory.SubsetSumPacking
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Statements for upper rates of even-order binary subset-sum designs

Declares `weight`, `mass`, `bound`, and the headline theorems
`Claim.even_design_rate` and `Claim.four_design_rate`.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.EvenSums

open Finset Real
open TruthMines.Core.InformationTheory.SubsetSum

def weight {s : ℕ} (t : ℝ) (i : Grid s) : ℝ :=
  exp (t * ((s : ℝ) / 2 - (i.val - (s : ℝ)) ^ 2))

def mass (s : ℕ) (t : ℝ) := ∑ i : Grid s, weight t i

/-- Upper rate in nats, with an arbitrary nonnegative Gaussian parameter t. -/
def bound (s : ℕ) (t : ℝ) : ℝ :=
  log (base s) * log (mass s t) / ((log (base s) + log (mass s t)) * s)

/-- For every fixed even subset size 2s ≥ 4, every rate strictly above
the stated bound is eventually impossible. Each column represents one
item. Observations count the selected items in each binary test. -/
def Claim.even_design_rate : Prop :=
  ∀ {s : ℕ} {t r : ℝ}, 2 ≤ s → 0 ≤ t → bound s t < r →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (A : Type) [Fintype A] (f : A → Word n),
      Design s f → (Fintype.card A : ℝ) ≤ exp (n * r)

/-- Every sufficiently long binary code with distinct four-element subset
sums has at most 2^(0.41698915 n) messages. -/
def Claim.four_design_rate : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (A : Type) [Fintype A] (f : A → Word n),
    Design 2 f → (Fintype.card A : ℝ) ≤ exp (n * (0.41698915 * log 2))

end TruthMines.Results.EvenSums
