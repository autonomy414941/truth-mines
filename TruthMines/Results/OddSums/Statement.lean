module

public import TruthMines.Core.InformationTheory.SubsetSumPacking
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Statements for upper rates of odd-order binary subset-sum designs

Declares `centered`, `square`, `meanCost`, `edge`, `budget`, `oddBound`,
and the headline theorems `Claim.odd_design_rate` and `Claim.three_design_rate`.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.OddSums

open Finset Real
open TruthMines.Core.InformationTheory.SubsetSum

def centered {s : ℕ} (d : Count s) := 2 * (d.val : ℝ) - ((2 * s - 1 : ℕ) : ℝ)

def square {s : ℕ} (i : Count s) := (centered i / 2) ^ 2

def meanCost (s : ℕ) := ((2 * s - 1 : ℕ) : ℝ) / 4

def edge {s : ℕ} (t : ℝ) (i : Count s) := exp (t * (meanCost s - square i))

def budget (s : ℕ) (t : ℝ) := ∑ i : Count s, edge t i

/-- Upper rate in nats for identifying any 2s−1 defective items from
nonadaptive tests that report ordinary integer counts. -/
def oddBound (s : ℕ) (t : ℝ) :=
  log (base s) * log (budget s t) /
    (s * log (budget s t) + ((s : ℝ) - 1) * log (base s))

def Claim.odd_design_rate : Prop :=
  ∀ {s : ℕ} {t r : ℝ}, 2 ≤ s → 0 ≤ t → oddBound s t < r →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (A : Type) [Fintype A] (f : A → Word n),
      Tests (2 * s - 1) f → (Fintype.card A : ℝ) ≤ exp (n * r)

/-- Every length-n binary counting design identifying all three-element
subsets has at most 2^(0.50877991 n) items for all sufficiently large n. -/
def Claim.three_design_rate : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (A : Type) [Fintype A] (f : A → Word n),
    Tests 3 f → (Fintype.card A : ℝ) ≤ exp (n * (0.50877991 * log 2))

end TruthMines.Results.OddSums
