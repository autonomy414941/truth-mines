module

public import TruthMines.Core.InformationTheory.SubsetSumPacking
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Statements for discrete cosine kernels and odd-order binary subset-sum designs

Declares `rCos`, `LCos`, `betaCos`, `tilt`, `SCos`, `oddCosineBound`,
and the headline theorems `Claim.odd_cosine_rate` and `Claim.five_design_rate`.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.OddCosine

open Real
open TruthMines.Core.InformationTheory.SubsetSum

def rCos (s : ℕ) : ℝ :=
  1 / (2 * Real.cos (π / (s + 2 : ℕ)))

def LCos (s : ℕ) : ℝ :=
  1 + 2 * (s : ℝ) * rCos s / ((s : ℝ) + 1)

def betaCos (s : ℕ) : ℝ :=
  ((s : ℝ) - 1) * rCos s / ((s : ℝ) + 1 + 2 * (s : ℝ) * rCos s)

def tilt (s : ℕ) : ℝ :=
  log (((s : ℝ) + 1) / ((s : ℝ) - 1))

def SCos (s : ℕ) : ℝ :=
  log (LCos s) + betaCos s * tilt s

/-- Closed-form upper rate in nats for odd-order `(2s - 1)`-subset-sum designs obtained
from the `(s + 2)`-point discrete cosine phase distribution, taking the maximum of the
interior prefix-suffix balance rate and the pure cosine-suffix corner (`a = 0`, `b = n`). -/
def oddCosineBound (s : ℕ) : ℝ :=
  max (log (base s) * SCos s / ((s : ℝ) * SCos s + ((s : ℝ) - 1) * log (LCos s)))
    ((log (base s) - log (LCos s)) / (s : ℝ))

/-- Every family of binary `(2s - 1)`-subset-sum designs (`s ≥ 2`) has asymptotic
cardinality at most `exp (n * r)` for every `r > oddCosineBound s`. -/
def Claim.odd_cosine_rate : Prop :=
  ∀ {s : ℕ} {r : ℝ}, 2 ≤ s → oddCosineBound s < r →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (A : Type) [Fintype A] (f : A → Word n),
      Tests (2 * s - 1) f → (Fintype.card A : ℝ) ≤ exp ((n : ℝ) * r)

/-- Distinguishing all five-element subsets of a binary code by their coordinatewise
integer sums forces an asymptotic rate at most `0.356262` bits per coordinate. -/
def Claim.five_design_rate : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (A : Type) [Fintype A] (f : A → Word n),
    Tests 5 f → (Fintype.card A : ℝ) ≤ exp ((n : ℝ) * (0.356262 * log 2))

end TruthMines.Results.OddCosine
