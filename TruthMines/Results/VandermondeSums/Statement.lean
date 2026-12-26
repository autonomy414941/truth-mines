module

public import TruthMines.Core.InformationTheory.SubsetSumPacking
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Sqrt

/-!
# Statements for multi-band Vandermonde suffix kernels on binary subset-sum designs

Declares `vandermondeEvenBound`, `vandermondeOddBound`, and the headline theorems
`Claim.even_vandermonde_rate`, `Claim.even_tests_vandermonde_rate`,
`Claim.odd_vandermonde_rate`, `Claim.six_design_rate`, `Claim.eight_design_rate`,
`Claim.ten_design_rate`, `Claim.fifteen_tests_rate`, and `Claim.tests_asymptotic_rate`.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.VandermondeSums

open Real
open TruthMines.Core.InformationTheory.SubsetSum

/-- Closed-form multi-band Vandermonde upper rate in nats for even subset sizes `2s`. -/
def vandermondeEvenBound (s m : ℕ) : ℝ :=
  max (log (base s) * log (base m) /
        ((s : ℝ) * (log (base s) + 2 * log (base m) - log (base (s + m)))))
    ((log (base (s + m)) - log (base m)) / (s : ℝ))

/-- Closed-form multi-band Vandermonde upper rate in nats for odd subset sizes `2s - 1`. -/
def vandermondeOddBound (s m : ℕ) : ℝ :=
  max (log (base s) * log (base m) /
        (((s : ℝ) - 1) * log (base s) + (2 * (s : ℝ) - 1) * log (base m) -
          ((s : ℝ) - 1) * log (base (s + m))))
    ((log (base (s + m)) - log (base m)) / (s : ℝ))

/-- Multi-band Vandermonde rate upper bound for even-order subset-sum designs (`2s ≥ 4`). -/
def Claim.even_vandermonde_rate : Prop :=
  ∀ {s m : ℕ} {r : ℝ}, 2 ≤ s → 1 ≤ m → vandermondeEvenBound s m < r →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (A : Type) [Fintype A] (f : A → Word n),
      Design s f → (Fintype.card A : ℝ) ≤ exp ((n : ℝ) * r)

def Claim.even_tests_vandermonde_rate : Prop :=
  ∀ {s m : ℕ} {r : ℝ}, 2 ≤ s → 1 ≤ m → vandermondeEvenBound s m < r →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (A : Type) [Fintype A] (f : A → Word n),
      Tests (2 * s) f → (Fintype.card A : ℝ) ≤ exp ((n : ℝ) * r)

/-- Multi-band Vandermonde rate upper bound for odd-order subset-sum designs (`2s - 1 ≥ 3`). -/
def Claim.odd_vandermonde_rate : Prop :=
  ∀ {s m : ℕ} {r : ℝ}, 2 ≤ s → 1 ≤ m → vandermondeOddBound s m < r →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (A : Type) [Fintype A] (f : A → Word n),
      Tests (2 * s - 1) f → (Fintype.card A : ℝ) ≤ exp ((n : ℝ) * r)

/-- Binary 6-subset-sum designs have asymptotic rate at most `0.30949` bits per coordinate. -/
def Claim.six_design_rate : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (A : Type) [Fintype A] (f : A → Word n),
    Design 3 f → (Fintype.card A : ℝ) ≤ exp ((n : ℝ) * (0.30949 * log 2))

/-- Binary 8-subset-sum designs have asymptotic rate at most `0.255681` bits per coordinate. -/
def Claim.eight_design_rate : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (A : Type) [Fintype A] (f : A → Word n),
    Design 4 f → (Fintype.card A : ℝ) ≤ exp ((n : ℝ) * (0.255681 * log 2))

/-- Binary 10-subset-sum designs have asymptotic rate at most `0.220373` bits per coordinate. -/
def Claim.ten_design_rate : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (A : Type) [Fintype A] (f : A → Word n),
    Design 5 f → (Fintype.card A : ℝ) ≤ exp ((n : ℝ) * (0.220373 * log 2))

/-- Binary 15-subset-sum designs have asymptotic rate at most `0.16507` bits per coordinate. -/
def Claim.fifteen_tests_rate : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (A : Type) [Fintype A] (f : A → Word n),
    Tests 15 f → (Fintype.card A : ℝ) ≤ exp ((n : ℝ) * (0.16507 * log 2))

/-- Unified all-order asymptotic rate upper bound for binary `h`-subset-sum designs (`h ≥ 3`),
eliminating the `+1` constant of the classical binomial Shannon-entropy bound. -/
def Claim.tests_asymptotic_rate : Prop :=
  ∀ {h : ℕ} {r : ℝ}, 3 ≤ h →
    (log (π * (h : ℝ) / 2) + 3 / √(h : ℝ)) / (2 * (h : ℝ)) < r →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (A : Type) [Fintype A] (f : A → Word n),
      Tests h f → (Fintype.card A : ℝ) ≤ exp ((n : ℝ) * r)

end TruthMines.Results.VandermondeSums
