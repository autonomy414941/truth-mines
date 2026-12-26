module

public import TruthMines.Results.Composition.Statement
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Statements for all-order Vandermonde bounds on the compositional channel

Declares `compEvenBound`, `compOddBound`, `vandermondeBand`, `compVandermondeRate`,
and the headline theorems `Claim.even_compositional_vandermonde_rate`,
`Claim.odd_compositional_vandermonde_rate`, `Claim.compositional_vandermonde_rate`,
`Claim.benchmark_asymptotic_lower`, `Claim.compVandermondeRate_asymptotic`,
`Claim.compVandermondeRate_beats_benchmark`, and `Claim.separates_rate_below_benchmark`.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.CompositionVandermonde

open Real Filter
open scoped Topology
open TruthMines.Results.Composition

/-- Closed-form multi-band Vandermonde upper rate in nats for even orders `h = 2s`. -/
def compEvenBound (q s m : ℕ) : ℝ :=
  max (log (inverseChance q s) * log (inverseChance q m) /
        ((s : ℝ) *
          (log (inverseChance q s) + 2 * log (inverseChance q m) -
            log (inverseChance q (s + m)))))
    ((log (inverseChance q (s + m)) - log (inverseChance q m)) / (s : ℝ))

/-- Closed-form multi-band Vandermonde upper rate in nats for odd orders `h = 2s - 1`. -/
def compOddBound (q s m : ℕ) : ℝ :=
  max (log (inverseChance q s) * log (inverseChance q m) /
        (((s : ℝ) - 1) * log (inverseChance q s) +
          (2 * (s : ℝ) - 1) * log (inverseChance q m) -
          ((s : ℝ) - 1) * log (inverseChance q (s + m))))
    ((log (inverseChance q (s + m)) - log (inverseChance q m)) / (s : ℝ))

/-- Explicit suffix band `m(s) = (⌊√s⌋ + 1) · (⌊s^(1/4)⌋ + 1) ≍ s^(3/4)`. -/
def vandermondeBand (s : ℕ) : ℕ :=
  (Nat.sqrt s + 1) * (Nat.sqrt (Nat.sqrt s) + 1)

/-- Unified all-order (even and odd `h`) multi-band Vandermonde upper rate in nats. -/
def compVandermondeRate (q h : ℕ) : ℝ :=
  if h % 2 = 0 then
    compEvenBound q (h / 2) (vandermondeBand (h / 2))
  else
    compOddBound q ((h + 1) / 2) (vandermondeBand ((h + 1) / 2))

/-- Multi-band Vandermonde rate upper bound for even-order `q`-ary B–MAC codes (`2s ≥ 4`). -/
def Claim.even_compositional_vandermonde_rate : Prop :=
  ∀ {q s m : ℕ} {r : ℝ},
    2 ≤ q → 2 ≤ s → 1 ≤ m → compEvenBound q s m < r →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (A : Type) [Fintype A] (f : A → Column q n),
      Separates (2 * s) f → (Fintype.card A : ℝ) ≤ exp ((n : ℝ) * r)

/-- Multi-band Vandermonde rate upper bound for odd-order `q`-ary B–MAC codes (`2s - 1 ≥ 3`). -/
def Claim.odd_compositional_vandermonde_rate : Prop :=
  ∀ {q s m : ℕ} {r : ℝ},
    2 ≤ q → 2 ≤ s → 1 ≤ m → compOddBound q s m < r →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (A : Type) [Fintype A] (f : A → Column q n),
      Separates (2 * s - 1) f → (Fintype.card A : ℝ) ≤ exp ((n : ℝ) * r)

/-- All-order rate upper bound for `h`-separable `q`-ary B–MAC codes (`q ≥ 2`, `h ≥ 3`). -/
def Claim.compositional_vandermonde_rate : Prop :=
  ∀ {q h : ℕ} {r : ℝ},
    2 ≤ q → 3 ≤ h → compVandermondeRate q h < r →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (A : Type) [Fintype A] (f : A → Column q n),
      Separates h f → (Fintype.card A : ℝ) ≤ exp ((n : ℝ) * r)

/-- Fixed-`q`, large-`h` asymptotic lower bound for D'yachkov, Polyanskii, Shchukin and
Vorobyev's multinomial Shannon-entropy benchmark `Composition.benchmark q h`. -/
def Claim.benchmark_asymptotic_lower : Prop :=
  ∀ {q : ℕ}, 2 ≤ q → ∀ {ε : ℝ}, 0 < ε →
    ∃ H₀ : ℕ, ∀ h : ℕ, H₀ ≤ h →
      (((q : ℝ) - 1) * log (2 * π * (h : ℝ) / (q : ℝ)) - log (q : ℝ) +
        ((q : ℝ) - 1) - ε) / (2 * (h : ℝ)) ≤ benchmark q h

/-- Fixed-`q`, all-order (`h → ∞`, both even and odd) Local-CLT asymptotic for
`compVandermondeRate q h`, eliminating the `+(q - 1) / (2 h)` second-order additive constant
of D'yachkov, Polyanskii, Shchukin and Vorobyev's multinomial entropy benchmark
`Composition.benchmark q h` while matching its leading `(q - 1) ln h / (2 h)` term. -/
def Claim.compVandermondeRate_asymptotic : Prop :=
  ∀ {q : ℕ}, 2 ≤ q →
    Tendsto (fun h : ℕ ↦
      2 * (h : ℝ) * compVandermondeRate q h -
        (((q : ℝ) - 1) * log (2 * π * (h : ℝ) / (q : ℝ)) - log (q : ℝ)))
      atTop (𝓝 0)

/-- At every fixed alphabet size `q ≥ 2` (with `q ≥ 3` extending the binary `q = 2` result of
`VandermondeSums.tests_asymptotic_rate`), `compVandermondeRate q h` improves the second-order
`O(1 / h)` term of D'yachkov, Polyanskii, Shchukin and Vorobyev's multinomial Shannon-entropy
benchmark `Composition.benchmark q h` by `((q - 1) - ε) / (2 h)` for all sufficiently large `h`
(both even and odd). -/
def Claim.compVandermondeRate_beats_benchmark : Prop :=
  ∀ {q : ℕ}, 2 ≤ q → ∀ {ε : ℝ}, 0 < ε →
    ∃ H₀ : ℕ, ∀ h : ℕ, H₀ ≤ h →
      compVandermondeRate q h + (((q : ℝ) - 1) - ε) / (2 * (h : ℝ)) ≤ benchmark q h

/-- Fixed-`q`, all-order second-order separation below `Composition.benchmark q h`: for every fixed
alphabet size `q ≥ 2` and `ε > 0`, for all sufficiently large orders `h` (even or odd), there
exists a strict asymptotic upper rate `r` for `h`-separable `q`-ary B–MAC codes lying at least
`((q - 1) - ε) / (2 h)` nats per test below D'yachkov, Polyanskii, Shchukin and Vorobyev's
multinomial entropy benchmark `Composition.benchmark q h`. -/
def Claim.separates_rate_below_benchmark : Prop :=
  ∀ {q : ℕ}, 2 ≤ q → ∀ {ε : ℝ}, 0 < ε →
    ∃ H₀ : ℕ, ∀ h : ℕ, H₀ ≤ h →
      ∃ r : ℝ, r + (((q : ℝ) - 1) - ε) / (2 * (h : ℝ)) ≤ benchmark q h ∧
        ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (A : Type) [Fintype A] (f : A → Column q n),
          Separates h f → (Fintype.card A : ℝ) ≤ exp ((n : ℝ) * r)

end TruthMines.Results.CompositionVandermonde
