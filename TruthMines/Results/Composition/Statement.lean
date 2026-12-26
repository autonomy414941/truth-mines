module

public import TruthMines.Core.InformationTheory.SubsetSumFourier
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Statements for separable codes on the compositional channel

Declares `Column`, `Separates`, `tally`, `half`, `balanced`, `ties`,
`inverseChance`, `fiber`, `histograms`, `likelihood`, `benchmark`,
`displacement`, `normSq`, `variance`, `price`, `partition`, `bound`,
and the headline theorems `Claim.compositional_rate` and `Claim.compositional_gap`.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.Composition

open Finset Function Real
open scoped Classical
open TruthMines.Core.InformationTheory.SubsetSum

abbrev Column (q n : ℕ) := Fin n → Fin q

/-- A test records the multiplicity of each letter among the h selected
items. Require distinct vectors of histograms for distinct h-subsets. -/
def Separates {A : Type} {q n : ℕ} (h : ℕ) (f : A → Column q n) : Prop :=
  ∀ S T : Finset A, S.card = h → T.card = h →
    (∀ i c, ∑ x ∈ S, (if f x i = c then 1 else 0 : ℕ) =
      ∑ x ∈ T, (if f x i = c then 1 else 0 : ℕ)) → S = T

def tally {q s : ℕ} (w : Fin s → Fin q) (c : Fin q) : ℕ := ∑ j, if w j = c then 1 else 0

def half {q s : ℕ} (v : Tuple s (Fin q)) (d : Bool) : Fin s → Fin q := fun j ↦ v (d, j)

def balanced {q s : ℕ} (v : Tuple s (Fin q)) := tally (half v true) = tally (half v false)

def ties (q s : ℕ) := (univ : Finset (Tuple s (Fin q))).filter balanced

/-- Reciprocal of the probability of equal histograms in two independent
batches of s uniform symbols. -/
def inverseChance (q s : ℕ) := (q : ℝ) ^ (2 * s) / (ties q s).card

def fiber {q : ℕ} (s : ℕ) (u : Fin q → ℕ) :=
  (univ : Finset (Fin s → Fin q)).filter (fun w ↦ tally w = u)

def histograms (q s : ℕ) := (univ : Finset (Fin s → Fin q)).image tally

def likelihood {q : ℕ} (s : ℕ) (u : Fin q → ℕ) :=
  ((fiber s u).card : ℝ) / (q : ℝ) ^ s

def benchmark (q s : ℕ) :=
  (∑ u ∈ histograms q s, negMulLog (likelihood s u)) / s

def displacement {q s : ℕ} (z : Fin q → Grid s) (c : Fin q) := ((z c).val : ℝ) - s

def normSq {q s : ℕ} (z : Fin q → Grid s) := ∑ c, displacement z c ^ 2

def variance (q s : ℕ) := 2 * (s : ℝ) * (1 - 1 / q)

def price {q s : ℕ} (t : ℝ) (z : Fin q → Grid s) :=
  if ∑ c, displacement z c = 0 then exp (t * (variance q s - normSq z)) else 0

def partition (q s : ℕ) (t : ℝ) := ∑ z : Fin q → Grid s, price t z

def bound (q s : ℕ) (t : ℝ) :=
  log (inverseChance q s) * log (partition q s t) /
    ((log (inverseChance q s) + log (partition q s t)) * s)

/-- For every even number 2s ≥ 4 of active items and every alphabet
size q ≥ 2, all rates above the stated bound in nats are impossible. -/
def Claim.compositional_rate : Prop :=
  ∀ {q s : ℕ} {t r : ℝ}, 2 ≤ q → 2 ≤ s → 0 ≤ t → bound q s t < r →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (A : Type) [Fintype A] (f : A → Column q n),
      Separates (2 * s) f → (Fintype.card A : ℝ) ≤ exp (n * r)

/-- At every alphabet size q ≥ 10000 the per-test entropy bound at
order 2q exceeds 0.80 nats, but the code rate is at most 0.74 nats. -/
def Claim.compositional_gap : Prop :=
  ∀ {q : ℕ}, 10000 ≤ q →
    0.80 < benchmark q (2 * q) ∧
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (A : Type) [Fintype A] (f : A → Column q n),
      Separates (2 * q) f → (Fintype.card A : ℝ) ≤ exp (n * 0.74)

end TruthMines.Results.Composition
