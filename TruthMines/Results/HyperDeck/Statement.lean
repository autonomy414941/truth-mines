module

public import TruthMines.Results.HyperTrace.Statement
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort

/-!
# Statements for reconstruction from ordinary and principal hypermatrix decks

Declares `Mask`, `ord`, `CardSet`, `layout`, `view`, `groupedDeck`, `deck`,
`principal`, `threshold`, and the headline claims `Claim.grouped_reconstruction`
and `Claim.hypermatrix_deck_reconstruction`.
-/

@[expose] public section

namespace TruthMines.Results.HyperDeck

noncomputable section

open Finset Real Filter HyperTrace

abbrev Mask := Finset ℕ

def ord (A : Mask) := A.sort (· ≤ ·)

abbrev CardSet (n k : ℕ) := ↥((range n).powersetCard k)

/-- Use each index subset in increasing order. -/
def layout : (d : ℕ) → (Fin d → Mask) → Axes d
  | 0, _ => ()
  | d+1, A => (ord (A 0), layout d (fun i => A i.succ))

/-- Assign an index set to each group and take the corresponding
ordered subarray. Axis i uses the index set assigned to group σ i. -/
def view {d m : ℕ} (σ : Fin d → Fin m) (A : Fin m → Mask) (X : Tensor d) : Tensor d :=
  restrict d (layout d (fun i => A (σ i))) X

/-- All assignments are counted once. Only the values of the
subarrays enter the multiset, omitting the index sets. -/
def groupedDeck {d m : ℕ} (n k : ℕ) (σ : Fin d → Fin m) (X : Tensor d) : Multiset (Tensor d) :=
  (univ : Finset (Fin m → CardSet n k)).val.map (fun A => view σ (fun j => (A j).val) X)

/-- The ordinary k-deck. Each of the d axes has its own k-subset. -/
def deck {d : ℕ} (n k : ℕ) (X : Tensor d) : Multiset (Tensor d) :=
  groupedDeck n k (id : Fin d → Fin d) X

/-- The principal k-deck. Every axis uses the very same k-subset. -/
def principal {d : ℕ} (n k : ℕ) (X : Tensor d) : Multiset (Tensor d) :=
  groupedDeck n k (fun _ => (0 : Fin 1)) X

def threshold (n d : ℕ) := 4*√(n:ℝ)*(log n)^(136*d)

/-- Uniform in the dimension and in the grouping of the axes. -/
def Claim.grouped_reconstruction : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, 1 ≤ d → ∀ k : ℕ, threshold n d ≤ k → k ≤ n →
    ∀ m : ℕ, ∀ σ : Fin d → Fin m, ∀ X Y, Full n d X → Full n d Y →
      groupedDeck n k σ X = groupedDeck n k σ Y → X = Y

/-- Zhong and Zhang, Problem 1. In every fixed dimension, every exponent
strictly between 1/2 and 1 works simultaneously for the ordinary and
principal decks. The explicit threshold is 4 sqrt(n) (log n)^(136d). -/
def Claim.hypermatrix_deck_reconstruction : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ {α : ℝ}, 1/2 < α → α < 1 →
    ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (k:ℝ) ≤ (n:ℝ)^α ∧
      k = ⌈threshold n d⌉₊ ∧ ∀ l : ℕ, k ≤ l → l ≤ n →
        ∀ X Y, Full n d X → Full n d Y →
          (deck n l X = deck n l Y ∨ principal n l X = principal n l Y) → X = Y

end

end TruthMines.Results.HyperDeck
