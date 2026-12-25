module

public import Mathlib.Data.Finset.Sigma
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Statements for Binary 2-Gapped Deck Reconstruction

Declares nonadjacent subsequence enumeration (`choices`), the binary 2-gapped deck
(`gappedDeck`), and the quadratic reconstruction bound (`Claim.gapped_deck_reconstruction`).
-/

@[expose] public section

namespace TruthMines.Results.GappedDeck

noncomputable section

open Finset

/-- Positions preceding i with a gap of at least two, listed from nearest
to farthest. At each step any index from 0 through i−2 may be used. -/
def choices : ℕ → ℕ → Finset (List ℕ)
  | _, 0 => {[]}
  | i, j + 1 => ((range (i - 1)).sigma fun a => choices a j).image (fun p => p.1 :: p.2)

/-- Component j lists, with multiplicity, all nonadjacent subsequences
of size j+1 up to the cutoff k. The word occupies positions 0 through N.
We choose the first position i, then enumerate the remaining positions
from left to right by reflecting decreasing lists about N. -/
def gappedDeck (N k : ℕ) (x : ℕ → Bool) (j : ℕ) : Multiset (List Bool) :=
  if j < k then
    ∑ i ∈ range (N + 1), ∑ v ∈ choices (N - i) j,
      ({x i :: v.map (fun b => x (N - b))} : Multiset (List Bool))
  else 0

/-- A quadratic lower bound on collision length for the binary 2-gapped deck.
Natural subtraction truncates at zero. Length two is excluded because the words
01 and 10 have identical decks at every cutoff. -/
def Claim.gapped_deck_reconstruction : Prop :=
  ∀ {k n : ℕ} {x y : ℕ → Bool}, 3 ≤ n → 3 ≤ k →
    32 * (n - 1 - 2 * (k - 1)) ^ 2 ≤ k ^ 4 →
    gappedDeck (n - 1) k x = gappedDeck (n - 1) k y →
    ∀ i < n, x i = y i

end

end TruthMines.Results.GappedDeck
