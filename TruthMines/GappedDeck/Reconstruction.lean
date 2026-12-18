module

public import TruthMines.GappedDeck.Cards
public import TruthMines.GappedDeck.Collision

/-!
# Reconstruction from a binary gapped deck
-/

@[expose] public section

namespace TruthMines.GappedDeck

noncomputable section

open Finset Polynomial

variable {i j k l m n N a b t r : ℕ} {x y : ℕ → Bool} {d : ℕ → ℝ}

/-- Component j lists, with multiplicity, all nonadjacent subsequences
of size j+1 up to the cutoff k. The word occupies positions 0 through N.
We choose the first position i, then enumerate the remaining positions
from left to right by reflecting decreasing lists about N. -/
def gappedDeck (N k : ℕ) (x : ℕ → Bool) (j : ℕ) : Multiset (List Bool) :=
  if j < k then
    ∑ i ∈ range (N+1), ∑ v ∈ choices (N-i) j,
      ({x i :: v.map (fun b => x (N-b))} : Multiset (List Bool))
  else 0

def test (F : List Bool → ℝ) : Multiset (List Bool) →+ ℝ where
  toFun s := (s.map F).sum
  map_zero' := by simp
  map_add' s t := by simp

lemma test_deck (hj : j < k) (N : ℕ) (x : ℕ → Bool) (F : List Bool → ℝ) :
    test F (gappedDeck N k x j) = deck N 0 j x F := by
  rw [gappedDeck,ite_eq_left hj,map_sum]
  simp [map_sum,deck,choices,test]

lemma same_of_equal (h : gappedDeck N k x = gappedDeck N k y) :
    SameDeck N k x y := by
  intro j t hj F
  rw [move_all,move_all N j t y,← test_deck hj,← test_deck hj,h]

/-- A quadratic lower bound on collision length for the binary 2-gapped
deck. Natural subtraction truncates at zero. Length two is excluded
because the words 01 and 10 have identical decks at every cutoff. -/
theorem gapped_deck_reconstruction (hn : 3 ≤ n) (hk : 3 ≤ k)
    (hbound : 32*(n-1-2*(k-1))^2 ≤ k^4)
    (h : gappedDeck (n-1) k x = gappedDeck (n-1) k y) :
    ∀ i < n, x i = y i := by
  intro i hi
  by_contra he
  exact hbound.not_gt (collision (by omega) hk (same_of_equal h).moments ⟨i,by omega,he⟩)

end

end TruthMines.GappedDeck
