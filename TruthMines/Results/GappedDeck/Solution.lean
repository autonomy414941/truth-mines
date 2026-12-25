module

public import TruthMines.Results.GappedDeck.Statement
import TruthMines.Results.GappedDeck.Cards
import TruthMines.Results.GappedDeck.Collision

/-!
# Proofs for Binary 2-Gapped Deck Reconstruction
-/

namespace TruthMines.Results.GappedDeck

noncomputable section

open Finset Polynomial

private def test (F : List Bool → ℝ) : Multiset (List Bool) →+ ℝ where
  toFun s := (s.map F).sum
  map_zero' := by simp
  map_add' s t := by simp

private lemma test_singleton (F : List Bool → ℝ) (w : List Bool) :
    test F {w} = F w := by
  change (Multiset.map F {w}).sum = F w
  simp

private lemma test_deck {j k : ℕ} (hj : j < k) (N : ℕ) (x : ℕ → Bool) (F : List Bool → ℝ) :
    test F (gappedDeck N k x j) = deck N 0 j x F := by
  rw [gappedDeck, ite_eq_left hj, map_sum]
  simp [map_sum, deck, choices, test_singleton]

private lemma same_of_equal {N k : ℕ} {x y : ℕ → Bool}
    (h : gappedDeck N k x = gappedDeck N k y) :
    SameDeck N k x y := by
  intro j t hj F
  rw [move_all, move_all N j t y, ← test_deck hj, ← test_deck hj, h]

public theorem gapped_deck_reconstruction : Claim.gapped_deck_reconstruction := by
  intro k n x y hn hk hbound h i hi
  by_contra he
  exact hbound.not_gt (collision (by omega) hk (same_of_equal h).moments ⟨i, by omega, he⟩)

end

end TruthMines.Results.GappedDeck
