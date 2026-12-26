module

public import TruthMines.Results.StanleyDeficit.Spaces
public import TruthMines.Results.StanleyDeficit.Counting

/-!
# Each nonfacet top costs a free variable

A free block is contained in the top of the interval. Its size, plus
one for a strict subface of a facet, is bounded by the pure rank.
-/

@[expose] public section

namespace TruthMines.Results.StanleyDeficit

open Finset Core.Combinatorics

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  {K : Set (Finset V)} {P : Finset (Space (I × V))} {r : ℕ}

open scoped Classical in
theorem Space.cost (p : Space (I × V)) (hp : p ∈ P) (h : Decomposition K P)
    (hr : ∀ f, Facet K f → f.card = r) :
    p.free.card + (univ.filter fun i => ¬Facet K (Space.top p i)).card ≤ Fintype.card I * r := by
  classical
  rw [← sum_card_prodRow p.free, card_filter, ← sum_add_distrib, ← card_univ,
    ← Nat.nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro i _
  have hb : (prodRow p.free i).card ≤ (Space.top p i).card := card_le_card subset_union_right
  obtain ⟨hm, he⟩ := Facet.card_le_and_eq hr (Space.top_mem p h hp i)
  split <;> grind

end TruthMines.Results.StanleyDeficit
