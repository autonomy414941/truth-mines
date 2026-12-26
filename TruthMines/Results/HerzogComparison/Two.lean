module

public import TruthMines.Results.HerzogComparison.Positive

/-!
# Two disjoint simplices

The first simplex gets the empty face. The second simplex is large
enough for its other faces to have an interval partition of the same
minimum top size. The roles will be reversed inside each special filter.
-/

@[expose] public section

namespace TruthMines.Results.HerzogComparison

open Finset Core.Combinatorics

variable {V : Type} {X Y : Finset V}

def two (X Y : Finset V) := {u | u ⊆ X ∨ u ⊆ Y}

theorem two_complex (X Y : Finset V) : Complex (two X Y) :=
  ⟨.inl (empty_subset _), fun _ ht _ hu => Or.imp (hu.trans ·) (hu.trans ·) ht⟩

theorem two_tiled [Fintype V] [DecidableEq V] (hd : Disjoint X Y)
    (hy : Y.card = 3 ^ X.card) : Tiled X.card (two X Y) := by
  rw [show two X Y = box ∅ X ∪ positive Y by
    ext t
    constructor
    · rintro (h | h)
      · exact .inl ⟨empty_subset _,h⟩
      rcases t.eq_empty_or_nonempty with ht | ht
      · exact .inl ⟨empty_subset _,ht ▸ empty_subset _⟩
      exact .inr ⟨h,ht⟩
    exact fun h => Or.imp (fun g => g.2) (fun g => g.1) h]
  refine .join (.tile _ _ (empty_subset _) le_rfl) (positive_tiled _ hy) ?_
  rintro t ht ⟨hy', x, hx⟩
  exact disjoint_left.mp hd (ht.2 hx) (hy' hx)

theorem inside_left (hd : Disjoint X Y) {s : Finset V} :
    s ∈ two X Y ∧ ¬ s ⊆ Y ↔ s ∈ positive X := by
  constructor
  · rintro ⟨h,hn⟩
    refine ⟨Or.resolve_right h hn, ?_⟩
    obtain ⟨x,hx,_⟩ := not_subset.mp hn
    exact ⟨x,hx⟩
  rintro ⟨h, x, hx⟩
  exact ⟨.inl h, fun hy => disjoint_left.mp hd (h hx) (hy hx)⟩

theorem two_sizes (n : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (X Y : Finset V), Disjoint X Y ∧ X.card = n ∧
      Y.card = 3 ^ n ∧ n ≤ Y.card := by
  let V := Fin (n + 3 ^ n)
  have he : (univ : Finset V).card = n + 3 ^ n := by simp [V]
  obtain ⟨X,hX,eX⟩ := exists_subset_card_eq (show n ≤ (univ : Finset V).card by
    rw [he]; exact Nat.le_add_right ..)
  have hY : (univ \ X).card = 3 ^ n := by rw [card_sdiff_of_subset hX, he, eX, Nat.add_sub_cancel_left]
  refine ⟨V, inferInstance, X, univ \ X, disjoint_sdiff, eX, hY, ?_⟩
  rw [hY]
  have hh (i : ℕ) : i < 3 ^ i := by
    induction i with
    | zero => decide
    | succ i ih => rw [pow_succ]; omega
  exact (hh n).le

end TruthMines.Results.HerzogComparison
