module

public import TruthMines.Results.HerzogComparison.Tiling

/-!
# Adjoining a disjoint set of sites

The sites in the new block may either be required or free. In both
cases they contribute to the size of every interval top.
-/

@[expose] public section

namespace TruthMines.Results.HerzogComparison

open Finset

variable {V : Type} [DecidableEq V] {K : Set (Finset V)} {r : ℕ}

def frame (a b c : Finset V) (K : Set (Finset V)) :=
  {u | u ⊆ a ∪ b ∧ c ⊆ u ∧ u ∩ a ∈ K}

theorem Tiled.frame (h : Tiled r K) {a b c : Finset V}
    (hs : ∀ s ∈ K, s ⊆ a) (hd : Disjoint a b) (hc : c ⊆ b) :
    Tiled (r + b.card) (HerzogComparison.frame a b c K) := by
  induction h with
  | empty =>
    rw [show HerzogComparison.frame a b c ∅ = ∅ by ext; simp [HerzogComparison.frame]]
    exact .empty
  | tile l u hlu hr =>
    have hu := hs u ⟨hlu, Subset.rfl⟩
    rw [show HerzogComparison.frame a b c (box l u) = box (l ∪ c) (u ∪ b) by
      ext t
      constructor
      · rintro ⟨ht, ht', hl, he⟩
        refine ⟨union_subset (hl.trans inter_subset_left) ht', ?_⟩
        intro x hx
        rcases mem_union.mp (ht hx) with ha | hb
        · exact mem_union_left _ (he (mem_inter.mpr ⟨hx, ha⟩))
        exact mem_union_right _ hb
      rintro ⟨hl, ht⟩
      refine ⟨ht.trans (union_subset_union hu Subset.rfl), subset_union_right.trans hl, ?_, ?_⟩
      · exact subset_inter (subset_union_left.trans hl) (hlu.trans hu)
      intro x hx
      obtain ⟨he, ha⟩ := mem_inter.mp hx
      exact (mem_union.mp (ht he)).resolve_right (disjoint_left.mp hd ha)]
    refine .tile _ _ (union_subset_union hlu hc) ?_
    rw [card_union_of_disjoint (Disjoint.mono_left hu hd)]
    exact Nat.add_le_add_right hr _
  | @join A D _ _ hdis ih jh =>
    rw [show HerzogComparison.frame a b c (A ∪ D) =
        HerzogComparison.frame a b c A ∪ HerzogComparison.frame a b c D by
      ext
      simp only [HerzogComparison.frame, Set.mem_ofPred, Set.mem_union]
      tauto]
    exact .join (ih fun s h => hs s (.inl h)) (jh fun s h => hs s (.inr h))
      (fun _ x y => hdis _ x.2.2 y.2.2)

def positive (a : Finset V) := {u | u ⊆ a ∧ u.Nonempty}

def strip (a b : Finset V) := {u | u ⊆ a ∪ b ∧ (u ∩ a).Nonempty}

theorem strip_tiled {a b : Finset V} (hd : Disjoint a b) (hb : b.Nonempty)
    (h : Tiled r (positive a)) : Tiled (r + 1) (strip a b) := by
  rw [show strip a b = frame a b ∅ (positive a) by
    ext t
    simp [strip, frame, positive, inter_subset_right]]
  exact (h.frame (fun _ h => h.1) hd (empty_subset _)).lower
    (Nat.add_le_add_left (card_pos.mpr hb) _)

end TruthMines.Results.HerzogComparison
