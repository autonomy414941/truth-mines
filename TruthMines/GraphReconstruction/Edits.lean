import TruthMines.GraphReconstruction.Matching
import TruthMines.GraphReconstruction.Survival

/-!
# Comparing disjoint pairs under adversarial edge edits

Compare each pair against vertices outside all the pairs. The resulting
tests use disjoint unordered edges. Thus the number of discrepancies can
decrease by at most one per edge edit, irrespective of how edits are chosen.
-/

open SimpleGraph Finset
open scoped Classical

noncomputable section

namespace GraphReconstruction

variable {V : Type*} [Fintype V] {m : ℕ} {x y : Fin m → V} {G H : SimpleGraph V}

/-- The minimum number of unordered edge additions and removals. -/
def editDistance (G H : SimpleGraph V) : ℕ :=
  (symmDiff G.edgeFinset H.edgeFinset).card

/-- The adversary pays only for edits outside the offered set S. -/
def charged (S : Finset (Sym2 V)) (G H : SimpleGraph V) : ℕ :=
  (symmDiff G.edgeFinset H.edgeFinset \ S).card

private theorem changed {a b : V} :
    s(a, b) ∈ symmDiff G.edgeFinset H.edgeFinset ↔ ¬(G.Adj a b ↔ H.Adj a b) := by
  simp only [mem_symmDiff, mem_edgeFinset, mem_edgeSet]
  tauto

/-- Each position compares the two vertices of a pair against one vertex
outside the entire list of pairs. -/
def grid (x y : Fin m → V) : Finset (Fin m × V) := univ ×ˢ (endpoints x y)ᶜ

theorem grid_card (x y : Fin m → V) :
    (grid x y).card = m * (Fintype.card V - (endpoints x y).card) := by
  simp only [grid, card_product, card_compl, card_univ, Fintype.card_fin]

theorem outside_grid {t : Fin m × V} (ht : t ∈ grid x y) : t.2 ∉ endpoints x y :=
  mem_compl.mp (mem_product.mp ht).2

/-- Any choice of one edge per position is injective on the grid. -/
theorem grid_inj (hp : DisjointPairs x y)
    {t u : Fin m × V} (ht : t ∈ grid x y)
    {a b : V} (ha : a = x t.1 ∨ a = y t.1) (hb : b = x u.1 ∨ b = y u.1)
    (he : s(t.2, a) = s(u.2, b)) : t = u := by
  rcases Sym2.eq_iff.mp he with ⟨h2, he⟩ | ⟨he, _⟩
  · refine Prod.ext ?_ h2
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact hp.1 he
    · exact (hp.2.2 _ _ he).elim
    · exact (hp.2.2 _ _ he.symm).elim
    · exact hp.2.1 he
  · apply (outside_grid ht _).elim
    rw [he]
    rcases hb with rfl | rfl
    · exact mem_endpoints_left _ _ _
    · exact mem_endpoints_right _ _ _

/-- The two unordered locations on which a comparison depends. -/
def testEdges (x y : Fin m → V) (t : Fin m × V) : Finset (Sym2 V) :=
  {s(t.2, x t.1), s(t.2, y t.1)}

omit [Fintype V] in
theorem testEdges_card (x y : Fin m → V) (t : Fin m × V) : (testEdges x y t).card ≤ 2 := by
  exact (card_insert_le _ _).trans (by simp)

theorem testEdges_disjoint (hp : DisjointPairs x y) :
    (↑(grid x y) : Set (Fin m × V)).PairwiseDisjoint (testEdges x y) := by
  intro t ht u _ hne
  refine disjoint_left.mpr fun e he he' => hne ?_
  simp only [testEdges, mem_insert, mem_singleton] at he he'
  rcases he with rfl | rfl <;> rcases he' with h | h
  · exact grid_inj hp ht (.inl rfl) (.inl rfl) h
  · exact grid_inj hp ht (.inl rfl) (.inr rfl) h
  · exact grid_inj hp ht (.inr rfl) (.inl rfl) h
  · exact grid_inj hp ht (.inr rfl) (.inr rfl) h

/-- A position with a discrepancy in the two open neighbourhoods. -/
def mismatch (x y : Fin m → V) (t : Fin m × V) (G : SimpleGraph V) : Prop :=
  ¬(G.Adj t.2 (x t.1) ↔ G.Adj t.2 (y t.1))

/-- Discrepancies in comparisons untouched by the free overwrites. -/
def mismatches (x y : Fin m → V) (W : Finset (Sym2 V)) (G : SimpleGraph V) :
    Finset (Fin m × V) :=
  (live (grid x y) (testEdges x y) W).filter fun t => mismatch x y t G

variable {W : Finset (Sym2 V)}

theorem mismatches_le (hp : DisjointPairs x y) (G H : SimpleGraph V) :
    (mismatches x y W G).card ≤ charged W G H + (mismatches x y W H).card := by
  let S := mismatches x y W G \ mismatches x y W H
  let a (t : Fin m × V) :=
    if G.Adj t.2 (x t.1) ↔ H.Adj t.2 (x t.1) then y t.1 else x t.1
  have ha (t) : a t = x t.1 ∨ a t = y t.1 := by unfold a; split <;> simp
  have ht {t} (h : t ∈ S) : t ∈ live (grid x y) (testEdges x y) W :=
    (mem_filter.mp (mem_sdiff.mp h).1).1
  have hs : S.card ≤ charged W G H := by
    refine card_le_card_of_injOn (fun t => s(t.2, a t)) ?_ ?_
    · intro t h
      obtain ⟨hm, hn⟩ := mem_sdiff.mp h
      have hh : ¬mismatch x y t H := fun hd => hn (mem_filter.mpr ⟨ht h, hd⟩)
      have hd := (mem_filter.mp hm).2
      refine mem_sdiff.mpr ⟨changed.mpr ?_, ?_⟩
      case refine_2 =>
        apply disjoint_left.mp (mem_live.mp (ht h)).2
        rcases ha t with he | he <;> simp [testEdges, he]
      unfold mismatch at hh hd
      unfold a
      split
      · tauto
      · assumption
    · exact fun t h u _ => grid_inj hp (mem_live.mp (ht h)).1 (ha t) (ha u)
  have he := card_sdiff_add_card_inter (mismatches x y W G) (mismatches x y W H)
  exact he.symm.le.trans (Nat.add_le_add hs (card_le_card inter_subset_right))

theorem mismatches_of_close {d : ℕ} (h : ∀ i, (differences H (x i) (y i)).card < d) :
    (mismatches x y W H).card ≤ m * d := by
  let R (i : Fin m) := (differences H (x i) (y i)).image (Prod.mk i)
  have hs : mismatches x y W H ⊆ univ.biUnion R := by
    intro t ht
    exact mem_biUnion.mpr ⟨t.1, mem_univ _, mem_image.mpr
      ⟨t.2, mem_differences.mpr (mem_filter.mp ht).2, rfl⟩⟩
  calc
    _ ≤ _ := card_le_card hs
    _ ≤ ∑ i, (R i).card := card_biUnion_le
    _ ≤ ∑ _i : Fin m, d := sum_le_sum fun i _ => card_image_le.trans (h i).le
    _ = _ := by simp

/-- The adverse event, with an unrestricted choice of edits after observing G. -/
def vulnerable (G : SimpleGraph V) (r : ℕ) : Prop :=
  ∃ H : SimpleGraph V, editDistance G H ≤ r ∧ ¬Reconstructible H

/-- A nonreconstructible graph is reachable allowing arbitrary changes on W
and at most r additional unordered edge changes anywhere. -/
def exposed (G : SimpleGraph V) (W : Finset (Sym2 V)) (r : ℕ) : Prop :=
  ∃ H : SimpleGraph V, charged W G H ≤ r ∧ ¬Reconstructible H

theorem exposed.mismatches_le {r : ℕ} (hg : exposed G W r) (hn : 4096 ≤ Fintype.card V) :
    ∃ x y : Fin (Fintype.card V / 2048) → V, DisjointPairs x y ∧
      (mismatches x y W G).card ≤ r + (Fintype.card V / 2048) * (8192 * bits (Fintype.card V) ^ 2) := by
  obtain ⟨H, he, hh⟩ := hg
  obtain ⟨x, y, hp, hd⟩ := close_pairs_of_not_reconstructible hh hn
  exact ⟨x, y, hp, (GraphReconstruction.mismatches_le (W := W) hp G H).trans
    (Nat.add_le_add he (mismatches_of_close hd))⟩

end GraphReconstruction
