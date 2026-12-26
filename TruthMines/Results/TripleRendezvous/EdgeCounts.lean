module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Zify
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Linarith

/-!
# Counting ordered edges

The two vertex sets in an edge count may overlap. In particular a symmetric
loop-free relation contributes two ordered edges for every unordered edge
in the induced subgraph.
-/

@[expose] public section

open Finset
open scoped Classical

namespace TruthMines.Results.TripleRendezvous

variable {Q : Type*} (E : Q → Q → Prop)

/-- Neighbors of `x` that belong to `Y`. -/
noncomputable def neighbors (Y : Finset Q) (x : Q) : Finset Q :=
  Y.filter (E x)

@[simp] lemma mem_neighbors {E : Q → Q → Prop} {Y : Finset Q} {x y : Q} :
    y ∈ neighbors E Y x ↔ y ∈ Y ∧ E x y :=
  mem_filter

/-- Ordered edges from `X` to `Y`. -/
noncomputable def edges (X Y : Finset Q) : Finset (Q × Q) :=
  (X ×ˢ Y).filter fun z => E z.1 z.2

@[simp] lemma mem_edges {E : Q → Q → Prop} {X Y : Finset Q} {x y : Q} :
    (x, y) ∈ edges E X Y ↔ x ∈ X ∧ y ∈ Y ∧ E x y := by
  simp [edges, and_assoc]

lemma count_rows (X Y : Finset Q) :
    #(edges E X Y) = ∑ x ∈ X, #(neighbors E Y x) := by
  simp only [edges, neighbors, card_filter, sum_product]

variable {E} {X Y U V : Finset Q}

lemma edges_mono {F : Q → Q → Prop} (h : ∀ x y, E x y → F x y)
    (hx : X ⊆ U) (hy : Y ⊆ V) : edges E X Y ⊆ edges F U V := by
  rintro ⟨x, y⟩ hxy
  obtain ⟨hx', hy', he⟩ := mem_edges.mp hxy
  exact mem_edges.mpr ⟨hx hx', hy hy', h x y he⟩

lemma count_flip (E : Q → Q → Prop) (X Y : Finset Q) :
    #(edges (fun x y => E y x) X Y) = #(edges E Y X) := by
  exact card_bij' (fun z _ => z.swap) (fun z _ => z.swap)
    (by rintro ⟨x,y⟩; simp [and_left_comm])
    (by rintro ⟨x,y⟩; simp [and_left_comm])
    (by simp) (by simp)

lemma count_symm (hs : ∀ ⦃x y⦄, E x y → E y x) (X Y : Finset Q) :
    #(edges E X Y) = #(edges E Y X) := by
  have he : (fun x y => E y x) = E := by
    funext x y
    exact propext ⟨fun h => hs h, fun h => hs h⟩
  simpa only [he] using count_flip E X Y

lemma count_le (E : Q → Q → Prop) (X Y : Finset Q) :
    #(edges E X Y) ≤ X.card * Y.card :=
  (card_filter_le _ _).trans (card_product X Y).le

lemma count_le_of_degree {e : ℕ} (h : ∀ x ∈ X, #(neighbors E Y x) ≤ e) :
    #(edges E X Y) ≤ X.card * e := by
  rw [count_rows]
  simpa using sum_le_sum h

lemma count_ge_of_degree {h : ℕ} (hu : U ⊆ X)
    (hd : ∀ x ∈ U, h ≤ #(neighbors E Y x)) :
    U.card * h ≤ #(edges E X Y) := by
  rw [count_rows]
  calc
    _ = ∑ _x ∈ U, h := by simp
    _ ≤ ∑ x ∈ U, #(neighbors E Y x) := sum_le_sum hd
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => Nat.zero_le _)

lemma count_or_le (F G : Q → Q → Prop) (h : ∀ x y, E x y → F x y ∨ G x y) :
    #(edges E X Y) ≤ #(edges F X Y) + #(edges G X Y) := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  rintro ⟨x,y⟩ hxy
  obtain ⟨hx, hy, he⟩ := mem_edges.mp hxy
  rcases h x y he with hf | hg
  · exact mem_union.mpr (.inl (mem_edges.mpr ⟨hx, hy, hf⟩))
  · exact mem_union.mpr (.inr (mem_edges.mpr ⟨hx, hy, hg⟩))

variable [DecidableEq Q]

lemma count_cut (E : Q → Q → Prop) (X Y U V : Finset Q) :
    #(edges E X Y) ≤ #(edges E U V) + #(edges E (X \ U) Y) + #(edges E X (Y \ V)) := by
  have hsub : edges E X Y ⊆ edges E U V ∪ edges E (X \ U) Y ∪ edges E X (Y \ V) := by
    rintro ⟨x,y⟩ hxy
    simp only [mem_union, mem_edges, mem_sdiff] at hxy ⊢
    tauto
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))

/-- A symmetric graph has an induced subgraph of minimum degree `h`, possibly
empty, which loses at most `2 h n` ordered edges. -/
lemma exists_core [Fintype Q] (hs : ∀ ⦃x y⦄, E x y → E y x) (h : ℕ) :
    ∃ C : Finset Q, (∀ x ∈ C, h ≤ #(neighbors E C x)) ∧
      #(edges E univ univ) ≤ #(edges E C C) + 2 * h * Fintype.card Q := by
  obtain ⟨C, _, hc⟩ := exists_max_image (univ : Finset (Finset Q))
    (fun S => (#(edges E S S) : ℤ) - 2 * (h : ℤ) * S.card) univ_nonempty
  refine ⟨C, ?_, ?_⟩
  · intro x hx
    have hu := count_cut E C C (C.erase x) (C.erase x)
    have hd : C \ C.erase x = {x} := by
      ext z
      by_cases he : z = x <;> simp [he, hx]
    rw [hd, count_symm hs C {x}, count_rows E {x}, sum_singleton] at hu
    have hm := hc (C.erase x) (mem_univ _)
    have heq : ((C.erase x).card : ℤ) + 1 = C.card := by
      exact_mod_cast card_erase_add_one hx
    have hn := congrArg (fun z : ℤ => 2 * (h : ℤ) * z) heq
    have hu' : (#(edges E C C) : ℤ) ≤ #(edges E (C.erase x) (C.erase x)) +
        #(neighbors E C x) + #(neighbors E C x) := by exact_mod_cast hu
    zify
    linarith
  · have hm := hc univ (mem_univ _)
    rw [card_univ] at hm
    zify
    linarith [show 0 ≤ (2 : ℤ) * h * C.card by positivity]

end TruthMines.Results.TripleRendezvous
