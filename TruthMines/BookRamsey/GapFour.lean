module

public import TruthMines.BookRamsey.Irregular
public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular

/-!
# Book Ramsey numbers with a gap of four

For every a other than 66, every red-blue colouring of K_{4a+9}
contains a red book with a pages or a blue book with a+4 pages.
At a = 66 the avoiding graphs are exactly the SRG(273,136,65,70).
-/

@[expose] public section

namespace TruthMines.BookRamsey
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem Colouring.avoiding_parameters (G : Colouring V) {a : ℕ}
    (size : Fintype.card V = 4*a+9) (h : G.Avoids a) :
    a = 66 ∧ (∀ i, G.redDegree i = 136) ∧
    ∀ i j, i ≠ j → (G.pages i j).card = if G.edge i j then 65 else 69 := by
  let s := G.system size h
  have hn : 3 < Fintype.card V := by omega
  rcases s.dichotomy hn with reg|⟨neg,ys⟩
  · have eq := s.regular_order size reg
    subst a
    refine ⟨rfl, fun i => ?_, fun i j ne => ?_⟩
    · have e := (reg i).1
      change G.deviation 66 i = 1 at e
      unfold deviation at e
      omega
    · have e := s.clean (reg i).2 j
      change G.unused 66 i j = 0 at e
      cases c : G.edge i j <;> simp [Colouring.unused, c, Ne.symm ne] at e ⊢ <;> omega
  exact False.elim (System.Negative.impossible ⟨hn,neg,ys⟩)

/-- The upper bound R(B_a, B_{a+4}) ≤ 4a+9 away from a = 66. -/
theorem gap_four (G : Colouring V) {a : ℕ} (size : Fintype.card V = 4*a+9)
    (ha : a ≠ 66) : ∃ i j, i ≠ j ∧
    (if G.edge i j then a else a+4) ≤ (G.pages i j).card := by
  by_contra! h
  exact ha (G.avoiding_parameters size h).1

section Graph
open SimpleGraph

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Colour the edges of G red and the remaining pairs blue. -/
def colour : Colouring V where
  edge i j := decide (G.Adj i j)
  sym i j := by simp [adj_comm]

private theorem degree (i : V) : (colour G).redDegree i = G.degree i := by
  rw [← card_neighborFinset_eq_degree]
  unfold Colouring.redDegree
  congr 1
  ext j
  simp [colour]
  exact fun a => a.ne.symm

private theorem red_pages {i j : V} (e : G.Adj i j) :
    ((colour G).pages i j).card = Fintype.card (G.commonNeighbors i j) := by
  rw [← Set.toFinset_card]
  congr 1
  ext k
  simp only [Set.mem_toFinset, mem_commonNeighbors, Colouring.pages, mem_filter, mem_univ,
    true_and, colour, decide_eq_true e, decide_eq_true_eq]
  exact ⟨fun h => h.2.2, fun h => ⟨h.1.ne.symm, h.2.ne.symm, h⟩⟩

private theorem blue_pages {i j : V} (e : ¬G.Adj i j) :
    ((colour G).pages i j).card = Fintype.card (Gᶜ.commonNeighbors i j) := by
  rw [← Set.toFinset_card]
  congr 1
  ext k
  simp [Colouring.pages, colour, e, mem_commonNeighbors, compl_adj, ne_comm, and_left_comm, and_assoc]

private theorem nonedge_count {i j : V} (ne : i ≠ j) (e : ¬ G.Adj i j)
    (size : Fintype.card V = 273) (reg : ∀ i, G.degree i = 136)
    (b : Fintype.card (Gᶜ.commonNeighbors i j) = 69) :
    Fintype.card (G.commonNeighbors i j) = 70 := by
  have u := card_union_add_card_inter (G.neighborFinset i) (G.neighborFinset j)
  have c : Fintype.card (G.commonNeighbors i j) =
      (G.neighborFinset i ∩ G.neighborFinset j).card := by
    rw [← Set.toFinset_card]
    congr 1
    ext k
    simp [mem_commonNeighbors]
  have z : (Gᶜ.commonNeighbors i j).toFinset =
      (G.neighborFinset i ∪ G.neighborFinset j)ᶜ \ {i,j} := by
    ext k
    simp [mem_commonNeighbors, ne_comm, and_left_comm, and_assoc, and_comm]
  have sub : ({i,j} : Finset V) ⊆ (G.neighborFinset i ∪ G.neighborFinset j)ᶜ := by
    intro k hk
    simp only [mem_insert, mem_singleton] at hk
    have e' : ¬ G.Adj j i := fun a => e a.symm
    rcases hk with rfl|rfl <;> simp [e, e']
  rw [← Set.toFinset_card, z, card_sdiff_of_subset sub, card_compl, card_pair ne] at b
  simp only [card_neighborFinset_eq_degree, reg] at u
  omega

/-- The sole exceptional parameter is equivalent to a specific strongly
regular graph existence question. This is a pointwise equivalence. -/
theorem gap_four_iff {a : ℕ} (size : Fintype.card V = 4*a+9) :
    (colour G).Avoids a ↔ a = 66 ∧ G.IsSRGWith 273 136 65 70 := by
  constructor
  · intro h
    obtain ⟨eq,reg,p⟩ := (colour G).avoiding_parameters size h
    subst a
    simp_rw [degree] at reg
    refine ⟨rfl, size, reg, fun i j e => ?_, fun i j ne e => ?_⟩
    · rw [← red_pages G e, p i j e.ne]
      simp [colour, e]
    · apply nonedge_count G ne e size reg
      rw [← blue_pages G e, p i j ne]
      simp [colour, e]
  rintro ⟨rfl, h⟩ i j ne
  by_cases e : G.Adj i j
  · rw [red_pages G e, h.of_adj i j e]
    simp [colour, e]
  rw [blue_pages G e, h.card_commonNeighbors_eq_of_adj_compl ⟨ne,e⟩]
  simp [colour, e]

end Graph
end TruthMines.BookRamsey
