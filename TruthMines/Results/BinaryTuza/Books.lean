module

public import TruthMines.Results.BinaryTuza.Geometry
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.DeriveFintype

/-!
# Books and their closing columns

A book has two pages with just their spine in common. A transversal pair
of spokes can be completed using at most one column other than the spine.
The restriction is on the *column*, not the number of copies of that column.
-/

@[expose] public section

namespace TruthMines.Results.BinaryTuza

open Finset Geometry

variable {α : Type} {n : ℕ}

/-- The two pairs of spokes, with the common spine stored separately. -/
structure Book (α : Type) where
  base : α
  left : Finset α
  right : Finset α
  deriving DecidableEq, Fintype

namespace Book

variable [DecidableEq α] (B : Book α) (M : Geometry n α)

def spokes : Finset α := B.left ∪ B.right
def support : Finset α := insert B.base B.spokes

structure Valid : Prop where
  first : M.Pair B.base B.left
  second : M.Pair B.base B.right
  separate : Disjoint B.left B.right

def Closes (z : α) : Prop :=
  M.col z ≠ M.col B.base ∧ ∃ x ∈ B.left, ∃ y ∈ B.right, M.Triple x y z

variable {B M} {x y z w : α}

lemma Valid.base_notMem (h : B.Valid M) : B.base ∉ B.spokes := by
  simp [spokes, h.first.notMem, h.second.notMem]

lemma Valid.card_spokes (h : B.Valid M) : B.spokes.card = 4 := by
  rw [spokes, card_union_of_disjoint h.separate, h.first.card, h.second.card]

lemma Valid.card (h : B.Valid M) : B.support.card = 5 := by
  rw [support, card_insert_of_notMem h.base_notMem, h.card_spokes]

lemma mem_base (B : Book α) : B.base ∈ B.support := mem_insert_self ..

lemma spokes_sub (B : Book α) : B.spokes ⊆ B.support := subset_insert ..

lemma left_sub (B : Book α) : insert B.base B.left ⊆ B.support :=
  insert_subset_insert _ subset_union_left

lemma right_sub (B : Book α) : insert B.base B.right ⊆ B.support :=
  insert_subset_insert _ subset_union_right

/-- Keeping a page costs only the difference between the two group scores. -/
lemma Valid.avoid (h : B.Valid M) (hx : x ≠ B.base) :
    ∃ t, M.Line t ∧ t ⊆ B.support ∧ x ∉ t := by
  by_cases hl : x ∈ B.left
  · have hr := disjoint_left.mp h.separate hl
    exact ⟨_, h.second.line, B.right_sub, by simp [hx, hr]⟩
  · exact ⟨_, h.first.line, B.left_sub, by simp [hx, hl]⟩

lemma Valid.complete (h : B.Valid M) (hx : x ∈ B.spokes) (hy : y ∈ B.spokes)
    (ht : M.Triple x y z) : M.col z = M.col B.base ∨ B.Closes M z := by
  by_cases he : M.col z = M.col B.base
  · exact Or.inl he
  right
  refine ⟨he, ?_⟩
  rcases mem_union.mp hx with xl | xr <;> rcases mem_union.mp hy with yl | yr
  · exact (he (ht.symm.trans (h.first.complete xl yl ht.ne))).elim
  · exact ⟨_, xl, _, yr, ht⟩
  · exact ⟨_, yl, _, xr, ht.swap⟩
  · exact (he (ht.symm.trans (h.second.complete xr yr ht.ne))).elim

/-- Put a closing at the front of the two transverse pairs. -/
lemma Valid.coordinates (h : B.Valid M) (hz : B.Closes M z) :
    ∃ a b c d, B.left = {a, b} ∧ B.right = {c, d} ∧
      M.Triple B.base a b ∧ M.Triple B.base c d ∧ M.Triple a c z := by
  obtain ⟨-, a, ha, c, hc, hac⟩ := hz
  obtain ⟨b, hb, hl⟩ := h.first.at_point ha
  obtain ⟨d, hd, hr⟩ := h.second.at_point hc
  exact ⟨a, b, c, d, hl, hr, hb, hd, hac⟩

lemma Valid.missing (h : B.Valid M) (hz : B.Closes M z) (w : α) :
    ¬ M.Triple B.base z w := by
  obtain ⟨a, b, c, d, -, -, hb, hd, hac⟩ := h.coordinates hz
  exact hb.no_seventh hd hac w

/-- This is where excluding a Fano restriction controls all closing copies. -/
lemma Valid.unique (h : B.Valid M) (hz : B.Closes M z) (hw : B.Closes M w) :
    M.col z = M.col w := by
  obtain ⟨a, b, c, d, hl, hr, hb, hd, hac⟩ := h.coordinates hz
  obtain ⟨-, u, hu, v, hv, huv⟩ := hw
  rw [hl] at hu
  rw [hr] at hv
  simp only [mem_insert, mem_singleton] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact hac.symm.trans huv
  · exact (h.missing hz w (by
      unfold Triple at *
      rw [← hac, ← huv, ← hd, add_left_comm])).elim
  · exact (h.missing hz w (by
      unfold Triple at *
      rw [← hac, ← huv, ← hb, add_assoc])).elim
  · exact (hb.opposite hd hac).symm.trans huv

lemma Valid.rotate (h : B.Valid M) (hz : B.Closes M z) :
    ∃ C : Book α, C.Valid M ∧ C.base = z ∧ C.spokes = B.spokes := by
  obtain ⟨a, b, c, d, hl, hr, hb, hd, hac⟩ := h.coordinates hz
  refine ⟨⟨z, {a, c}, {b, d}⟩, ⟨⟨a, c, hac.flip.swap, rfl⟩,
    ⟨b, d, (hb.opposite hd hac).flip.swap, rfl⟩, ?_⟩, rfl, ?_⟩
  · have hs := h.separate
    rw [hl, hr] at hs
    have han : a ≠ d := fun h' => disjoint_left.mp hs (show a ∈ _ from by simp) (by simp [h'])
    have hcn : c ≠ b := fun h' => disjoint_left.mp hs (show c ∈ _ from by simp [h']) (by simp)
    change Disjoint ({a, c} : Finset α) {b, d}
    simp [disjoint_left, hb.rot.ne, hd.rot.ne, han, hcn]
  · ext i
    change i ∈ ({a, c} : Finset α) ∪ {b, d} ↔ i ∈ B.left ∪ B.right
    rw [hl, hr]
    simp only [mem_union, mem_insert, mem_singleton]
    tauto

lemma Valid.rebase (h : B.Valid M) (he : M.col z = M.col B.base) :
    ∃ C : Book α, C.Valid M ∧ C.base = z ∧ C.spokes = B.spokes := by
  refine ⟨⟨z, B.left, B.right⟩, ⟨?_, ?_, h.separate⟩, rfl, rfl⟩
  · obtain ⟨a, b, ha, hl⟩ := h.first
    exact ⟨a, b, by change M.col z + M.col a = _; rw [he]; exact ha, hl⟩
  · obtain ⟨a, b, ha, hr⟩ := h.second
    exact ⟨a, b, by change M.col z + M.col a = _; rw [he]; exact ha, hr⟩

/-- In a book admitting a proper closing, no two spokes are parallel. -/
lemma Valid.inj_spokes (h : B.Valid M) (hz : B.Closes M z) :
    Set.InjOn M.col (B.spokes : Set α) := by
  obtain ⟨a, b, c, d, hl, hr, hb, hd, hac⟩ := h.coordinates hz
  have had : M.col a ≠ M.col d := by
    intro he
    apply hz.1
    rw [← hac, he, hd.flip.rot]
  have hbc : M.col b ≠ M.col c := by
    intro he
    apply hz.1
    rw [← hac, ← he, hb.rot]
  have hbd := (hb.opposite hd hac).neCol
  intro u hu v hv he
  simp only [mem_coe, spokes, hl, hr, mem_union, mem_insert, mem_singleton] at hu hv
  have hab := hb.rot.neCol
  have hcd := hd.rot.neCol
  have hac' := hac.neCol
  grind

end Book
end TruthMines.Results.BinaryTuza
