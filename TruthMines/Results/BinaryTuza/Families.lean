module

public import TruthMines.Results.BinaryTuza.Books
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max

/-!
# Disjoint families of singles and books

We use two optimizations of the same family of configurations. The deterministic
cover uses scores (4,5), so a single pays for dropping three pages. The cut
cover uses (5,7), so we can trade three attachments for a single. No tie
breaking is needed in either optimization.
-/

@[expose] public section

namespace TruthMines.Results.BinaryTuza

open Finset Geometry

variable {α : Type} {n : ℕ}

inductive Piece (α : Type)
  | single (t : Finset α)
  | book (b : Book α)
  deriving DecidableEq, Fintype

open Piece

def detScore : Piece α → ℕ
  | single _ => 4
  | book _ => 5

def cutScore : Piece α → ℕ
  | single _ => 5
  | book _ => 7

variable [DecidableEq α]

def Piece.support : Piece α → Finset α
  | single t => t
  | book b => b.support

def Piece.Valid (M : Geometry n α) : Piece α → Prop
  | single t => M.Line t
  | book b => b.Valid M

abbrev Family (α : Type) := Finset (Piece α)

structure Good (M : Geometry n α) (F : Family α) : Prop where
  valid : ∀ g ∈ F, g.Valid M
  sep : (F : Set (Piece α)).PairwiseDisjoint Piece.support

/-- An optimal family for the given scoring rule. -/
structure Optimal (M : Geometry n α) (p : Piece α → ℕ) (F : Family α) : Prop extends Good M F where
  best : ∀ G, Good M G → G.sum p ≤ F.sum p

/-- A score attainable using only the specified resources. -/
def Fits (M : Geometry n α) (p : Piece α → ℕ) (U : Finset α) (k : ℕ) : Prop :=
  ∃ F, Good M F ∧ (∀ g ∈ F, g.support ⊆ U) ∧ k ≤ F.sum p

variable {M : Geometry n α} {F G : Family α} {g h : Piece α}
  {p : Piece α → ℕ} {U V : Finset α} {k l : ℕ}

lemma Piece.Valid.page (hg : g.Valid M) : ∃ t, M.Line t ∧ t ⊆ g.support := by
  cases g with
  | single t => exact ⟨t, hg, Subset.rfl⟩
  | book b =>
    change b.Valid M at hg
    exact ⟨_, hg.first.line, b.left_sub⟩

lemma Piece.Valid.nonempty (hg : g.Valid M) : g.support.Nonempty := by
  obtain ⟨t, ht, hsub⟩ := hg.page
  exact (card_pos.mp (by rw [ht.card]; decide)).mono hsub

lemma Good.empty (M : Geometry n α) : Good M ∅ :=
  ⟨by simp, by simp⟩

lemma Good.sub (hF : Good M F) (hG : G ⊆ F) : Good M G :=
  ⟨fun g hg => hF.valid g (hG hg), fun _ hg _ hh => hF.sep (hG hg) (hG hh)⟩

lemma Good.owner (hF : Good M F) (hg : g ∈ F) (hh : h ∈ F) {x : α}
    (hx : x ∈ g.support) (hy : x ∈ h.support) : g = h :=
  hF.sep.elim hg hh fun hd => disjoint_left.mp hd hx hy

lemma exists_optimal [Fintype α] (M : Geometry n α) (p : Piece α → ℕ) :
    ∃ F, Optimal M p F := by
  classical
  let s := univ.filter (Good M)
  have he : (∅ : Family α) ∈ s := mem_filter.mpr ⟨mem_univ _, Good.empty M⟩
  obtain ⟨F, hF, h⟩ := exists_max_image s (fun G => G.sum p) ⟨_, he⟩
  exact ⟨F, (mem_filter.mp hF).2, fun G hG => h G (mem_filter.mpr ⟨mem_univ _, hG⟩)⟩

namespace Fits

lemma mono (hu : Fits M p U k) (hs : U ⊆ V) (hl : l ≤ k) : Fits M p V l := by
  obtain ⟨F, hF, h, hh⟩ := hu
  exact ⟨F, hF, fun g hg => (h g hg).trans hs, hl.trans hh⟩

lemma empty (M : Geometry n α) (p : Piece α → ℕ) (U : Finset α) : Fits M p U 0 :=
  ⟨∅, Good.empty M, by simp, Nat.zero_le _⟩

lemma one (p : Piece α → ℕ) (hg : g.Valid M) : Fits M p g.support (p g) := by
  refine ⟨{g}, ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [hg]

lemma line (p : Piece α → ℕ) (ht : M.Line U) : Fits M p U (p (single U)) :=
  one (g := single U) p ht

lemma add (hu : Fits M p U k) (hv : Fits M p V l) (hd : Disjoint U V) :
    Fits M p (U ∪ V) (k + l) := by
  obtain ⟨F, hF, hf, hk⟩ := hu
  obtain ⟨G, hG, hj, hl⟩ := hv
  have sep : ∀ g ∈ F, ∀ h ∈ G, Disjoint g.support h.support :=
    fun g hg h hh => hd.mono (hf g hg) (hj h hh)
  have hdis : Disjoint F G := by
    refine disjoint_left.mpr fun g hg hh => ?_
    obtain ⟨x, hx⟩ := (hF.valid _ hg).nonempty
    exact disjoint_left.mp (sep _ hg _ hh) hx hx
  refine ⟨F ∪ G, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro g hg
    exact (mem_union.mp hg).elim (hF.valid g) (hG.valid g)
  · intro g hg h hh ne
    rcases mem_union.mp hg with hg | hg <;> rcases mem_union.mp hh with hh | hh
    · exact hF.sep hg hh ne
    · exact sep _ hg _ hh
    · exact (sep _ hh _ hg).symm
    · exact hG.sep hg hh ne
  · intro g hg
    rcases mem_union.mp hg with hg | hg
    · exact (hf _ hg).trans subset_union_left
    · exact (hj _ hg).trans subset_union_right
  · rw [sum_union hdis]
    exact Nat.add_le_add hk hl

lemma many {ι : Type} {s : Finset ι} {r : ι → Finset α} {f : ι → ℕ}
    (hd : (s : Set ι).PairwiseDisjoint r) (h : ∀ i ∈ s, Fits M p (r i) (f i)) :
    Fits M p (s.biUnion r) (s.sum f) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact empty ..
  | @insert i s hi ih =>
    rw [biUnion_insert, sum_insert hi]
    refine (h i (mem_insert_self ..)).add (ih ?_ ?_) ?_
    · exact fun _ ha _ hb => hd (mem_insert_of_mem ha) (mem_insert_of_mem hb)
    · exact fun j hj => h _ (mem_insert_of_mem hj)
    · refine (disjoint_biUnion_right ..).mpr fun j hj => ?_
      exact hd (mem_insert_self ..) (mem_insert_of_mem hj) (by rintro rfl; contradiction)

end Fits

lemma Optimal.bound (hF : Optimal M p F) (hu : Fits M p U k) : k ≤ F.sum p := by
  obtain ⟨G, hG, -, h⟩ := hu
  exact h.trans (hF.best _ hG)

/-- Replacing any part of an optimizer using the discarded support and unused
elements cannot increase its score. -/
lemma Optimal.exchange (hF : Optimal M p F) (hs : G ⊆ F) (hu : Fits M p U k)
    (hd : ∀ g ∈ F, g ∉ G → Disjoint U g.support) : k ≤ G.sum p := by
  have hf := hF.toGood.sub (show F \ G ⊆ F from sdiff_subset)
  have hr : Fits M p ((F \ G).biUnion Piece.support) ((F \ G).sum p) :=
    Fits.many hf.sep fun _ hg => Fits.one p (hf.valid _ hg)
  have hdis := (disjoint_biUnion_right U (F \ G) Piece.support).mpr
    fun g hg => hd g (mem_sdiff.mp hg).1 (mem_sdiff.mp hg).2
  have he := hF.bound (hu.add hr hdis)
  rw [← sum_sdiff (f := p) hs] at he
  rw [add_comm k] at he
  exact Nat.le_of_add_le_add_left he

end TruthMines.Results.BinaryTuza
