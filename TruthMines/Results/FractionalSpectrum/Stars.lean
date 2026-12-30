module

public import TruthMines.Results.FractionalSpectrum.Graphs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Intersecting families of ordered two-element sets. For large
families, even a set meeting all members must contain the common token. -/

@[expose] public noncomputable section

open scoped Classical Matrix
open Finset Matrix
open TruthMines.Core.Combinatorics.Pentagon
namespace TruthMines.Results.FractionalSpectrum

variable {d : ℕ}

def width (d : ℕ) := 2*(2*d-1)

theorem card_pair_width (d : ℕ) : Fintype.card (Pair d) = d * width d := by
  rw [card_pair, width]
  ring

theorem width_pos {d : ℕ} (h : 0 < d) : 0 < width d := by unfold width; omega

def both (i j : Token d) : Finset (Oriented d) := {(i,j),(j,i)}

theorem both_le (i j : Token d) : #(both i j) ≤ 2 :=
  (card_insert_le _ _).trans (by simp)

theorem mem_both {p : Pair d} {i j : Token d} (h : i ≠ j) (hi : Has p i) (hj : Has p j) :
    p.val ∈ both i j := by
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;>
    first | contradiction | simp [both]

private def hits (i : Token d) (p : Pair d) := both i p.val.1 ∪ both i p.val.2

private theorem hits_le (i : Token d) (p : Pair d) : #(hits i p) ≤ 4 :=
  (card_union_le _ _).trans (Nat.add_le_add (both_le _ _) (both_le _ _))

private theorem mem_hits {i : Token d} {p q : Pair d} (h : ¬ Has p i)
    (hi : Has q i) (hp : Meet q p) : q.val ∈ hits i p := by
  obtain ⟨j,hq,hj⟩ := hp
  have hn : i ≠ j := by rintro rfl; exact h hj
  have he := mem_both hn hi hq
  rw [hits,mem_union]
  rcases hj with rfl|rfl
  · exact Or.inl he
  · exact Or.inr he

theorem center {s : Finset (Pair d)} (hs : 8 < #s)
    (hi : ∀ p ∈ s, ∀ q ∈ s, Meet p q) :
    ∃ i, ∀ q, (∀ p ∈ s, Meet p q) → Has q i := by
  obtain ⟨p,hp⟩ := card_pos.mp (by omega : 0 < #s)
  by_contra! h
  obtain ⟨r,hr,hri⟩ := h p.val.1
  obtain ⟨t,ht,hti⟩ := h p.val.2
  have sub : s.image Subtype.val ⊆ hits p.val.1 r ∪ hits p.val.2 t := by
    intro x hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,hqj⟩ := hi p hp q hq
    rw [mem_union]
    rcases hj with rfl|rfl
    · exact Or.inl (mem_hits (not_or.mpr hri) hqj (hr q hq))
    · exact Or.inr (mem_hits (not_or.mpr hti) hqj (ht q hq))
  have b := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (hits_le _ _) (hits_le _ _)))
  rw [card_image_of_injective _ Subtype.val_injective] at b
  omega

private theorem star_size {s : Finset (Pair d)} {i : Token d} (h : ∀ p ∈ s, Has p i) :
    #s ≤ width d := by
  let t := (univ : Finset (Token d)).erase i
  have ht : #t = 2*d-1 := by simp [t]
  have sub : s.image Subtype.val ⊆ t.image (i,·) ∪ t.image (·,i) := by
    intro x hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
    rw [mem_union]
    rcases h q hq with rfl|rfl
    · exact Or.inl (mem_image.mpr ⟨_,mem_erase.mpr ⟨Ne.symm q.property,mem_univ _⟩,rfl⟩)
    · exact Or.inr (mem_image.mpr ⟨_,mem_erase.mpr ⟨q.property,mem_univ _⟩,rfl⟩)
  have b := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le))
  rwa [card_image_of_injective _ Subtype.val_injective, ht, ← two_mul] at b

theorem intersect_size (hd : 3 ≤ d) {s : Finset (Pair d)}
    (hi : ∀ p ∈ s, ∀ q ∈ s, Meet p q) : #s ≤ width d := by
  by_cases hs : 8 < #s
  · obtain ⟨i,h⟩ := center hs hi
    exact star_size (i := i) (fun q hq => h q fun p hp => hi p hp q hq)
  · unfold width
    omega

end TruthMines.Results.FractionalSpectrum
