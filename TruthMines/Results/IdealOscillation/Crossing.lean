module

public import TruthMines.Results.IdealOscillation.Slice

/-!
# Intersecting spaces force a smaller exponent

If each of two spaces can reach the coordinatewise maximum of
their chosen points, unique coverage puts the minimum in the ideal.
The cardinality lemma records which coordinates must be free when
a space does not free both anchors.
-/

@[expose] public section

namespace TruthMines.Results.IdealOscillation

open Slot Finset Core.Combinatorics

variable {X : Type}

theorem crossing {L : Set (X → ℕ)} {P} (hp : Decomposes L P)
    {p q : Space X} (hm : p ∈ P) (hn : q ∈ P) {x y : X → ℕ}
    (hx : p.contains x) (hy : q.contains y)
    (hf : ∀ i, x i < y i → i ∈ p.free) (hg : ∀ i, y i < x i → i ∈ q.free) :
    (fun i => min (x i) (y i)) ∈ L :=
  hp.1 _ hm _ (hp.eq_and_contains_min hm hn hx hy hf hg).2

private theorem slot_count : ∀ s : Finset Slot, ¬(u ∈ s ∧ v ∈ s) →
    s.card ≤ 3 ∧ (3 ≤ s.card → a ∈ s ∧ b ∈ s) := by
  decide

variable {W : Type}

def both (f : Finset (Vars W)) := u ∈ f.toRight ∧ v ∈ f.toRight

def other (t : Bool) (f : Finset (Vars W)) :=
  if t then f.toLeft.toLeft else f.toLeft.toRight

theorem all_other [Fintype W] {d : ℕ} {f : Finset (Vars W)} {t : Bool}
    (hd : d + Fintype.card W + 3 ≤ f.card) (hs : (active t f).card ≤ d)
    (hn : ¬both f) : other t f = univ ∧ a ∈ f.toRight ∧ b ∈ f.toRight := by
  obtain ⟨hc, he⟩ := slot_count _ hn
  have hl := card_le_univ (other t f)
  have heq : (active t f).card + (other t f).card + f.toRight.card = f.card := by
    have := card_toLeft_add_card_toRight (u := f.toLeft)
    have := card_toLeft_add_card_toRight (u := f)
    cases t <;> simp [active, other] <;> omega
  exact ⟨eq_univ_of_card _ (by omega), he (by omega)⟩

end TruthMines.Results.IdealOscillation
