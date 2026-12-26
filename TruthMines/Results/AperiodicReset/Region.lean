module

public import TruthMines.Core.Automata.Basic

/-!
# Absorbing states outside a closed set

We keep track only of the distinct states remaining in a transient region.
The hypotheses on that region allow its complement to have arbitrary
internal dynamics.
-/

@[expose] public section


open Finset TruthMines.Core.Automata

namespace TruthMines.Results.AperiodicReset

variable {Q α : Type*} [DecidableEq Q] {A : Automaton Q α} {U X S : Finset Q}

/-- All points can leave, and none can re-enter. -/
structure Region (A : Automaton Q α) (U : Finset Q) : Prop where
  closed : ∀ x, x ∉ U → ∀ w, A.eval x w ∉ U
  exit : ∀ x ∈ U, ∃ w, A.eval x w ∉ U

/-- Each individual letter has only fixed points on its cycles. -/
def AcyclicLetters (A : Automaton Q α) : Prop :=
  ∀ (a : α) (x : Q) (k : ℕ), 0 < k → A.eval x (List.replicate k a) = x →
    A.step x a = x

def remain (A : Automaton Q α) (U S : Finset Q) (w : List α) :=
  A.image S w ∩ U

lemma remain_sub (A : Automaton Q α) (U S : Finset Q) (w : List α) :
    remain A U S w ⊆ U := inter_subset_right

lemma remain_card (A : Automaton Q α) (U S : Finset Q) (w : List α) :
    #(remain A U S w) ≤ #S :=
  (card_le_card inter_subset_left).trans (A.card_image_le S w)

lemma Region.append (R : Region A U) (S : Finset Q) (v w : List α) :
    remain A U S (v++w) = remain A U (remain A U S v) w := by
  ext y
  unfold remain
  rw [A.image_append]
  simp only [mem_inter,Automaton.mem_image]
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,hy⟩
    exact ⟨⟨x,⟨hx,by_contra fun hn => R.closed x hn w hy⟩,rfl⟩,hy⟩
  · rintro ⟨⟨x,⟨hx,_⟩,rfl⟩,hy⟩
    exact ⟨⟨x,hx,rfl⟩,hy⟩

lemma decrease (A : Automaton Q α) (U : Finset Q) {x : Q} (hx : x ∈ S) {w : List α}
    (h : A.eval x w ∉ U ∨ ∃ y ∈ S, y ≠ x ∧ A.eval y w = A.eval x w) :
    #(remain A U S w) < #S := by
  have ht : remain A U S w ⊆ A.image (S.erase x) w := by
    intro z hz
    obtain ⟨hz,hu⟩ := mem_inter.mp hz
    obtain ⟨p,hp,rfl⟩ := A.mem_image.mp hz
    by_cases he : p = x
    · subst p
      obtain ⟨y,hy,hne,hye⟩ := h.resolve_left (by exact fun hn => hn hu)
      exact A.mem_image.mpr ⟨y,mem_erase.mpr ⟨hne,hy⟩,hye⟩
    exact A.mem_image.mpr ⟨p,mem_erase.mpr ⟨he,hp⟩,rfl⟩
  exact lt_of_le_of_lt ((card_le_card ht).trans (A.card_image_le _ _)) (card_erase_lt_of_mem hx)

def Independent (A : Automaton Q α) (X : Finset Q) : Prop :=
  ∀ x ∈ X, ∀ a, A.step x a ∈ X → A.step x a = x

end TruthMines.Results.AperiodicReset
