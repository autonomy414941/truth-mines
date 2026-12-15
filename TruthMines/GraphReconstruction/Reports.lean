import TruthMines.GraphReconstruction.Deck

/-!
# Agreement with an arbitrary multiset of cards

A report indexed by the vertex type has one slot for each occurrence.
Slot `u` stores a graph on the common vertex type, of which only the
induced graph away from `u` is read. No consistency across slots is
assumed. A candidate may choose its own matched slots, its own deleted
vertices, and its own isomorphism for each match.
-/

open SimpleGraph Finset
open scoped Classical

namespace GraphReconstruction

variable {V : Type*} (G : SimpleGraph V) (D : V → SimpleGraph V)

/-- At least `t` cards in common, counting multiplicities. Select exactly
`t` deletion occurrences and match them injectively to report slots. -/
def MatchesReport (t : ℕ) : Prop :=
  ∃ S : Finset V, S.card = t ∧ ∃ e : V → V, Set.InjOn e S ∧
    ∀ x ∈ S, Nonempty (G.induce {x}ᶜ ≃g (D (e x)).induce {e x}ᶜ)

variable {G D} {t : ℕ}

/-- An ordinary complete deck is encoded by taking all the slots from
the same graph. -/
theorem SameDeck.matchesReport [Fintype V] {H : SimpleGraph V} (h : SameDeck G H) :
    MatchesReport G (fun _ => H) (Fintype.card V) := by
  obtain ⟨e, he⟩ := h
  exact ⟨univ, card_univ, e, e.injective.injOn, fun x _ => he x⟩

theorem MatchesReport.on_labels (h : MatchesReport G D t) :
    ∃ S : Finset V, S.card = t ∧ ∃ f : V → Equiv.Perm V,
      Set.InjOn (fun x => f x x) S ∧ ∀ x ∈ S, ∀ a, a ≠ x → ∀ b, b ≠ x →
        (G.Adj a b ↔ (D (f x x)).Adj (f x a) (f x b)) := by
  obtain ⟨S, hS, e, he, hi⟩ := h
  have lift (x : V) : ∃ f : Equiv.Perm V, x ∈ S → f x = e x ∧
      ∀ a, a ≠ x → ∀ b, b ≠ x → (G.Adj a b ↔ (D (e x)).Adj (f a) (f b)) := by
    by_cases hx : x ∈ S
    · obtain ⟨i⟩ := hi x hx
      obtain ⟨f, hfx, hf⟩ := extend_card i
      exact ⟨f, fun _ => ⟨hfx, hf⟩⟩
    · exact ⟨Equiv.refl _, fun h' => (hx h').elim⟩
  choose f hf using lift
  refine ⟨S, hS, f, ?_, fun x hx => ?_⟩
  · intro x hx y hy hxy
    exact he hx hy ((hf x hx).1.symm.trans (hxy.trans (hf y hy).1))
  · rw [(hf x hx).1]
    exact (hf x hx).2

end GraphReconstruction
