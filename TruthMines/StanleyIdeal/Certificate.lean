module

public import TruthMines.NonpartitionableBall.Complex

/-!
# Finite data for the ideal version of Stanley's conjecture

We use the squarefree characteristic poset of Herzog, Vladoiu and
Zheng. Its elements are the supports of squarefree monomials in the
ideal. The ordinary depth certificate uses disjoint principal filters
inside a constructible complex and their constructible closed stars.
-/

@[expose] public section

namespace TruthMines.StanleyIdeal

open Finset

open NonpartitionableBall

variable {W : Type}

/-- An interval partition allowing arbitrary upper endpoints. -/
def Partitions (D : Set (Finset W)) (P : Set (Finset W × Finset W)) : Prop :=
  (∀ p ∈ P, p.1 ∈ D ∧ p.2 ∈ D ∧ p.1 ⊆ p.2) ∧
  ∀ t ∈ D, ∃! p, p ∈ P ∧ p.1 ⊆ t ∧ t ⊆ p.2

/-- Add the squarefree generators in H to the Stanley–Reisner ideal of B. -/
def ideal (B : Set (Finset W)) (H : Finset (Finset W)) : Set (Finset W) :=
  {t | t ∉ B ∨ ∃ h ∈ H, h ⊆ t}

theorem upward {B : Set (Finset W)} (hb : Complex B) {H : Finset (Finset W)}
    {t u : Finset W} (ht : t ∈ ideal B H) (hu : t ⊆ u) : u ∈ ideal B H := by
  rcases ht with h | ⟨s, hs, h⟩
  · exact .inl (fun h' => h (hb.2 _ h' _ hu))
  exact .inr ⟨s, hs, h.trans hu⟩

variable [DecidableEq W]

def star (B : Set (Finset W)) (s : Finset W) := {u | u ∪ s ∈ B}

omit [DecidableEq W] in
theorem is_complex {r : ℕ} {B : Set (Finset W)} (h : Constructible r B) : Complex B := by
  induction h with
  | simplex => exact ⟨empty_subset _, fun _ hs _ ht => ht.trans hs⟩
  | glue _ _ _ h₁ h₂ _ =>
    refine ⟨.inl h₁.1, ?_⟩
    rintro u (hu | hu) t ht
    · exact .inl (h₁.2 _ hu _ ht)
    exact .inr (h₂.2 _ hu _ ht)

theorem star_constructible {r : ℕ} {B : Set (Finset W)} (h : Constructible r B)
    {s : Finset W} (hs : s ∈ B) : Constructible r (star B s) := by
  induction h with
  | simplex t =>
    have he : star {u | u ⊆ t} s = {u | u ⊆ t} := by
      ext u
      exact ⟨fun h => subset_union_left.trans h, fun h => union_subset h hs⟩
    rw [he]
    exact .simplex _
  | @glue n K L hk hl _ ihk ihl ih =>
    by_cases h₁ : s ∈ K
    · by_cases h₂ : s ∈ L
      · exact Constructible.glue (ihk h₁) (ihl h₂) (ih ⟨h₁, h₂⟩)
      have he : star (K ∪ L) s = star K s := by
        ext u
        exact ⟨fun h => Or.resolve_right h (fun hu =>
          h₂ ((is_complex hl).2 _ hu _ subset_union_right)), fun h => .inl h⟩
      rw [he]
      exact ihk h₁
    have he : star (K ∪ L) s = star L s := by
      ext u
      exact ⟨fun h => Or.resolve_left h (fun hu =>
        h₁ ((is_complex hk).2 _ hu _ subset_union_right)), fun h => .inr h⟩
    rw [he]
    exact ihl (Or.resolve_left hs h₁)

end TruthMines.StanleyIdeal
