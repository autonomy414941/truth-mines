module

public import TruthMines.Results.StanleyPowers.Spare
public import TruthMines.Results.StanleyIdeal.Deficit
public import TruthMines.Results.StanleyIdeal.Squarefree

/-!
# Simultaneous deficits on the two sides

A word filter controls the ideal, and the spare filter controls its
quotient. Thus the same squarefree ideal supplies both obstructions
and the depth certificate.
-/

@[expose] public section

namespace TruthMines.Results.StanleyPowers

open Finset StanleyIdeal StanleyDeficit Core.Combinatorics

variable {V W : Type} [Fintype V] [Fintype W]

def Short (D : Set (Finset W)) (k r : ℕ) :=
  ∀ P : Finset (Space W), Decomposes D P → ∃ p ∈ P, p.free.card + k < r

private theorem proper {B : Set (Finset V)} {k d : ℕ} (h : Complex B)
    (hd : d ≤ Fintype.card V) (hb : ∀ Q, Partitions B Q → ∃ q ∈ Q, q.2.card + k < d) :
    univ ∉ B := by
  intro hi
  let Q : Set (Finset V × Finset V) := {(∅, univ)}
  have hp : Partitions B Q := by
    constructor
    · rintro p (rfl : p = (∅, univ))
      exact ⟨h.1, hi, empty_subset _⟩
    exact fun s _ => ⟨_, ⟨rfl, empty_subset _, subset_univ s⟩, fun _ he => he.1⟩
  obtain ⟨q, hq, hl⟩ := hb Q hp
  obtain rfl : q = (∅,univ) := hq
  simp only [card_univ] at hl
  omega

omit [Fintype V] in
private theorem pull [DecidableEq W] {D : Set (Finset W)} {B : Set (Finset V)}
    {k d c : ℕ} (hb : ∀ Q, Partitions B Q → ∃ q ∈ Q, q.2.card + k < d)
    (h : ∀ P, Partitions D P →
      ∃ Q, Partitions B Q ∧ ∀ q ∈ Q, ∃ p ∈ P, p.2.card = c + q.2.card) :
    Short D k (c + d) := by
  intro P hp
  obtain ⟨L, hl, hf⟩ := squarefree_partition hp
  obtain ⟨Q, hq, he⟩ := h L hl
  obtain ⟨q, hmem, hs⟩ := hb Q hq
  obtain ⟨l, hmem', hc⟩ := he q hmem
  obtain ⟨p, hmem'', ht⟩ := hf l hmem'
  have := card_le_card ht
  exact ⟨p, hmem'', by omega⟩

theorem simultaneous (k : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (D : Set (Finset W)) (r : ℕ),
      ∅ ∉ D ∧ (∀ s ∈ D, ∀ t, s ⊆ t → t ∈ D) ∧ r ≤ Fintype.card W ∧
        KoszulBound D r ∧ Short D k r ∧ Short Dᶜ k r := by
  classical
  obtain ⟨V, _, _, B, d, hb, hd, hq⟩ := deficits k
  let _ := Fintype.ofFinite (Missing B)
  obtain ⟨_, h₀, hu, hc, h⟩ := word_ideal hb hd
  have hk := is_complex hb
  exact ⟨Ground B, inferInstance, inferInstance, ideal (ambient B) (generators B),
    Fintype.card (Ground B) - Fintype.card V + d, h₀, hu, hc, h,
    pull hq (fun _ hp => restrict_partition hk hp),
    pull hq (fun _ hp => spare_partition hk (proper hk hd hq) hp)⟩

end TruthMines.Results.StanleyPowers
