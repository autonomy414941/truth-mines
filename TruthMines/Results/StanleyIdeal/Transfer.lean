module

public import TruthMines.Results.StanleyIdeal.Depth
public import TruthMines.Results.StanleyIdeal.Restriction

/-!
# Passing any deficit to a squarefree monomial ideal

A partition of the enlarged ideal always supplies a partition of the
base complex whose upper endpoint sizes are lower by precisely the
number of additional variables. The ordinary depth certificate gains
the same number.
-/

@[expose] public section

namespace TruthMines.Results.StanleyIdeal

open TruthMines.Core.Combinatorics.BlockExpansion

open Finset

open Core.Combinatorics
open scoped Classical

variable {V : Type} [Fintype V] {K : Set (Finset V)} {r : ℕ}

/-- The properties of the specific word ideal, before forgetting
its labels and the distinguished copy of each original site. -/
theorem word_ideal [Nonempty V] [DecidableEq V] [Fintype (Missing K)]
    (hb : Constructible r K) (hr : r ≤ Fintype.card V) :
    let D := ideal (ambient K) (generators K)
    let c := Fintype.card (Ground K) - Fintype.card V
    D.Nonempty ∧ ∅ ∉ D ∧ (∀ s ∈ D, ∀ t, s ⊆ t → t ∈ D) ∧
      c + r ≤ Fintype.card (Ground K) ∧ KoszulBound D (c + r) := by
  have hk := is_complex hb
  have hc := ambient_complex hk
  let w : Word K := fun _ => none
  have hs : Function.Surjective (Prod.fst : Ground K → V) := fun v => ⟨(v, none), rfl⟩
  have hn : Fintype.card V ≤ Fintype.card (Ground K) := Fintype.card_le_of_surjective _ hs
  have hcard : Fintype.card (Ground K) - Fintype.card V + r ≤ Fintype.card (Ground K) := by
    omega
  refine ⟨⟨piece w, .inr ⟨_, piece_generator w, Subset.rfl⟩⟩,
    ?_, fun _ h _ h' => upward hc h h', hcard, ?_⟩
  · rintro (hn | ⟨a, ha, he⟩)
    · exact hn hc.1
    obtain ⟨v, _, rfl⟩ := mem_image.mp ha
    obtain ⟨i, hi⟩ := piece_nonempty v
    exact notMem_empty _ (he hi)
  apply ideal_bound (expanded_constructible hb hs) hcard
  · intro a ha
    obtain ⟨z, _, rfl⟩ := mem_image.mp ha
    exact piece_mem hk z
  intro a ha b hb' hne
  obtain ⟨z, _, rfl⟩ := mem_image.mp ha
  obtain ⟨u, _, rfl⟩ := mem_image.mp hb'
  exact incompatible hk (fun he => hne (congrArg piece he))

theorem transfer [Nonempty V] (hb : Constructible r K) (hr : r ≤ Fintype.card V) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (D : Set (Finset W)) (c : ℕ), D.Nonempty ∧ ∅ ∉ D ∧
        (∀ s ∈ D, ∀ t, s ⊆ t → t ∈ D) ∧ c + r ≤ Fintype.card W ∧
        KoszulBound D (c + r) ∧ ∀ P, Partitions D P →
          ∃ Q, Partitions K Q ∧ ∀ q ∈ Q, ∃ p ∈ P, p.2.card = c + q.2.card := by
  let _ := Fintype.ofFinite (Missing K)
  obtain ⟨hne, h₀, hu, hc, h⟩ := word_ideal hb hr
  exact ⟨Ground K, inferInstance, inferInstance, ideal (ambient K) (generators K),
    Fintype.card (Ground K) - Fintype.card V, hne, h₀, hu, hc, h,
    fun _ hp => restrict_partition (is_complex hb) hp⟩

end TruthMines.Results.StanleyIdeal
