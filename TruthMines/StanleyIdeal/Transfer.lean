module

public import TruthMines.StanleyIdeal.Depth
public import TruthMines.StanleyIdeal.Restriction

/-!
# Passing any deficit to a squarefree monomial ideal

A partition of the enlarged ideal always supplies a partition of the
base complex whose upper endpoint sizes are lower by precisely the
number of additional variables. The ordinary depth certificate gains
the same number.
-/

@[expose] public section

namespace TruthMines.StanleyIdeal

open Finset

open NonpartitionableBall
open scoped Classical

variable {V : Type} [Fintype V] {K : Set (Finset V)} {r : ℕ}

theorem transfer [Nonempty V] (hb : Constructible r K) (hr : r ≤ Fintype.card V) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (D : Set (Finset W)) (c : ℕ), D.Nonempty ∧ ∅ ∉ D ∧
        (∀ s ∈ D, ∀ t, s ⊆ t → t ∈ D) ∧ c + r ≤ Fintype.card W ∧
        KoszulBound D (c + r) ∧ ∀ P, Partitions D P →
          ∃ Q, Partitions K Q ∧ ∀ q ∈ Q, ∃ p ∈ P, p.2.card = c + q.2.card := by
  let _ := Fintype.ofFinite (Missing K)
  have hk := is_complex hb
  have hc := ambient_complex hk
  let w : Word K := fun _ => none
  have hs : Function.Surjective (Prod.fst : Ground K → V) := fun v => ⟨(v, none), rfl⟩
  have hn : Fintype.card V ≤ Fintype.card (Ground K) := Fintype.card_le_of_surjective _ hs
  have hcard : Fintype.card (Ground K) - Fintype.card V + r ≤ Fintype.card (Ground K) := by
    omega
  refine ⟨Ground K, inferInstance, inferInstance, ideal (ambient K) (generators K),
    Fintype.card (Ground K) - Fintype.card V, ⟨piece w, .inr ⟨_, piece_generator w, Subset.rfl⟩⟩,
    ?_, fun _ h _ h' => upward hc h h', hcard, ?_, fun _ h => restrict_partition hk h⟩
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

end TruthMines.StanleyIdeal
