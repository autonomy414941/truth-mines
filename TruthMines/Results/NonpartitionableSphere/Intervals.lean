module

public import TruthMines.Results.NonpartitionableSphere.Boundary

/-!
# Restricting arbitrary boundary partitions

Keep exactly the intervals meeting the distinguished slice and drop
that row from each endpoint. Coverage and uniqueness descend. A top
can lose at most the rank of one factor, only one more than the rank
of the ridge we fixed.
-/

@[expose] public section

namespace TruthMines.Results.NonpartitionableSphere

open Finset

open Core.Combinatorics StanleyIdeal

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  {K : Set (Finset V)} {a : Finset V} {d : ℕ}

theorem slice_partition (hk : Constructible (d + 1) K)
    (hr : ∀ f, Facet K f → f.card = d + 1) (ha : SingleRidge K d a)
    {P : Set (Finset (Option I × V) × Finset (Option I × V))}
    (hp : Partitions (boundary (power (Option I) K) (sphereRank I d)) P) :
    ∃ Q, Partitions (power I K) Q ∧
      ∀ q ∈ Q, ∃ p ∈ P, p.2.card ≤ d + 1 + q.2.card := by
  let project := fun p : Finset (Option I × V) × Finset (Option I × V) =>
    (rest p.1, rest p.2)
  let Q := {q | ∃ p ∈ P, row p.1 none ⊆ a ∧ a ⊆ row p.2 none ∧ project p = q}
  have sub := boundary_sub (d := sphereRank I d)
    (power_constructible (Option I) hk).isComplex
  refine ⟨Q, ⟨?_, ?_⟩, ?_⟩
  · rintro q ⟨p, h, _, _, rfl⟩
    obtain ⟨hl, hu, he⟩ := hp.1 p h
    refine ⟨rest_mem (sub hl), rest_mem (sub hu), ?_⟩
    apply rows_sub.mpr
    intro i
    exact show row (rest p.1) i ⊆ row (rest p.2) i by
      rw [row_rest, row_rest]
      exact rows_sub.mp he _
  · intro s hs
    obtain ⟨p, ⟨h, hl, hu⟩, uniq⟩ := hp.2 _ (whole_slice hr ha hs)
    obtain ⟨h₁, h₂⟩ := to_prepend.mp hl
    obtain ⟨h₃, h₄⟩ := from_prepend.mp hu
    refine ⟨project p, ⟨⟨p, h, h₁, h₃, rfl⟩, h₂, h₄⟩, ?_⟩
    rintro q ⟨⟨v, hv, hl', hu', rfl⟩, hlo, hup⟩
    exact congrArg project (uniq v ⟨hv, to_prepend.mpr ⟨hl', hlo⟩, from_prepend.mpr ⟨hu', hup⟩⟩)
  rintro q ⟨p, h, _, _, rfl⟩
  obtain ⟨f, hf, he⟩ := enlarge (sub (hp.1 _ h).2.1 none)
  refine ⟨p, h, ?_⟩
  rw [size_split]
  exact Nat.add_le_add_right ((card_le_card he).trans (hr f hf).le) _

end TruthMines.Results.NonpartitionableSphere
