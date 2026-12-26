module

public import TruthMines.Results.StanleyIdeal.Join

/-!
# Repeated joins of a constructible complex

The ground set is a product. The faces are exactly those sets whose
rows are all faces.
-/

@[expose] public section

namespace TruthMines.Results.StanleyIdeal

open Finset

open Core.Combinatorics

variable {I V : Type} [DecidableEq I] [DecidableEq V] [Fintype V]
  {K : Set (Finset V)} {r : ℕ}

private def partialJoin (s : Finset I) (K : Set (Finset V)) :=
  {t : Finset (I × V) | (∀ i ∈ s, row t i ∈ K) ∧ ∀ z ∈ t, z.1 ∈ s}

private theorem next (s : Finset I) (i : I) (hi : i ∉ s) :
    partialJoin (insert i s) K = extend i (partialJoin s K) K := by
  ext t
  let u := t.filter fun z => z.1 ≠ i
  have he (j) (hj : j ∈ s) : row u j = row t j := by
    have hn : j ≠ i := fun h => hi (h ▸ hj)
    ext v
    simp [u, hn]
  constructor
  · rintro ⟨h, h'⟩
    refine ⟨⟨fun j hj => ?_, ?_⟩, h i (mem_insert_self _ _)⟩
    · change row u j ∈ K
      rw [he j hj]
      exact h j (mem_insert_of_mem hj)
    intro z hz
    obtain ⟨hz, hn⟩ := mem_filter.mp hz
    exact (mem_insert.mp (h' _ hz)).resolve_left hn
  rintro ⟨⟨h, h'⟩, hi'⟩
  constructor
  · intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · exact hi'
    rw [← he j hj]
    exact h j hj
  intro z hz
  by_cases hn : z.1 = i
  · exact mem_insert.mpr (.inl hn)
  exact mem_insert_of_mem (h' _ (mem_filter.mpr ⟨hz, hn⟩))

private theorem partial_constructible (s : Finset I) (hk : Constructible r K) :
    Constructible (s.card * r) (partialJoin s K) := by
  induction s using Finset.induction_on with
  | empty =>
    have he : partialJoin (∅ : Finset I) K = {t | t ⊆ ∅} := by
      ext t
      constructor
      · exact fun h z hz => (notMem_empty _ (h.2 z hz)).elim
      exact fun h => ⟨fun i hi => (notMem_empty i hi).elim,
        fun z hz => (notMem_empty z (h hz)).elim⟩
    rw [he, card_empty, Nat.zero_mul]
    exact .simplex ∅
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi, Nat.succ_mul, next s i hi]
    apply extend_constructible ih hk
    exact fun _ h _ hz hn => hi (hn ▸ h.2 _ hz)

def power (I : Type) [DecidableEq I] (K : Set (Finset V)) :=
  {t : Finset (I × V) | ∀ i, row t i ∈ K}

theorem power_constructible (I : Type) [Fintype I] [DecidableEq I] (hk : Constructible r K) :
    Constructible (Fintype.card I * r) (power I K) := by
  have he : power I K = partialJoin univ K := by
    ext t
    exact ⟨fun h => ⟨fun i _ => h i, fun _ _ => mem_univ _⟩,
      fun h i => h.1 i (mem_univ _)⟩
  rw [he, ← card_univ]
  exact partial_constructible _ hk

end TruthMines.Results.StanleyIdeal
