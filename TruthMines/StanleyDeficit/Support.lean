module

public import TruthMines.StanleyDeficit.Spaces

/-!
# Existence of Stanley decompositions

Partition by exact support. In the summand indexed by this support
take the corresponding squarefree monomial and allow just those
variables to grow.
-/

@[expose] public section

namespace TruthMines.StanleyDeficit

open Finset

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

private def piece (s : Finset (I × V)) : Space (I × V) :=
  ⟨fun z => if z ∈ s then 1 else 0, s⟩

omit [Fintype V] [Fintype I] in
private theorem covers_iff (s : Finset (I × V)) (a : I × V → ℕ) :
    (piece s).contains a ↔ ∀ z, z ∈ s ↔ 0 < a z := by
  constructor
  · intro h z
    by_cases hz : z ∈ s
    · simpa [piece, hz, Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero] using (h z).1
    have he := (h z).2 hz
    simp [piece, hz] at he
    simp [hz, he]
  intro h z
  by_cases hz : z ∈ s
  · simpa [piece, hz, Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero] using (h z).mp hz
  have he : a z = 0 := Nat.eq_zero_of_not_pos fun hn => hz ((h z).mpr hn)
  simp [piece, hz, he]

theorem exists_decomposition (I : Type) [Fintype I] [DecidableEq I] (K : Set (Finset V)) :
    ∃ P : Finset (Space (I × V)), Decomposition K P := by
  classical
  let L : Finset (Finset (I × V)) :=
    univ.filter fun s => ∀ i, (univ.filter fun v => (i, v) ∈ s) ∈ K
  refine ⟨L.image piece, ?_, ?_⟩
  · intro p hp a ha i
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hp
    have he : (univ.filter fun v => 0 < a (i, v)) =
        (univ.filter fun v => (i, v) ∈ s) := by
      ext v
      rw [mem_filter, mem_filter, (covers_iff s a).mp ha]
    rw [he]
    exact (mem_filter.mp hs).2 i
  intro a ha
  let s := univ.filter fun z => 0 < a z
  have he (z) : z ∈ s ↔ 0 < a z := by simp [s]
  have hs : s ∈ L := by
    refine mem_filter.mpr ⟨mem_univ _, fun i => ?_⟩
    simpa only [he] using ha i
  refine ⟨piece s, ⟨mem_image_of_mem _ hs, (covers_iff _ _).mpr he⟩, ?_⟩
  rintro p ⟨hp, hw⟩
  obtain ⟨t, _, rfl⟩ := mem_image.mp hp
  exact congrArg piece (Finset.ext fun z => ((covers_iff t a).mp hw z).trans (he z).symm)

end TruthMines.StanleyDeficit
