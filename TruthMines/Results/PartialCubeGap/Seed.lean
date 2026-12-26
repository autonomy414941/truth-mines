module

public import TruthMines.Results.PartialCubeGap.Paths

/-!
# The five-coordinate obstruction

Remove two stars with opposite centers from the five-cube, translating
the cube to keep the empty row. Each coordinate is used on exactly one
deleted edge. This makes the residual family maximal at dimension three.
It has twenty-five rows and twenty-six shattered masks.
-/

@[expose] public section

namespace TruthMines.Results.PartialCubeGap

open Finset

abbrev Bit := Fin 5

def omitted : Finset (Finset Bit) :=
  {{0,1},{0},{1},{2,3,4},{2,3},{2,4},{3,4}}

def seed : Finset (Finset Bit) := omittedᶜ

theorem empty_seed : ∅ ∈ seed := by decide

set_option maxHeartbeats 3200000 in
theorem steps_seed : Steps seed := by
  unfold Steps Move
  decide +kernel

set_option maxHeartbeats 3200000 in
theorem rank_seed : seed.vcDim = 3 := by decide +kernel

set_option maxHeartbeats 3200000 in
private theorem counts : seed.card = 25 ∧ seed.shatterer.card = 26 := by decide +kernel

set_option maxHeartbeats 3200000 in
private theorem strict : ∀ t ∈ omitted, 4 ≤ (insert t seed).vcDim := by decide +kernel

theorem seed_cost {D : Finset (Finset Bit)} (hs : seed ⊆ D)
    (hd : D.card = D.shatterer.card) : 4 ≤ D.vcDim := by
  have hn : seed ≠ D := by
    rintro rfl
    exact (by have := counts; omega)
  obtain ⟨t, ht, hn'⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hs,hn⟩)
  have he : t ∈ omitted := by simpa [seed] using hn'
  exact (strict t he).trans (vcDim_mono (insert_subset_iff.mpr ⟨ht,hs⟩))

end TruthMines.Results.PartialCubeGap
