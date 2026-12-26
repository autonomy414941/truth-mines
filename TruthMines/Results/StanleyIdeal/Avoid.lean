module

public import TruthMines.Results.StanleyIdeal.Certificate

/-!
# Requiring an omission of each specified color

For a simplex the expansion used below requires at least one missing
vertex of each color outside the simplex. More generally, only omissions
from a designated subset R are counted. This gives a direct constructible
decomposition by splitting on a single candidate omission.
-/

@[expose] public section

namespace TruthMines.Results.StanleyIdeal

open Finset

open Core.Combinatorics

variable {V W : Type} [DecidableEq V] [DecidableEq W]
  {p : W → V} {U R : Finset W} {D : Finset V} {z : W}

def avoid (p : W → V) (U R : Finset W) (D : Finset V) : Set (Finset W) :=
  {u | u ⊆ U ∧ ∀ v ∈ D, ∃ t ∈ R, p t = v ∧ t ∉ u}

private theorem first_part (hz : z ∈ R) {u : Finset W} (hu : u ⊆ U) (hn : z ∉ u) :
    u ∈ avoid p U R D ↔ u ∈ avoid p (U.erase z) (R.erase z) (D.erase (p z)) := by
  constructor
  · intro h
    refine ⟨subset_erase.mpr ⟨hu, hn⟩, ?_⟩
    intro v hv
    obtain ⟨hne, hv⟩ := mem_erase.mp hv
    obtain ⟨t, ht, he, hm⟩ := h.2 v hv
    exact ⟨t, mem_erase.mpr ⟨fun h => hne (he.symm.trans (congrArg p h)), ht⟩, he, hm⟩
  intro h
  refine ⟨hu, ?_⟩
  intro v hv
  by_cases he : v = p z
  · exact ⟨z, hz, he.symm, hn⟩
  obtain ⟨t, ht, ht'⟩ := h.2 v (mem_erase.mpr ⟨he, hv⟩)
  exact ⟨t, (mem_erase.mp ht).2, ht'⟩

private theorem split_avoid (hz : z ∈ R) (D : Finset V) :
    avoid p U R D =
      avoid p (U.erase z) (R.erase z) (D.erase (p z)) ∪ avoid p U (R.erase z) D := by
  ext u
  constructor
  · intro h
    by_cases hn : z ∈ u
    · right
      refine ⟨h.1, ?_⟩
      intro v hv
      obtain ⟨t, ht, he, hm⟩ := h.2 v hv
      exact ⟨t, mem_erase.mpr ⟨fun e => hm (e.symm ▸ hn), ht⟩, he, hm⟩
    exact .inl ((first_part hz h.1 hn).mp h)
  rintro (h | h)
  · have hs := subset_erase.mp h.1
    exact (first_part hz hs.1 hs.2).mpr h
  refine ⟨h.1, ?_⟩
  intro v hv
  obtain ⟨t, ht, ht'⟩ := h.2 v hv
  exact ⟨t, (mem_erase.mp ht).2, ht'⟩

private theorem both_parts (p : W → V) (U R : Finset W) (D : Finset V) (z : W) :
    avoid p (U.erase z) (R.erase z) (D.erase (p z)) ∩ avoid p U (R.erase z) D =
      avoid p (U.erase z) (R.erase z) D := by
  ext u
  exact ⟨fun h => ⟨h.1.1, h.2.2⟩, fun h =>
    ⟨⟨h.1, fun v hv => h.2 v (mem_erase.mp hv).2⟩, ⟨h.1.trans (erase_subset _ _), h.2⟩⟩⟩

theorem avoid_constructible (hru : R ⊆ U) (hd : D ⊆ R.image p) :
    Constructible (U.card - D.card) (avoid p U R D) := by
  induction R using Finset.strongInductionOn generalizing D U with
  | _ R ih =>
    rcases D.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · simpa [avoid] using Constructible.simplex U
    obtain ⟨z, hz, rfl⟩ := mem_image.mp (hd hv)
    have hzu := hru hz
    have hr : R.erase z ⊂ R := erase_ssubset hz
    have hs : R.erase z ⊆ U.erase z := erase_subset_erase _ hru
    have hd' : D.erase (p z) ⊆ (R.erase z).image p := by
      intro j hj
      obtain ⟨hne, hj⟩ := mem_erase.mp hj
      obtain ⟨t, ht, rfl⟩ := mem_image.mp (hd hj)
      exact mem_image.mpr ⟨t, mem_erase.mpr ⟨fun he => hne (congrArg p he), ht⟩, rfl⟩
    have h₁ := ih _ hr hs hd'
    have hcard : (U.erase z).card - (D.erase (p z)).card = U.card - D.card := by
      have := card_erase_add_one hzu
      have := card_erase_add_one hv
      omega
    rw [hcard] at h₁
    rw [split_avoid hz D]
    by_cases he : D ⊆ (R.erase z).image p
    · have h₂ := ih _ hr (hs.trans (erase_subset _ _)) he
      have h₃ := ih _ hr hs he
      have hle := (card_le_card he).trans (card_image_le.trans (card_le_card hs))
      have hstep : U.card - D.card = (U.erase z).card - D.card + 1 := by
        have := card_erase_add_one hzu
        omega
      rw [hstep] at h₁ h₂ ⊢
      apply Constructible.glue h₁ h₂
      rwa [both_parts]
    have hn : avoid p U (R.erase z) D = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro u hu
      apply he
      intro v hv
      obtain ⟨t, ht, ht', _⟩ := hu.2 v hv
      exact mem_image.mpr ⟨t, ht, ht'⟩
    rwa [hn, Set.union_empty]

end TruthMines.Results.StanleyIdeal
