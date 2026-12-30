module

public import Mathlib.Combinatorics.SetFamily.Shatter
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Fintype.Powerset

/-!
# Counting antipodal sign families and their Hamming neighborhoods

Fixing the sign at one coordinate reduces the shattering bound by one.
This accounts for both the factor two and the dimension shift in Cover's bound.
-/

@[expose] public section

namespace TruthMines.Core.Combinatorics

open Finset
open scoped symmDiff

/-- The volume of a radius-`k` Hamming ball in the binary `n`-cube. -/
def binomialVolume (n k : ℕ) : ℕ := ∑ j ∈ range (k + 1), n.choose j

variable {ι : Type*} [DecidableEq ι]

private def smallSubsets (s : Finset ι) (k : ℕ) :=
  (range (k + 1)).biUnion (fun j => s.powersetCard j)

private theorem mem_smallSubsets {s t : Finset ι} {k : ℕ} :
    t ∈ smallSubsets s k ↔ t ⊆ s ∧ t.card ≤ k := by
  simp only [smallSubsets, mem_biUnion, mem_range, mem_powersetCard]
  constructor
  · rintro ⟨j, hj, h, rfl⟩
    exact ⟨h, by omega⟩
  · rintro ⟨h, ht⟩
    exact ⟨_, by omega, h, rfl⟩

private theorem card_smallSubsets_le (s : Finset ι) (k : ℕ) :
    (smallSubsets s k).card ≤ binomialVolume s.card k := by
  simpa only [smallSubsets, binomialVolume, card_powersetCard] using
    (card_biUnion_le (s := range (k + 1)) (t := fun j => s.powersetCard j))

variable [Fintype ι]

private theorem shatters_insert_of_antipodal {A : Finset (Finset ι)} {a : ι}
    (hc : ∀ u ∈ A, uᶜ ∈ A) {s : Finset ι}
    (hs : (A.filter (a ∉ ·)).Shatters s) : A.Shatters (insert a s) := by
  classical
  have extend (t : Finset ι) (ha : a ∉ t) (ht : t ⊆ insert a s) :
      ∃ u ∈ A, insert a s ∩ u = t := by
    have ht' : t ⊆ s := fun i hi => (mem_insert.mp (ht hi)).resolve_left
      (fun h => ha (h ▸ hi))
    obtain ⟨u, hu, he⟩ := hs ht'
    exact ⟨u, (mem_filter.mp hu).1, (insert_inter_of_notMem (mem_filter.mp hu).2).trans he⟩
  intro t ht
  by_cases ha : a ∈ t
  · obtain ⟨u, hu, he⟩ := extend (insert a s \ t) (by simp [ha]) sdiff_subset
    refine ⟨uᶜ, hc u hu, ?_⟩
    ext i
    have H := Finset.ext_iff.mp he i
    simp only [mem_inter, mem_compl, mem_sdiff] at H ⊢
    exact ⟨fun h => by by_contra h'; exact h.2 (H.mpr ⟨h.1, h'⟩).2,
      fun h => ⟨ht h, fun hi => (H.mp ⟨ht h, hi⟩).2 h⟩⟩
  · exact extend t ha ht

/-- An antipodal family with no shattered set of size greater than `d+1`
has at most `2 V(n-1,d)` members, including in degenerate configurations. -/
theorem card_antipodal_le (A : Finset (Finset ι)) (a : ι) (d : ℕ)
    (hc : ∀ u ∈ A, uᶜ ∈ A) (hd : ∀ s, A.Shatters s → s.card ≤ d + 1) :
    A.card ≤ 2 * binomialVolume (Fintype.card ι - 1) d := by
  classical
  let B := A.filter (a ∉ ·)
  have hsh : B.shatterer ⊆ smallSubsets (univ.erase a) d := by
    intro s hs
    have h := mem_shatterer.mp hs
    obtain ⟨u, hu, hsu⟩ := h.exists_superset
    have ha : a ∉ s := fun ha => (mem_filter.mp hu).2 (hsu ha)
    have hc' := hd _ (shatters_insert_of_antipodal hc h)
    rw [card_insert_of_notMem ha] at hc'
    exact mem_smallSubsets.mpr ⟨fun i hi => mem_erase.mpr
      ⟨fun e => ha (e ▸ hi), mem_univ _⟩, by omega⟩
  have hB := (card_le_card_shatterer B).trans
    ((card_le_card hsh).trans (card_smallSubsets_le _ _))
  have hsub : A ⊆ B ∪ B.image (·ᶜ) := by
    intro u hu
    by_cases ha : a ∈ u
    · exact mem_union_right _ (mem_image.mpr ⟨uᶜ,
        mem_filter.mpr ⟨hc u hu, by simpa using ha⟩, compl_compl u⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hu, ha⟩)
  have hsum := (card_le_card hsub).trans (card_union_le ..)
  have hi : (B.image (·ᶜ)).card ≤ B.card := card_image_le
  simp only [card_erase_of_mem (mem_univ a), card_univ] at hB
  omega

/-- A family of fewer than a cube's worth of radius-`t` balls leaves a sign
assignment at distance greater than `t` from every center. -/
theorem exists_far_signs (A : Finset (Finset ι)) (t : ℕ)
    (h : A.card * binomialVolume (Fintype.card ι) t < 2 ^ Fintype.card ι) :
    ∃ z : Finset ι, ∀ u ∈ A, t < (u ∆ z).card := by
  classical
  let B := smallSubsets (univ : Finset ι) t
  let C := (A ×ˢ B).image (fun p => p.1 ∆ p.2)
  have hB : B.card ≤ binomialVolume (Fintype.card ι) t := by
    simpa only [card_univ] using card_smallSubsets_le (univ : Finset ι) t
  have hC : C.card < (univ : Finset (Finset ι)).card := by
    rw [card_univ, Fintype.card_finset]
    exact (card_image_le.trans ((card_product A B).le.trans
      (Nat.mul_le_mul_left _ hB))).trans_lt h
  obtain ⟨z, _, hz⟩ := exists_mem_notMem_of_card_lt_card hC
  refine ⟨z, fun u hu => ?_⟩
  by_contra! hle
  exact hz (mem_image.mpr ⟨(u, u ∆ z), mem_product.mpr
    ⟨hu, mem_smallSubsets.mpr ⟨subset_univ _, hle⟩⟩, symmDiff_symmDiff_cancel_left ..⟩)

end TruthMines.Core.Combinatorics
