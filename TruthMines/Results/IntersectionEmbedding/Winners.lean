module

public import Mathlib.Data.Finset.Max
public import TruthMines.Results.IntersectionEmbedding.Coherence

/-!
# Forcing every column of a large set to be first on some row

Larger priority means earlier deletion. We only compare coordinates absent
from the row. The priority function is allowed to be different on each row.
-/

@[expose] public section

namespace TruthMines.Results.IntersectionEmbedding

open Finset

variable {B : Type}

/-- Repeatedly remove a winner from the remaining set. -/
private theorem chain (d : Test B → Bool)
    (win : ∀ s : Finset B, s.Nonempty → ∃ i ∈ s, ∀ j ∈ s, i ≠ j → d (s, i, j) = true)
    (s : Finset B) :
    ∃ L, Nested L ∧ (∀ t ∈ L, t ⊆ s) ∧
      ∀ i ∈ s, ∃ t ∈ L, i ∈ t ∧ ∀ j ∈ t, i ≠ j → d (t, i, j) = true := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : s.Nonempty
    · obtain ⟨i, hi, hw⟩ := win s h
      obtain ⟨L, hn, hs, he⟩ := ih (s.erase i) (erase_ssubset hi)
      have sub (t) (ht : t ∈ L) := (hs t ht).trans (erase_subset i s)
      refine ⟨insert s L, ?_, ?_, ?_⟩
      · intro t ht u hu
        rcases mem_insert.mp ht with rfl | ht' <;> rcases mem_insert.mp hu with rfl | hu'
        · exact .inl Subset.rfl
        · exact .inr (sub u hu')
        · exact .inl (sub t ht')
        · exact hn t ht' u hu'
      · intro t ht
        rcases mem_insert.mp ht with rfl | ht
        · exact Subset.rfl
        exact sub t ht
      · intro j hj
        by_cases heq : j = i
        · subst j
          exact ⟨s, mem_insert_self .., hi, hw⟩
        obtain ⟨t, ht, h₁, h₂⟩ := he j (mem_erase.mpr ⟨heq, hj⟩)
        exact ⟨t, mem_insert_of_mem ht, h₁, h₂⟩
    · exact ⟨∅, by simp [Nested], by simp, fun i hi => (h ⟨i, hi⟩).elim⟩

/-- A fixed finite matrix without a four-crown, in which any row-wise
priorities force a large set of first deletions. -/
theorem exists_winners (k : ℕ) :
    ∃ (R X : Type) (_ : Finite R) (_ : Finite X) (Z : R → X → Prop),
      CrownFree Z ∧ ∀ w : R → X → ℕ, ∃ e : Fin k ↪ X, ∀ i, ∃ r, ¬Z r (e i) ∧
        ∀ j, i ≠ j → ¬Z r (e j) → w r (e j) ≤ w r (e i) := by
  classical
  obtain ⟨T, hT, Z, hz, hc⟩ := exists_coherent (Fin k)
  refine ⟨Finset (Fin k) × T, Fin k × T, inferInstance, inferInstance, Z, hz, fun w => ?_⟩
  obtain ⟨d, hd⟩ := hc fun r x y => decide (w r y ≤ w r x)
  have win (s : Finset (Fin k)) (hs : s.Nonempty) :
      ∃ i ∈ s, ∀ j ∈ s, i ≠ j → d (s, i, j) = true := by
    obtain ⟨r, x, _, he⟩ := hd {s} (by simp [Nested])
    obtain ⟨i, hi, hm⟩ := exists_max_image s (fun j => w (s, r s) (j, x j)) hs
    refine ⟨i, hi, fun j hj hn => ?_⟩
    rw [← he s (mem_singleton_self _) i hi j hj hn]
    exact decide_eq_true (hm j hj)
  obtain ⟨L, hn, _, hL⟩ := chain d win univ
  obtain ⟨r, x, he, ht⟩ := hd L hn
  refine ⟨⟨fun i => (i, x i), fun _ _ h => congrArg Prod.fst h⟩, fun i => ?_⟩
  obtain ⟨s, hs, hi, hw⟩ := hL i (mem_univ _)
  refine ⟨(s, r s), fun h => (he s hs i).mp h hi, fun j hij h => ?_⟩
  have hj : j ∈ s := Classical.byContradiction fun hn' => h ((he s hs j).mpr hn')
  exact of_decide_eq_true ((ht s hs i hi j hj hij).trans (hw j hj hij))

end TruthMines.Results.IntersectionEmbedding
