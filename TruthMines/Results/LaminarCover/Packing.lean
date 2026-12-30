module

public import TruthMines.Results.LaminarCover.Statement


/-! Disjoint extraction and the cost bound for any packing. -/

public section

namespace TruthMines.Results.LaminarCover

open Finset


variable {ι α : Type*} {S : ι → Finset α} {w : ι → ℤ}
  {x : α → ℕ} {D : Finset ι}

/-- A disjoint subfamily with the same union exists even with duplicate sets. -/
theorem extract_cut (h : Nested S) (F : Finset ι) :
    ∃ D ⊆ F, Cut S D ∧ ∀ i ∈ F, ∃ j ∈ D, S i ⊆ S j := by
  classical
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_cases hf : F.Nonempty
    · obtain ⟨i, hi, hi'⟩ := F.exists_max_image (fun j => #(S j)) hf
      let G := F.filter (fun j => Disjoint (S i) (S j))
      have hgf : G ⊂ F := by
        refine filter_ssubset.mpr ⟨i, hi, ?_⟩
        obtain ⟨a, ha⟩ := h.1 i
        exact fun hd => disjoint_left.mp hd ha ha
      obtain ⟨E, he, hd, hc⟩ := ih G hgf
      refine ⟨insert i E, insert_subset hi (he.trans hgf.1), ?_, ?_⟩
      · rw [Cut, coe_insert, Set.pairwiseDisjoint_insert]
        exact ⟨hd, fun j hj _ => (mem_filter.mp (he hj)).2⟩
      · intro j hj
        by_cases hji : Disjoint (S i) (S j)
        · obtain ⟨k, hk, hsub⟩ := hc j (mem_filter.mpr ⟨hj, hji⟩)
          exact ⟨k, mem_insert_of_mem hk, hsub⟩
        · refine ⟨i, mem_insert_self .., ?_⟩
          rcases (h.2 i j).resolve_left hji with hsub | hsub
          · exact (eq_of_subset_of_card_le hsub (hi' j hj)).symm.subset
          · exact hsub
    · rw [not_nonempty_iff_eq_empty.mp hf]
      exact ⟨∅, Subset.rfl, by simp [Cut], by simp⟩

variable [Fintype α] [DecidableEq α]

/-- Weak duality does not need laminarity. -/
theorem cut_bound (h : Covers S w x) (hd : Cut S D) :
    (∑ i ∈ D, w i) ≤ ((∑ a, x a : ℕ) : ℤ) := by
  calc
    _ ≤ ∑ i ∈ D, ((∑ a ∈ S i, x a : ℕ) : ℤ) :=
      sum_le_sum (fun i _ => h i)
    _ = ((∑ a ∈ D.biUnion S, x a : ℕ) : ℤ) := by
      rw [sum_biUnion hd, Nat.cast_sum]
    _ ≤ _ := Int.ofNat_le.mpr (sum_le_sum_of_subset (subset_univ _))

/-- A certificate accounts for every unit of the total cost once. -/
theorem certified_exact (hd : Certifies S w x D) :
    (∑ i ∈ D, w i) = ((∑ a, x a : ℕ) : ℤ) := by
  have hs : (∑ a ∈ D.biUnion S, x a) = ∑ a, x a := by
    refine sum_subset (subset_univ _) ?_
    intro a _ ha
    exact Nat.eq_zero_of_not_pos (fun hp => ha (mem_biUnion.mpr (hd.2.2 a hp)))
  rw [← hs, sum_biUnion hd.1, Nat.cast_sum]
  exact sum_congr rfl hd.2.1

end TruthMines.Results.LaminarCover
