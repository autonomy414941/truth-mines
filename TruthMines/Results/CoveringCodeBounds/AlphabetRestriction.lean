module

public import Mathlib.Data.Fin.VecNotation
public import TruthMines.Results.CoveringCodeBounds.PrimeRadiusFour

/-!
# Merging pairs when restricting the alphabet

Omit one letter in each position. A pair of codewords can share a
replacement if, wherever they differ, at least one uses the omitted
letter. Each original match with a word on the smaller alphabet is
then preserved. Apply this to 13 disjoint pairs in the code over
13 letters.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.CoveringCodeBounds

/-- Reduce the alphabet size by one and save one word per compatible pair. -/
theorem hasCoveringBound_of_pairs {q n R : ℕ} [NeZero q] {α : Type} [Fintype α]
    [DecidableEq α] (c : α → Word (q + 1) n)
    (cover : IsCoveringCode R (Finset.univ.image c))
    (omitAt : Word (q + 1) n) (pairs : List (α × α))
    (distinct : (pairs.map Prod.fst ++ pairs.map Prod.snd).Nodup)
    (compat : pairs.all (fun t => decide (∀ i, c t.1 i = omitAt i ∨
      c t.2 i = omitAt i ∨ c t.1 i = c t.2 i)) = true) :
    HasCoveringBound q n R (Fintype.card α - pairs.length) := by
  let used := (pairs.map Prod.fst ++ pairs.map Prod.snd).toFinset
  let project (z : Word (q + 1) n) : Word q n :=
    fun i => Function.invFun (omitAt i).succAbove (z i)
  let merge (t : α × α) : Word (q + 1) n :=
    fun i => if c t.1 i = omitAt i then c t.2 i else c t.1 i
  let singles := usedᶜ.image (fun a => project (c a))
  let merged := (pairs.map (fun t => project (merge t))).toFinset
  have count : used.card = 2 * pairs.length := by
    simp only [used, List.toFinset_card_of_nodup distinct, List.length_append,
      List.length_map, two_mul]
  refine ⟨singles ∪ merged, (Finset.card_union_le _ _).trans ?_, ?_⟩
  · have hs : singles.card ≤ usedᶜ.card := Finset.card_image_le
    have hm : merged.card ≤ pairs.length := (List.toFinset_card_le _).trans (by simp)
    rw [Finset.card_compl] at hs
    have := Finset.card_le_univ used
    omega
  intro x
  let y : Word (q + 1) n := fun i => (omitAt i).succAbove (x i)
  obtain ⟨z, hz, hd⟩ := cover y
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hz
  have pick : ∃ w, project w ∈ singles ∪ merged ∧ ∀ i, y i = c a i → y i = w i := by
    by_cases ha : a ∈ used
    · have mem (t : α × α) (ht : t ∈ pairs) : project (merge t) ∈ singles ∪ merged :=
        Finset.mem_union.mpr (.inr (List.mem_toFinset.mpr (List.mem_map.mpr ⟨t, ht, rfl⟩)))
      rcases List.mem_append.mp (List.mem_toFinset.mp ha) with hf | hs
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hf
        refine ⟨merge t, mem t ht, fun i he => ?_⟩
        have hne : c t.1 i ≠ omitAt i := he ▸ Fin.succAbove_ne (omitAt i) (x i)
        simpa [merge, hne] using he
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
        refine ⟨merge t, mem t ht, fun i he => ?_⟩
        have hne : c t.2 i ≠ omitAt i := he ▸ Fin.succAbove_ne (omitAt i) (x i)
        rcases of_decide_eq_true (List.all_eq_true.mp compat t ht) i with h | h | h
        · simpa [merge, h] using he
        · exact (hne h).elim
        · simpa [merge, h] using he
    · exact ⟨c a, Finset.mem_union.mpr (.inl
        (Finset.mem_image_of_mem _ (Finset.mem_compl.mpr ha))), fun _ h => h⟩
  obtain ⟨w, hw, agree⟩ := pick
  refine ⟨project w, hw, (Finset.card_le_card ?_).trans hd⟩
  intro i hi
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun he => (Finset.mem_filter.mp hi).2 ?_⟩
  unfold project
  rw [← agree i he]
  exact (Function.leftInverse_invFun Fin.succAbove_right_injective (x i)).symm

namespace Systematic

private def omitted : Word 13 8 := ![0, 0, 0, 12, 10, 11, 11, 2]

/-- Endpoints are given by their three information symbols. -/
private def partners : List ((Fin 3 → ZMod 13) × (Fin 3 → ZMod 13)) :=
  [(![6,8,0], ![6,0,8]), (![0,0,4], ![1,1,0]), (![12,12,4], ![0,0,0]),
   (![0,11,4], ![2,0,4]), (![0,11,8], ![2,0,0]), (![9,3,3], ![0,0,3]),
   (![8,0,7], ![0,5,0]), (![7,9,0], ![0,9,6]), (![7,7,1], ![0,7,0]),
   (![11,0,0], ![11,1,3]), (![5,10,0], ![5,0,7]), (![0,0,2], ![2,3,0]),
   (![10,2,6], ![0,2,0])]

set_option maxHeartbeats 4000000 in
theorem radius4_q12 : HasCoveringBound 12 8 4 2184 := by
  have h := hasCoveringBound_of_pairs (word columns13) cover13 omitted partners
    (by decide +kernel) (by decide +kernel)
  have hc : Fintype.card (Fin 3 → ZMod 13) = 2197 := by simp [ZMod.card]
  refine hasCoveringBound_mono h ?_
  rw [hc]
  decide

end Systematic

end TruthMines.Results.CoveringCodeBounds
