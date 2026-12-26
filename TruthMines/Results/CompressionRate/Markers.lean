module

public import TruthMines.Results.CompressionRate.Ordinary

/-!
# Reaching the reserved part without side information

For any sample with enough large blocks, force a bounded number of local
messages to be full or empty. The number of full ones selects the mask
that reserves the entire domain of the last designated block.
-/

@[expose] public section

namespace TruthMines.Results.CompressionRate

open Finset Real

noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ} {F : Finset (Finset X)}

private theorem exists_rank (s : Finset (Fin n)) (k : ℕ) (h : k < s.card) :
    ∃ i ∈ s, (s.filter (· < i)).card = k := by
  induction s using Finset.induction_on_max with
  | empty => simp at h
  | insert a s ha ih =>
    have hn : a ∉ s := fun hs => (ha a hs).false
    rw [card_insert_of_notMem hn] at h
    by_cases hk : k < s.card
    · obtain ⟨i, hi, he⟩ := ih hk
      refine ⟨i, mem_insert_of_mem hi, ?_⟩
      rw [filter_insert, ite_eq_right (not_lt.2 (ha i hi).le), he]
    · refine ⟨a, mem_insert_self _ _, ?_⟩
      rw [filter_insert, ite_eq_right (lt_irrefl _), filter_true_of_mem ha]
      omega

/-- An optional requirement on a single block. -/
def Allowed (a : Option (Finset X)) (T : Finset X) : Prop :=
  a = none ∨ a = some T

instance (a : Option (Finset X)) (T : Finset X) : Decidable (Allowed a T) := by
  unfold Allowed
  infer_instance

/-- A local success compatible with the designated messages. -/
def Accept (s : Obs F) (a : Option (Finset X)) (T g : Finset X) : Prop :=
  Hit s T g ∧ Allowed a T

instance (s : Obs F) (a : Option (Finset X)) (T g : Finset X) :
    Decidable (Accept s a T g) := by
  unfold Accept
  infer_instance

def forced (a : Fin n → Option (Finset X)) : Finset (Fin n) :=
  univ.filter (fun i => a i ≠ none)

/-- The number of local restrictions is bounded solely in terms of X.
All messages satisfying them and fitting the sample are special. -/
theorem exists_plan (s : Fin n → Obs F)
    (hs : Fintype.card (Finset X) < (large s).card) :
    ∃ a : Fin n → Option (Finset X),
      (∀ i, ∃ T ⊆ (s i).1, Allowed (a i) T) ∧
      (forced a).card ≤ Fintype.card (Finset X) + 1 ∧
      ∀ u g : Word X n, (∀ i, Accept (s i) (a i) (u i) (g i)) → Special F u := by
  obtain ⟨i, hi, hP⟩ := exists_rank (large s) _ hs
  let P := (large s).filter (· < i)
  let r := (Fintype.equivFin (Finset X)) (s i).1
  have hr : r.val ≤ P.card := r.isLt.le.trans hP.symm.le
  obtain ⟨W, hw, hwc⟩ := exists_subset_card_eq hr
  let A := insert i P
  let choice := fun j => if j = i ∨ j ∈ W then (s j).1 else ∅
  let a := fun j => if j ∈ A then some (choice j) else none
  refine ⟨a, fun j => ⟨choice j, ?_, ?_⟩, ?_, ?_⟩
  · unfold choice
    split
    · exact Subset.refl _
    · exact empty_subset _
  · by_cases hj : j ∈ A <;> simp [Allowed, a, hj]
  · have hin : forced a ⊆ A := by
      intro j hj
      simpa [forced, a] using hj
    exact (card_le_card hin).trans
      ((card_insert_le i P).trans_eq (congrArg (· + 1) hP))
  · intro u g hu
    have forced_eq (j) (hj : j ∈ A) : u j = choice j := by
      have hh := (hu j).2
      simpa [Allowed, a, hj, eq_comm] using hh
    have hui : u i = (s i).1 := by simp [forced_eq i (mem_insert_self _ _), choice]
    have index_eq : index F.vcDim u i = r.val := by
      unfold index
      rw [← hwc]
      congr 1
      ext j
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨hji, hj⟩
        have hjs := hj.trans_le (card_le_card (hu j).1.1)
        have hjp : j ∈ P := mem_filter.2 ⟨mem_large.2 hjs, hji⟩
        by_contra hn
        simp [forced_eq j (mem_insert_of_mem hjp), choice, hji.ne, hn] at hj
      · intro hj
        obtain ⟨hjs, hji⟩ := mem_filter.1 (hw hj)
        refine ⟨hji, ?_⟩
        simpa [forced_eq j (mem_insert_of_mem (hw hj)), choice, hj] using mem_large.1 hjs
    refine ⟨i, ?_, ?_⟩
    · rw [hui]
      exact mem_large.1 hi
    · rw [hui, index_eq]
      exact (listed_index _).symm

end

end TruthMines.Results.CompressionRate
