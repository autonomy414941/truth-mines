module

public import TruthMines.Results.MaximumDualVC.Choice

/-!
# A closure operator from column selection

A column is forced by a set if it is rejected when added to that set.
Adding all forced columns at once preserves the selection. We keep the
closed sets for which at most $d$ columns are selected.
-/

@[expose] public section

namespace TruthMines.Results.MaximumDualVC

open Finset

variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℚ V]
variable (v : Fin n → V) (d : ℕ) (S : Finset (Fin n))

/-- Adjoin all columns rejected on insertion. -/
noncomputable def close : Finset (Fin n) :=
  univ.filter fun i => i ∈ S ∨ i ∉ select v d (insert i S)

theorem mem_close {i : Fin n} :
    i ∈ close v d S ↔ i ∈ S ∨ i ∉ select v d (insert i S) := by
  simp [close]

theorem subset_close : S ⊆ close v d S :=
  fun _ hi => (mem_close ..).mpr (.inl hi)

theorem close_mono {S T : Finset (Fin n)} (h : S ⊆ T) : close v d S ⊆ close v d T := by
  intro i hi
  rw [mem_close] at hi ⊢
  exact hi.imp (fun hs => h hs) fun ha ht =>
    ha (select_hereditary v d (insert_subset_insert i h) (mem_insert_self ..) ht)

/-- Every set between a set and its closure has the same selection. -/
theorem select_between {S T : Finset (Fin n)} (h : S ⊆ T) (h' : T ⊆ close v d S) :
    select v d T = select v d S := by
  apply eq_of_subset_of_card_le _ (select_card_mono v d h)
  intro i hi
  have ht := select_subset v d T hi
  have hs : i ∈ S := ((mem_close ..).mp (h' ht)).resolve_right
    (not_not.mpr (select_hereditary v d (insert_subset ht h) (mem_insert_self ..) hi))
  exact select_hereditary v d h hs hi

@[simp] theorem select_close : select v d (close v d S) = select v d S :=
  select_between v d (subset_close v d S) Subset.rfl

@[simp] theorem close_close : close v d (close v d S) = close v d S := by
  refine Subset.antisymm ?_ (subset_close ..)
  intro i hi
  rcases (mem_close ..).mp hi with hin | hn
  · exact hin
  · have he := select_between v d (insert_subset_insert (a := i) (subset_close v d S))
      (insert_subset (subset_close v d _ (mem_insert_self ..))
        (close_mono v d (subset_insert i S)))
    rw [he] at hn
    exact (mem_close ..).mpr (.inr hn)

/-- Rows in the orientation before any output bits are reversed. -/
noncomputable def rows : Finset (Finset (Fin n)) :=
  univ.filter fun R => close v d R = R ∧ (select v d R).card ≤ d

theorem mem_rows : S ∈ rows v d ↔ close v d S = S ∧ (select v d S).card ≤ d := by
  simp [rows]

theorem close_mem_rows (hs : S.card ≤ d) : close v d S ∈ rows v d := by
  rw [mem_rows, close_close, select_close, select_of_small v d S hs]
  exact ⟨rfl, hs⟩

/-- Every closed subset of a row is itself a row. -/
theorem row_of_closed_subset {R : Finset (Fin n)} (hr : R ∈ rows v d) (hs : S ⊆ R)
    (hc : close v d S = S) : S ∈ rows v d :=
  (mem_rows ..).mpr ⟨hc, (select_card_mono v d hs).trans ((mem_rows ..).mp hr).2⟩

/-- The selected columns generate a set under closure. -/
theorem subset_close_select : S ⊆ close v d (select v d S) := by
  intro i hi
  by_cases hh : i ∈ select v d S
  · exact subset_close v d _ hh
  have h : insert i (select v d S) ⊆ S := insert_subset hi (select_subset ..)
  have he : select v d S = select v d (insert i (select v d S)) := by
    refine eq_of_subset_of_card_le ?_ (select_card_mono v d h)
    exact fun _ hj => select_hereditary v d h (mem_insert_of_mem hj) hj
  rw [mem_close, ← he]
  exact .inr hh

/-- Any proper subrow omits at least one selected column. -/
theorem exists_selected_outside {R : Finset (Fin n)} (hr : R ∈ rows v d)
    (h : ¬S ⊆ R) : ∃ i ∈ select v d S, i ∉ R := by
  by_contra! hno
  have h' := (subset_close_select v d S).trans
    (close_mono v d (show select v d S ⊆ R from fun _ hi => hno _ hi))
  rw [((mem_rows ..).mp hr).1] at h'
  exact h h'

/-- Each selected column may be erased, keeping a row. -/
theorem erase_mem_rows (hs : S ∈ rows v d) {i : Fin n} (hi : i ∈ select v d S) :
    S.erase i ∈ rows v d := by
  refine row_of_closed_subset v d _ hs (erase_subset ..)
    (Subset.antisymm ?_ (subset_close ..))
  intro j hj
  have h := close_mono v d (erase_subset i S) hj
  rw [((mem_rows ..).mp hs).1] at h
  refine mem_erase.mpr ⟨?_, h⟩
  rintro rfl
  rw [mem_close, insert_erase h] at hj
  exact hj.elim (notMem_erase _ _) (fun hn => hn hi)

end TruthMines.Results.MaximumDualVC
