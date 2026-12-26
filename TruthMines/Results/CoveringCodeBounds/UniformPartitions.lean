module

public import TruthMines.Results.CoveringCodeBounds.Transversal

/-!
# Rigidity at the greedy threshold for uniform cells

Suppose each column has at least `a*b` available cells of size `a`,
and there is no transversal of length `b+1`. Every choice must then
delete exactly `a` available cells in each other column. Applying the same
argument after one choice shows that disjoint choices have disjoint
neighbourhoods in every third column.
-/

@[expose] public section

open Finset

namespace TruthMines.Results.CoveringCodeBounds.Partitions

variable {ι Ω α : Type*} [Fintype Ω] [DecidableEq α]
  {f : ι → Ω → α} {I : Finset ι} {S : ι → Finset α} {a b : ℕ}

structure Stalled (f : ι → Ω → α) (I : Finset ι) (S : ι → Finset α) (a b : ℕ) : Prop where
  pos : 0 < a
  cols : b < #I
  count : ∀ i ∈ I, a*b ≤ #(S i)
  size : ∀ i ∈ I, ∀ x ∈ S i, #(cell f i x) = a
  stop : ∀ T ⊆ I, #T = b+1 → ¬ Transversal f T S

namespace Stalled

theorem shrink [DecidableEq ι] (H : Stalled f I S a (b+1)) {i : ι} (hi : i ∈ I)
    {x : α} (hx : x ∈ S i) :
    Stalled f (I.erase i) (remaining f S i x) a b where
  pos := H.pos
  cols := by rw [card_erase_of_mem hi]; have := H.cols; omega
  count j hj := by
    have := remaining_le f S i x j
    rw [H.size i hi x hx] at this
    have := H.count j (mem_erase.mp hj).2
    rw [Nat.mul_succ] at this
    omega
  size j hj y hy := H.size j (mem_erase.mp hj).2 y (mem_sdiff.mp hy).1
  stop T hT hc ht := by
    have hn : i ∉ T := fun h => notMem_erase i I (hT h)
    exact H.stop (insert i T) (insert_subset hi (hT.trans (erase_subset _ _)))
      (by rw [card_insert_of_notMem hn, hc]) (ht.insert hn hx)

theorem exact_count (H : Stalled f I S a b) (j : ι) (hj : j ∈ I) : #(S j) = a*b := by
  classical
  refine le_antisymm ?_ (H.count _ hj)
  induction b generalizing I S with
  | zero =>
    by_contra! h
    obtain ⟨y,hy⟩ := card_pos.mp (Nat.zero_lt_of_lt h)
    apply H.stop {j} (singleton_subset_iff.mpr hj) (card_singleton _)
    exact ⟨fun _ => y, by simpa, by simp⟩
  | succ b ih =>
    have hpos : 0 < #(I.erase j) := by
      rw [card_erase_of_mem hj]
      have := H.cols
      omega
    obtain ⟨i,hi⟩ := card_pos.mp hpos
    obtain ⟨hne,hi'⟩ := mem_erase.mp hi
    obtain ⟨x,hx⟩ := card_pos.mp ((Nat.mul_pos H.pos (Nat.succ_pos b)).trans_le (H.count i hi'))
    have := remaining_le f S i x j
    rw [H.size i hi' x hx] at this
    rw [Nat.mul_succ]
    exact this.trans (Nat.add_le_add_right (ih (H.shrink hi' hx) (mem_erase.mpr ⟨hne.symm,hj⟩)) _)

theorem no_loss (H : Stalled f I S a b) {i j : ι} (hi : i ∈ I) (hj : j ∈ I)
    (ne : i ≠ j) {x : α} (hx : x ∈ S i) :
    hits f i x j ⊆ S j ∧ Set.InjOn (f j) ↑(cell f i x) := by
  classical
  cases b with
  | zero =>
    have := card_pos.mpr (show (S i).Nonempty from ⟨x,hx⟩)
    rw [H.exact_count i hi, Nat.mul_zero] at this
    omega
  | succ b =>
    have hr := (H.shrink hi hx).exact_count j (mem_erase.mpr ⟨ne.symm,hj⟩)
    have h := card_sdiff_add_card_inter (S j) (hits f i x j)
    change #(remaining f S i x j) + _ = _ at h
    rw [hr, H.exact_count j hj, Nat.mul_succ] at h
    have hle := card_le_card (show S j ∩ hits f i x j ⊆ hits f i x j from inter_subset_right)
    have hu := hits_le f i x j
    rw [H.size i hi x hx] at hu
    have he := eq_of_subset_of_card_le
      (show S j ∩ hits f i x j ⊆ hits f i x j from inter_subset_right) (by omega)
    refine ⟨fun y hy => (mem_inter.mp (he.symm ▸ hy : y ∈ S j ∩ hits f i x j)).1, ?_⟩
    apply card_image_iff.mp
    change #(hits f i x j) = _
    rw [H.size i hi x hx]
    omega

/-- Two available cells meeting a common cell in a third column meet one another. -/
theorem triangle (H : Stalled f I S a b) {i j k : ι} (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {x y z : α} (hx : x ∈ S i) (hy : y ∈ S j)
    (hz : z ∈ hits f i x k) (hz' : z ∈ hits f j y k) : y ∈ hits f i x j := by
  classical
  by_contra h
  cases b with
  | zero =>
    have := card_pos.mpr (show (S i).Nonempty from ⟨x,hx⟩)
    rw [H.exact_count i hi, Nat.mul_zero] at this
    omega
  | succ b =>
    have hy' : y ∈ remaining f S i x j := mem_sdiff.mpr ⟨hy,h⟩
    have hz'' := ((H.shrink hi hx).no_loss (mem_erase.mpr ⟨hij.symm,hj⟩)
      (mem_erase.mpr ⟨hik.symm,hk⟩) hjk hy').1 hz'
    exact (mem_sdiff.mp hz'').2 hz

/-- Every subfamily of at most `b` columns admits a transversal. -/
theorem pick [Nonempty α] (H : Stalled f I S a b) {T : Finset ι} (ht : T ⊆ I)
    (hc : #T ≤ b) : Transversal f T S := by
  classical
  induction b generalizing I S T with
  | zero =>
    rw [card_eq_zero.mp (by omega : #T = 0)]
    exact ⟨fun _ => Classical.arbitrary α, by simp, by simp⟩
  | succ b ih =>
    by_cases hn : T.Nonempty
    · obtain ⟨i,hi⟩ := hn
      obtain ⟨x,hx⟩ := card_pos.mp
        ((Nat.mul_pos H.pos (Nat.succ_pos b)).trans_le (H.count i (ht hi)))
      have h := ih (H.shrink (ht hi) hx) (show T.erase i ⊆ I.erase i from
        fun j hj => mem_erase.mpr ⟨(mem_erase.mp hj).1, ht (mem_erase.mp hj).2⟩)
        (by rw [card_erase_of_mem hi]; omega)
      simpa [hi] using Transversal.insert (notMem_erase i T) hx h
    · rw [not_nonempty_iff_eq_empty.mp hn]
      exact ⟨fun _ => Classical.arbitrary α, by simp, by simp⟩

end Stalled
end TruthMines.Results.CoveringCodeBounds.Partitions
