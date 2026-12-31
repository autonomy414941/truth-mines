module

public import TruthMines.Results.Interference.Frozen

/-!
# The number of frozen processes

Without any reply assumptions each completed dimension freezes at
most two processes. If each nonempty compatible batch has a stable
participant this improves to one.
-/

@[expose] public section

namespace TruthMines.Results.Interference

open Finset Function

open TruthMines.Core.Distributed.ExecutionCells (Box)

variable {P D S U V : Type} [Fintype P] [DecidableEq P] [DecidableEq U] [Nonempty D]
  {M : Protocol P D S U V} {R : Plan M}
  {l w : Log P D (P × U)} {c f : Cell P D (P × U)} {s a b : Finset (P × U)}
  {d : D} {B : Box P D} {e : P × U} {i : P}

variable {r : ℕ}

def Budget (R : Plan M) (r : ℕ) :=
  1 ≤ r ∧ (2 ≤ r ∨
    ∀ x s, M.Reach x → M.Team x s → R.Fits x.mem s → s.Nonempty → ∃ e ∈ s, M.Stable R s e)

namespace Log

omit [Fintype P] [Nonempty D] [DecidableEq U] in
private theorem cheap (he : e ∈ s) (h : M.Stable R s e) :
    (block M R s).card ≤ s.card - 1 := by
  classical
  unfold block
  apply le_trans card_image_le
  rw [← card_erase_of_mem he]
  apply card_le_card
  intro b hb
  obtain ⟨hb,f⟩ := mem_filter.mp hb
  exact mem_erase.mpr ⟨fun g => f (g ▸ h),hb⟩

omit [Fintype P] [Nonempty D] [DecidableEq U] in
private theorem general (M : Protocol P D S U V) (R : Plan M) (s : Finset (P × U))
    (ne : s.Nonempty) : (block M R s).card ≤ 2 * (s.card - 1) := by
  classical
  by_cases le : 1 < s.card
  · exact le_trans card_image_le (le_trans (card_filter_le _ _) (by omega))
  obtain ⟨e,rfl⟩ := card_eq_one.mp (show s.card = 1 by have := card_pos.mpr ne; omega)
  have he : M.Stable R {e} e := fun _ h g => (g (mem_singleton.mp h)).elim
  exact le_trans (cheap (mem_singleton_self e) he) (by omega)

theorem count (cost : Budget R r) (hl : l.Legal M R) : (l.frozen M R).card ≤ r * l.dim := by
  induction l with
  | start B =>
    apply le_trans _ (Nat.le_mul_of_pos_left _ cost.1)
    simp only [frozen,dim,Box.dim,TruthMines.Core.Distributed.ExecutionCells.weight]
    generalize (univ : Finset P) = K
    induction K using Finset.induction_on with
    | empty => simp
    | @insert i K hi ih =>
      rw [sum_insert hi,filter_insert]
      split
      · rw [card_insert_of_notMem (fun g => hi (mem_filter.mp g).1)]; omega
      omega
  | commit t s ih =>
    obtain ⟨ht,ne,ha⟩ := (show _ ∧ _ ∧ _ from hl)
    have h : (block M R s).card ≤ r * (s.card - 1) := by
      rcases cost.2 with he | he
      · exact le_trans (general M R s ne) (Nat.mul_le_mul_right _ he)
      obtain ⟨e,he,hg⟩ := he _ _ ht.history.1 ha.poised ha.fits ne
      exact le_trans (cheap he hg) (Nat.le_mul_of_pos_left _ cost.1)
    rw [frozen,dim,Nat.mul_add]
    exact le_trans (card_union_le ..) (Nat.add_le_add (ih ht) h)

end Log

end TruthMines.Results.Interference
