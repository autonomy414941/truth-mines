module

public import TruthMines.Results.ReadNext.Sinks
public import TruthMines.Results.ReadNext.Saturation

/-!
# The sharp lower bound from directed girth
-/

@[expose] public noncomputable section

namespace TruthMines.Results.ReadNext

open scoped Classical
open Finset Function

open Interference
open TruthMines.Core.Distributed.ExecutionCells (Box)

variable {P A W D S : Type} {E : A → A → Prop} [DecidableEq A]
  [LinearOrder P] {M : Program P D S E W} {k d : ℕ}

private theorem big {n d : ℕ} (h : d ≤ n) : n * (d-1) ≤ (n-1) * d := by
  rw [Nat.mul_sub,Nat.sub_mul,Nat.mul_one,Nat.one_mul]
  exact Nat.sub_le_sub_left h _

theorem batch_bound (M : Program P D S E W) (h : NoShort E d)
    (s : Finset (Event P A W)) (ne : s.Nonempty) :
    (Log.block M.machine (plan M) s).card * (d-1) ≤ (s.card - 1) * d := by
  classical
  by_cases large : d ≤ s.card
  · have le : (Log.block M.machine (plan M) s).card ≤ s.card :=
      card_image_le.trans (card_filter_le _ _)
    exact (Nat.mul_le_mul_right _ le).trans (big large)
  obtain ⟨i,hi,stable⟩ := stable_small (M := M) h ne (not_le.mp large)
  refine Nat.mul_le_mul ?_ (Nat.sub_le _ _)
  unfold Log.block
  apply le_trans card_image_le
  rw [← card_erase_of_mem hi]
  apply card_le_card
  intro b hb
  obtain ⟨hs,bad⟩ := mem_filter.mp hb
  exact mem_erase.mpr ⟨fun e => bad (e ▸ stable),hs⟩

variable [Fintype P] [Nonempty D]

theorem budget (h : NoShort E d) (l : History P A W D)
    (hl : l.Legal M.machine (plan M)) :
    (l.frozen M.machine (plan M)).card * (d-1) ≤ l.dim * d := by
  induction l with
  | start B =>
    refine Nat.mul_le_mul ?_ (Nat.sub_le _ _)
    simp only [Log.frozen,Log.dim,Box.dim,TruthMines.Core.Distributed.ExecutionCells.weight]
    generalize (univ : Finset P) = K
    induction K using Finset.induction_on with
    | empty => simp
    | @insert i K hi ih =>
      rw [sum_insert hi,filter_insert]
      split
      · rw [card_insert_of_notMem (fun g => hi (mem_filter.mp g).1)]; omega
      omega
  | commit t s ih =>
    obtain ⟨ht,ne,_⟩ := (show _ ∧ _ ∧ _ from hl)
    rw [Log.frozen,Log.dim,Nat.add_mul]
    refine le_trans (Nat.mul_le_mul_right _ (card_union_le ..)) ?_
    rw [Nat.add_mul]
    exact Nat.add_le_add (ih ht) (batch_bound M h s ne)

omit [Nonempty D] in
/-- Each extra process beyond the decision bound needs a batch of at
least d events. Those batches have cost at least d−1 each. -/
theorem lower [Fintype D] (h : NoShort E d) (hs : M.machine.Safe k)
    (live : M.machine.WaitFree) (many : k < Fintype.card D) :
    Fintype.card P * (d-1) ≤ k * d := by
  have : Nonempty D := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨l,hl,size,eq⟩ := exhausted hs live many
  have le := budget h l hl
  rw [eq,card_univ] at le
  exact le.trans (Nat.mul_le_mul_right _ size)

end TruthMines.Results.ReadNext
