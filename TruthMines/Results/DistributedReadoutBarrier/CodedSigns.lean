module
public import TruthMines.Results.DistributedReadoutBarrier.DecoderModes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! Simultaneous sign changes cannot move between the two sectors on fewer than d ports. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section


namespace CodedMeter

variable {α β : Type} [Fintype β] {M : CodedMeter α β}

omit [Fintype β] in
public theorem character_values (M : CodedMeter α β) (x : β) :
    M.character x = 1 ∨ M.character x = -1 := by
  unfold character
  apply prod_induction _ (fun c : ℂ => c = 1 ∨ c = -1)
  · intro a b ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp
  · exact Or.inl rfl
  · intro j _
    split <;> simp

private theorem weight_compare (M : CodedMeter α β) {x y : β} {j : Fin M.blocks}
    (hx : M.weight y j = 0) :
    M.weight x j ≤ (M.system.ports.changed x y).card := by
  classical
  have he : (M.code j).whereActive (M.legs y j) = ∅ := card_eq_zero.mp hx
  unfold weight
  apply card_le_card
  intro i hi
  have hn := (mem_filter.mp hi).2
  change i ∈ (univ : Finset (Fin M.ports)).filter (fun l => M.label x l ≠ M.label y l)
  rw [mem_filter]
  refine ⟨mem_univ _,?_⟩
  intro ha
  have hl : M.label x i = M.label y i := ha
  have hr : i ∈ (M.code j).whereActive (M.legs y j) := by
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    unfold legs at hn ⊢
    rw [← hl]
    exact hn
  rw [he] at hr
  exact notMem_empty _ hr

private theorem distance_symm (M : CodedMeter α β) (x y : β) :
    M.system.ports.changed x y = M.system.ports.changed y x := by
  ext i
  simp [SignedPorts.changed,ne_comm]

public theorem separation (M : CodedMeter α β) (hd : 0 < M.d) :
    M.system.ports.valid := by
  classical
  refine ⟨hd,?_⟩
  intro x hx y hy
  obtain ⟨hneg,hX⟩ := (mem_filter.mp (show x ∈ M.side (-1) from hx)).2
  obtain ⟨hpos,hY⟩ := (mem_filter.mp (show y ∈ M.side 1 from hy)).2
  by_contra! hsmall
  have he : M.character x = M.character y := by
    apply prod_congr rfl
    intro j _
    have hw : M.weight x j = 0 ↔ M.weight y j = 0 := by
      constructor
      · intro hz
        have hl := M.weight_compare (x := y) hz
        rw [distance_symm M y x] at hl
        exact (hY j).resolve_right (not_le.mpr (hl.trans_lt hsmall))
      · intro hz
        have hl := M.weight_compare (x := x) hz
        exact (hX j).resolve_right (not_le.mpr (hl.trans_lt hsmall))
    simp only [hw]
  rw [hneg,hpos] at he
  norm_num at he

end CodedMeter

end
end TruthMines.Results.DistributedReadoutBarrier
