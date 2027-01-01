module

public import TruthMines.Results.Interference.Log

/-!
# Augmentation of the execution complex

For two incomparable events the completed edge has two ordered
splittings. For two comparable events it has one ordered splitting
and the deletion of the earlier event.
-/

@[expose] public section

namespace TruthMines.Results.Interference

open Finset Function
open TruthMines.Core.Distributed.ExecutionCells.Space (Ch On pt sum_eval)

open TruthMines.Core.Distributed.ExecutionCells (Box)
open Batch

variable {P D E : Type} [Fintype P] [DecidableEq P] [DecidableEq D] [DecidableEq E]
  {r : E → E → Prop} {x y : Log P D E} {s : Finset E}

def aug (n : ℕ) : ZMod 2 := if n = 0 then 1 else 0

private theorem shifted (r : E → E → Prop)
    (ih : Log.bd r x (fun y => aug y.dim) = 0) (n : ℕ) :
    Log.bd r x (fun y => aug (y.dim + n)) = 0 := by
  by_cases hn : n = 0
  · simpa only [hn,Nat.add_zero] using ih
  apply On.eval_zero (Log.faces r x)
  intro y _
  simp [aug,hn]

private theorem powers_one (i : E) : ({i} : Finset E).powerset = {∅,{i}} := by
  rw [← insert_empty_eq, powerset_insert]
  simp

private theorem powers_two (i j : E) :
    ({i,j} : Finset E).powerset = {∅,{j},{i},{i,j}} := by
  rw [powerset_insert,powers_one]
  ext a
  simp; tauto

omit [DecidableEq P] [DecidableEq D] in
private theorem closed_pair (r : E → E → Prop) [IsStrictOrder E r] (x : Log P D E)
    {i j : E} (ne : i ≠ j) (hji : ¬r j i) :
    tip r False Log.commit Log.commit x {i,j} (fun y => aug y.dim) = 0 := by
  classical
  have h : ¬r i i := irrefl _
  have g : ¬r j j := irrefl _
  have more : ({i,j} : Finset E).Nontrivial :=
    ⟨i,by simp,j,by simp,ne⟩
  by_cases hij : r i j
  · simp [tip,loose,cuts,powers_two,filter_insert,filter_singleton,Lower,Below,
      ne,ne.symm,h,g,hij,hji,sdiff_singleton_eq_erase,pt,Log.dim,CharTwo.add_self_eq_zero]
  · simp [more,tip,loose,cuts,powers_two,filter_insert,filter_singleton,Lower,Below,
      ne,ne.symm,h,g,hij,hji,sdiff_singleton_eq_erase,pt,Log.dim,CharTwo.add_self_eq_zero]

theorem Log.augmented (r : E → E → Prop) [IsStrictOrder E r] (x : Log P D E) :
    Log.bd r x (fun y => aug y.dim) = 0 := by
  classical
  induction x with
  | start B =>
    simp only [bd,sum_eval,pt,dim]
    simpa [aug,TruthMines.Core.Distributed.ExecutionCells.unitTerm] using Box.cuts_unit B (∅ : Finset ℕ)
  | commit l s ih =>
    by_cases large : 2 < s.card
    · apply On.eval_zero (faces r _)
      intro y hy
      have h := hy.degree.1
      rw [dim] at h
      simp [aug,show y.dim ≠ 0 by omega]
    rw [bd,Batch.extend,Pi.add_apply]
    change bd r l (fun y => aug (y.dim + (s.card-1))) + _ = 0
    rw [shifted r ih,zero_add]
    rcases (by omega : s.card = 0 ∨ s.card = 1 ∨ s.card = 2) with e | e | e
    · rw [card_eq_zero.mp e]; simp [tip,loose,cuts]
    · obtain ⟨i,rfl⟩ := card_eq_one.mp e
      simp [tip,loose,cuts,powers_one,filter_insert,filter_singleton,Below,
        show ¬r i i from irrefl _]
    obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp e
    by_cases h : r j i
    · rw [pair_comm]
      exact closed_pair r l ne.symm (asymm h)
    exact closed_pair r l ne h

theorem Cell.augmented (r : E → E → Prop) [IsStrictOrder E r] (c : Cell P D E) :
    Cell.bd r c (fun y => aug y.dim) = 0 := by
  classical
  rcases c with ⟨x,s⟩
  by_cases large : 1 < s.card
  · apply On.eval_zero (faces r _)
    intro y hy
    have h := hy.degree
    change y.dim + 1 = x.dim + s.card at h
    simp [aug,show y.dim ≠ 0 by omega]
  rw [bd,Batch.extend,Pi.add_apply]
  change Log.bd r x (fun y => aug (y.dim + s.card)) + _ = 0
  rw [shifted r (Log.augmented r x),zero_add]
  rcases (by omega : s.card = 0 ∨ s.card = 1) with e | e
  · simp [card_eq_zero.mp e,tip,loose,cuts,filter_singleton]
  obtain ⟨i,rfl⟩ := card_eq_one.mp e
  simp [tip,loose,cuts,powers_one,filter_insert,filter_singleton,Lower,Below,
    pt,dim,Log.dim,CharTwo.add_self_eq_zero]

end TruthMines.Results.Interference
