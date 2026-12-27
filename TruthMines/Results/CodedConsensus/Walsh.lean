module

public import TruthMines.Results.CodedConsensus.Distance
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Log

/-!
# Short binary words with disjoint decoding balls

Use the truth tables of linear forms on the Boolean cube, whose
size is the first power of two strictly larger than 12n.
-/

@[expose] public section

namespace TruthMines.Results.CodedConsensus

open Finset Function

variable {n : ℕ} {X : Type} [Fintype X] [DecidableEq X]

namespace Walsh

variable {m : ℕ} {a b x : Finset (Fin m)} {i : Fin m}

def table (a : Finset (Fin m)) : Bits (Finset (Fin m)) :=
  fun x => decide ((a ∩ x).card % 2 = 1)

def toggle (i : Fin m) (x : Finset (Fin m)) :=
  if i ∈ x then x.erase i else insert i x

theorem twice (i : Fin m) : Involutive (toggle i) := by
  intro x
  by_cases e : i ∈ x
  · simp [toggle,e,insert_erase e]
  simp [toggle,e]

theorem change (ha : i ∈ a) (x : Finset (Fin m)) :
    table a (toggle i x) ≠ table a x := by
  by_cases e : i ∈ x
  · have := card_erase_add_one (mem_inter.mpr ⟨ha,e⟩)
    simp [table,toggle,e,inter_erase]
    omega
  have he : i ∉ a ∩ x := fun h => e (mem_inter.mp h).2
  simp [table,toggle,e,inter_insert_of_mem ha,card_insert_of_notMem he]
  omega

theorem same (hb : i ∉ b) (x : Finset (Fin m)) :
    table b (toggle i x) = table b x := by
  have he : i ∉ b ∩ x := fun h => hb (mem_inter.mp h).1
  unfold toggle
  split
  · simp [table,inter_erase,erase_eq_of_notMem he]
  simp [table,inter_insert_of_notMem hb]

theorem half (h : ¬ a ⊆ b) :
    2^m ≤ 2 * gap (table a) (table b) := by
  obtain ⟨i,ha,hb⟩ := not_subset.mp h
  let p x := table a x ≠ table b x
  have le : (univ.filter fun x => ¬ p x).card ≤ (univ.filter p).card := by
    refine card_le_card_of_injOn (toggle i) ?_ (twice i).injective.injOn
    intro x hx
    have e : table a x = table b x := not_not.mp (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨mem_univ _, fun eh => change ha x
      (eh.trans ((same hb x).trans e.symm))⟩
  have size := card_filter_add_card_filter_not (s := univ) p
  rw [card_univ,Fintype.card_finset,Fintype.card_fin] at size
  change _ ≤ 2 * (univ.filter p).card
  omega

theorem apart (h : a ≠ b) : 2^m ≤ 2 * gap (table a) (table b) := by
  by_cases hab : a ⊆ b
  · rw [gap_comm]; exact half (fun hba => h (Subset.antisymm hab hba))
  exact half hab

end Walsh

theorem short_code (h : 0 < n) :
    ∃ (X : Type) (_ : Fintype X) (_ : DecidableEq X) (_ : Code n X),
      Fintype.card X ≤ 24*n := by
  let m := (Nat.log 2 (12*n)).succ
  have lo : 12*n < 2^m := Nat.lt_pow_succ_log_self (by decide) _
  have hi : 2^m ≤ 24*n := by
    unfold m
    rw [Nat.pow_succ]
    have := Nat.pow_log_le_self 2 (show 12*n ≠ 0 by omega)
    omega
  have hn : Fintype.card (Fin n) ≤ Fintype.card (Finset (Fin m)) := by
    rw [Fintype.card_finset,Fintype.card_fin,Fintype.card_fin]
    omega
  obtain ⟨f⟩ := Embedding.nonempty_of_card_le hn
  refine ⟨Finset (Fin m),inferInstance,inferInstance,⟨fun i => Walsh.table (f i),?_⟩,?_⟩
  · intro a b hab
    have := Walsh.apart (show f a ≠ f b from f.injective.ne hab)
    omega
  rwa [Fintype.card_finset,Fintype.card_fin]

end TruthMines.Results.CodedConsensus
