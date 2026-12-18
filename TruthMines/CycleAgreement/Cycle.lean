module

public import TruthMines.Core.Distributed.LinearizableObjects
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Finset.Max

/-!
# The cyclic order and its arcs
-/

@[expose] public noncomputable section

namespace TruthMines.CycleAgreement

open scoped Classical
open Finset Function

abbrev Port (k : ℕ) := Fin (k+1)

variable {k : ℕ} {a b c : Port k}

/-- Move forward by r ports, reducing the index modulo the number of ports. -/
def turn (a : Port k) (r : ℕ) : Port k := ⟨(a.val + r) % (k+1),Nat.mod_lt _ (by omega)⟩

abbrev succ (a : Port k) := turn a 1

@[simp] theorem turn_zero (a : Port k) : turn a 0 = a := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt a.isLt

theorem turn_succ (a : Port k) (r : ℕ) : turn a (r+1) = succ (turn a r) := by
  apply Fin.ext
  simp only [succ,turn,Nat.mod_add_mod,Nat.add_assoc]

theorem succ_turn (a : Port k) (r : ℕ) : turn (succ a) r = turn a (r+1) := by
  apply Fin.ext
  simp only [succ,turn,Nat.mod_add_mod,Nat.add_assoc,Nat.add_comm 1]

private theorem at_index {r : ℕ} (h : r < k+1) :
    (turn a r).val = if a.val + r < k+1 then a.val + r else a.val + r - (k+1) := by
  have := a.isLt
  simp only [turn]
  split
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]

theorem no_loop {r : ℕ} (hr : 0 < r) (hs : r < k+1) : turn a r ≠ a := by
  intro e
  have h := at_index (a := a) hs
  rw [e] at h
  split at h <;> omega

theorem visit (a b : Port k) : ∃ r : ℕ, r < k+1 ∧ turn a r = b := by
  by_cases h : a.val ≤ b.val
  · refine ⟨b.val-a.val,by omega,Fin.ext ?_⟩
    rw [at_index (by omega),ite_eq_left (by omega)]; omega
  · refine ⟨k+1+b.val-a.val,by omega,Fin.ext ?_⟩
    rw [at_index (by omega),ite_eq_right (by omega)]; omega

/-- A nonempty clockwise segment. Its last endpoint need not have the mark. -/
def Arc (mark : Port k → Prop) (a b : Port k) : Prop :=
  ∃ r : ℕ, 0 < r ∧ turn a r = b ∧ ∀ i < r, mark (turn a i)

namespace Arc

variable {mark : Port k → Prop}

theorem one (h : mark a) : Arc mark a (succ a) :=
  ⟨1,by decide,rfl,fun i hi => by obtain rfl : i = 0 := (by omega); simpa⟩

theorem first (h : Arc mark a b) : mark a := by
  obtain ⟨_,hr,_,h⟩ := h
  simpa using h 0 hr

theorem snoc (h : Arc mark a b) (e : mark b) : Arc mark a (succ b) := by
  obtain ⟨r,hr,rfl,h⟩ := h
  refine ⟨r+1,by omega,turn_succ _ _,?_⟩
  intro i hi
  by_cases q : i = r
  · exact q ▸ e
  · exact h _ (by omega)

theorem cons (h : Arc mark (succ a) b) (e : mark a) : Arc mark a b := by
  obtain ⟨r,hr,rfl,h⟩ := h
  refine ⟨r+1,by omega,(succ_turn _ _).symm,?_⟩
  rintro (_|i) hi
  · simpa
  · rw [← succ_turn]; exact h i (by omega)

theorem short (h : Arc mark a b) (miss : ∃ p, ¬mark p) :
    ∃ r, 0 < r ∧ r < k+1 ∧ turn a r = b ∧ ∀ i < r, mark (turn a i) := by
  obtain ⟨r,hr,hb,hm⟩ := h
  refine ⟨r,hr,?_,hb,hm⟩
  obtain ⟨p,hp⟩ := miss
  obtain ⟨i,hi,rfl⟩ := visit a p
  by_contra he
  exact hp (hm i (by omega))

theorem ne (h : Arc mark a b) (miss : ∃ p, ¬mark p) : a ≠ b := by
  obtain ⟨_,hr,hi,rfl,_⟩ := h.short miss
  exact (no_loop hr hi).symm

end Arc

end TruthMines.CycleAgreement
