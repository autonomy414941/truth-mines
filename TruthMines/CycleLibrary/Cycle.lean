module

public import TruthMines.CycleLibrary.Names

/-!
# Lifting adjacent colors to a cycle
-/

@[expose] public noncomputable section

namespace TruthMines.CycleLibrary

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus
open Core.Distributed.SharedMemory.Config

structure Tag where
  size : ℕ
  index : ℕ
  deriving DecidableEq

namespace Tag
variable {S : Set ℕ} {a b : Tag} {p i : ℕ}

def make (p i : ℕ) : Tag := ⟨p,i % (3*p)⟩
def Good (S : Set ℕ) (a : Tag) : Prop := a.size ∈ S ∧ a.index < 3*a.size

def color (a : Tag) : Hue := ⟨a.index%3,Nat.mod_lt _ (by decide)⟩
def up (a : Tag) : Tag := if a.index + 1 = 3*a.size then ⟨a.size,0⟩ else ⟨a.size,a.index+1⟩
def down (a : Tag) : Tag := if a.index = 0 then ⟨a.size,3*a.size-1⟩ else ⟨a.size,a.index-1⟩

def Adj (a b : Tag) := a = b ∨ a.up = b ∨ b.up = a
theorem Adj.rev (h : Adj a b) : Adj b a := by unfold Adj at *; tauto

theorem make_good (hp : p ∈ S) (h : 0 < p) (i : ℕ) : (make p i).Good S :=
  ⟨hp,Nat.mod_lt _ (by omega)⟩

theorem make_up (h : 0 < p) (i : ℕ) : (make p i).up = make p (i+1) := by
  have hh : i % (3*p) < 3*p := Nat.mod_lt _ (by omega)
  unfold make up
  dsimp only
  rw [← Nat.mod_add_mod i (3*p) 1]
  by_cases e : i%(3*p)+1 = 3*p
  · rw [ite_eq_left e,e,Nat.mod_self]
  · rw [ite_eq_right e,Nat.mod_eq_of_lt (by omega : i%(3*p)+1 < 3*p)]

theorem Good.down_up (h : Good S a) : a.up.down = a := by
  obtain ⟨p,j⟩ := a
  change _ ∧ j < 3*p at h
  simp only [up,down]
  split_ifs <;> simp_all; omega

theorem Good.color (h : Good S a) : a.up.color = a.color + 1 := by
  apply Fin.ext
  obtain ⟨p,j⟩ := a
  change _ ∧ j < 3*p at h
  simp only [Tag.color,up,Fin.val_add,Fin.val_one]
  split <;> dsimp only <;> omega

def recover (a : Tag) (c : Hue) :=
  if a.color = c then a else if a.up.color = c then a.up else a.down

theorem get (h : Good S a) (k : Good S b) (e : Adj a b) : recover a b.color = b := by
  have ne : ∀ i : Hue, i ≠ i+1 := by decide
  have ne' : ∀ i : Hue, i+1+1 ≠ i := by decide
  rcases e with rfl | rfl | rfl
  · simp [recover]
  · unfold recover
    rw [ite_eq_right (by rw [h.color]; exact ne _),ite_eq_left rfl]
  · unfold recover
    rw [ite_eq_right (by rw [k.color]; exact (ne _).symm),
      ite_eq_right (by rw [h.color,k.color]; exact ne' _),k.down_up]

theorem next_unique (h : Good S a) (k : Good S b) (e : Adj a b)
    (c : b.color = a.color + 1) : a.up = b := by
  have ne : ∀ i : Hue, i ≠ i+1 := by decide
  rw [← get h k e,c,recover,ite_eq_right (ne _),ite_eq_left h.color]

end Tag

end TruthMines.CycleLibrary
