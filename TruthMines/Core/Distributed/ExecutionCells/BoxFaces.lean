module

public import TruthMines.Core.Distributed.ExecutionCells.Boxes

/-!
# Faces of products of local state spaces

A cut specifies one local state to remove from a nonsingleton factor.
Removing two states in either order gives the same face and the same
two admissible cuts, even for removals at the same process.
-/

@[expose] public section

namespace TruthMines.Core.Distributed.ExecutionCells.Box

open Finset Function

variable {P X : Type} [Fintype P]

abbrev Place (P X : Type) := Σ _ : P, X

def full (B : Box P X) : Prop := Filled univ B

def dim (B : Box P X) : ℕ := weight univ B

def cuts (B : Box P X) : Finset (Place P X) :=
  univ.sigma (fun i => if 1 < (B i).card then B i else ∅)

theorem mem_cuts {B : Box P X} {a : Place P X} :
    a ∈ cuts B ↔ 1 < (B a.1).card ∧ a.2 ∈ B a.1 := by
  by_cases e : 1 < (B a.1).card <;> simp [cuts, e]

variable [DecidableEq P] [DecidableEq X]

def cut (B : Box P X) (a : Place P X) : Box P X :=
  update B a.1 ((B a.1).erase a.2)

variable {B : Box P X} {a b : Place P X}

theorem full.cut (h : full B) (ha : a ∈ cuts B) : full (Box.cut B a) := by
  intro i hi
  by_cases e : i = a.1
  · subst i
    rw [Box.cut, update_self]
    have := (mem_cuts.mp ha).1
    rw [← card_pos, card_erase_of_mem (mem_cuts.mp ha).2]
    omega
  · simpa [Box.cut, e] using h i hi

theorem dim_cut (ha : a ∈ cuts B) : dim (cut B a) + 1 = dim B := by
  have he : (∑ i ∈ univ.erase a.1, ((cut B a i).card - 1)) =
      ∑ i ∈ univ.erase a.1, ((B i).card - 1) := by
    refine sum_congr rfl fun i hi => ?_
    rw [cut, update_of_ne (mem_erase.mp hi).1]
  unfold dim weight
  rw [← sum_erase_add _ _ (mem_univ a.1), he, ← sum_erase_add univ (fun i => (B i).card - 1)
    (mem_univ a.1), cut, update_self, card_erase_of_mem (mem_cuts.mp ha).2]
  have := (mem_cuts.mp ha).1
  omega

private theorem swap_mem (ha : a ∈ cuts B) (hb : b ∈ cuts (cut B a)) :
    b ∈ cuts B ∧ a ∈ cuts (cut B b) := by
  rcases a with ⟨i,x⟩
  rcases b with ⟨j,y⟩
  by_cases e : i = j
  · subst j
    simp only [mem_cuts, cut, update_self, mem_erase] at *
    rw [card_erase_of_mem ha.2] at hb
    rw [card_erase_of_mem hb.2.2]
    exact ⟨⟨ha.1,hb.2.2⟩,hb.1,hb.2.1.symm,ha.2⟩
  · simp only [mem_cuts, cut, update_of_ne e, update_of_ne (Ne.symm e)] at *
    exact ⟨hb,ha⟩

private theorem swap_ne (hb : b ∈ cuts (cut B a)) : b ≠ a := by
  rintro rfl
  simp [mem_cuts, cut] at hb

omit [Fintype P] in
private theorem swap_cut (B : Box P X) (a b : Place P X) :
    cut (cut B a) b = cut (cut B b) a := by
  rcases a with ⟨i,x⟩
  rcases b with ⟨j,y⟩
  by_cases e : i = j
  · subst j
    simp only [cut, update_self, update_idem]
    congr 1
    ext z
    simp only [mem_erase, and_left_comm]
  · simp only [cut, update_of_ne e, update_of_ne (Ne.symm e), update_comm e]

theorem cuts_twice (B : Box P X) (f : Box P X → ZMod 2) :
    (∑ a ∈ cuts B, ∑ b ∈ cuts (cut B a), f (cut (cut B a) b)) = 0 := by
  rw [sum_sigma' (σ := fun _ => Place P X)]
  refine sum_involution (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨a,b⟩ _
    dsimp
    rw [swap_cut B a b]
    exact (by decide : ∀ a : ZMod 2, a + a = 0) _
  · rintro ⟨a,b⟩ h _ e
    exact swap_ne (mem_sigma.mp h).2 (congrArg Sigma.fst e)
  · rintro ⟨a,b⟩ h
    exact mem_sigma.mpr (swap_mem (mem_sigma.mp h).1 (mem_sigma.mp h).2)

theorem cuts_sum (B : Box P X) (f : Box P X → ZMod 2) :
    (∑ a ∈ cuts B, f (cut B a)) =
    ∑ i ∈ univ, if 1 < (B i).card then ∑ x ∈ B i, f (update B i ((B i).erase x))
      else 0 := by
  rw [cuts, sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  split <;> simp [cut]

theorem to_boxFaces (f : Box P X → ZMod 2) (hf : ∀ C, f C ≠ 0 → full C) :
    (∑ a ∈ cuts B, f (cut B a)) = boxFaces univ B f := by
  rw [cuts_sum]
  refine sum_congr rfl fun i hi => ?_
  split
  · rfl
  · rename_i hn
    symm
    refine sum_eq_zero fun x hx => ?_
    by_contra hb
    have := card_pos.mpr (hf _ hb i hi)
    rw [update_self, card_erase_of_mem hx] at this
    omega

theorem cuts_unit (B : Box P X) {D : Type} [DecidableEq D] (R : Finset D) :
    (∑ a ∈ cuts B, unitTerm (dim (cut B a)) R) = 0 := by
  have e (a) (ha : a ∈ cuts B) :
      unitTerm (dim (cut B a)) R = unitTerm (dim B - 1) R := by
    rw [← dim_cut ha, Nat.add_sub_cancel]
  rw [sum_congr rfl e, cuts, sum_sigma]
  refine sum_eq_zero fun i _ => ?_
  split
  · rename_i hi
    have hc : (B i).card - 1 ≤ dim B := by
      unfold dim weight
      rw [← sum_erase_add _ _ (mem_univ i)]
      exact Nat.le_add_left _ _
    by_cases h : (B i).card = 2
    · rw [sum_const, h]
      exact (by decide : ∀ a : ZMod 2, (2 : ℕ) • a = 0) _
    · simp [unitTerm, show dim B - 1 ≠ 0 by omega]
  · simp

end TruthMines.Core.Distributed.ExecutionCells.Box

namespace TruthMines.Core.Distributed.ExecutionCells.Space

open Finset Function

variable {P D : Type} [DecidableEq P] [DecidableEq D]

theorem box_sub (B : Box P D) (a : Box.Place P D) (i : P) : Box.cut B a i ⊆ B i := by
  by_cases e : i = a.1
  · subst i; simp [Box.cut]; exact erase_subset ..
  simp [Box.cut,e]

end TruthMines.Core.Distributed.ExecutionCells.Space
