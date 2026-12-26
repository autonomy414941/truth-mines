module

public import TruthMines.Results.CapacityLift.Route
public import Mathlib.Data.Fintype.Sigma

/-! Pack equal labels into blocks of a common length, leaving at most
one unfinished block of each label. -/

@[expose] public noncomputable section

open scoped Classical
open Finset
namespace TruthMines.Results.CapacityLift

variable {A J : Type} [Fintype J] {d : ℕ} [NeZero d]

def count (s : J → A) (a : A) := Fintype.card {i // s i = a}

def atLabel (s : J → A) (i : J) : ℕ :=
  (Fintype.equivFin {j // s j = s i} ⟨i,rfl⟩).val

theorem atLabel_eq {s : J → A} {a : A} {i : J} (e : s i = a) :
    atLabel s i = (Fintype.equivFin {j // s j = a} ⟨i,e⟩).val := by
  subst a
  rfl

theorem atLabel_inj {s : J → A} {i j : J} (he : s i = s j)
    (hx : atLabel s i = atLabel s j) : i = j := by
  rw [atLabel_eq he, atLabel_eq (i := j) (s := s) rfl] at hx
  exact congrArg Subtype.val ((Fintype.equivFin _).injective (Fin.ext hx))

def step (d : ℕ) [NeZero d] (s : J → A) (i : J) : Fin d :=
  ⟨atLabel s i % d, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne d))⟩

def pack (A J : Type) [Fintype J] (d : ℕ) [NeZero d] : Plan A J d where
  B := A × ℕ
  part s i := (s i, atLabel s i / d)
  slot := step d
  distinct := by
    intro s i j e
    simp only [Prod.mk.injEq, step, Fin.mk.injEq] at e
    refine atLabel_inj e.1.1 ?_
    have h := Nat.div_add_mod (atLabel s i) d
    rw [e.1.2,e.2,Nat.div_add_mod] at h
    exact h.symm

theorem location (s : J → A) (a : A) (r : Fin (count s a / d)) (k : Fin d) :
    ∃ i : J, s i = a ∧ atLabel s i / d = r.val ∧ step d s i = k := by
  have lt : d*r.val + k.val < count s a := calc
    _ < d*r.val + d := Nat.add_lt_add_left k.isLt _
    _ = d*(r.val+1) := (Nat.mul_succ ..).symm
    _ ≤ d*(count s a / d) := Nat.mul_le_mul_left _ r.isLt
    _ ≤ count s a := Nat.mul_div_le _ _
  let e := Fintype.equivFin {j // s j = a}
  let x := e.symm ⟨_,lt⟩
  have addr : atLabel s x.val = d*r.val + k.val := by
    rw [atLabel_eq x.property]
    exact congrArg Fin.val (e.apply_symm_apply _)
  refine ⟨x.val,x.property,?_,Fin.ext ?_⟩
  · rw [addr,Nat.mul_add_div (Nat.pos_of_ne_zero (NeZero.ne d)),Nat.div_eq_of_lt k.isLt,Nat.add_zero]
  · simp only [step,addr,Nat.mul_add_mod,Nat.mod_eq_of_lt k.isLt]

end TruthMines.Results.CapacityLift
