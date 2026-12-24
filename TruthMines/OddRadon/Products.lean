module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Algebra.Group.Prod

/-!
# Nodal monodromy on the product-one torus

In a tensor product of unipotent blocks write the coefficients using
the subset of factors carrying the upper basis vector. A loop around
the product once acts on invariant tensors by one Jordan block even
when any number of the roots coincide.
-/

@[expose] public section

namespace TruthMines.OddRadon

noncomputable section

namespace Node

open Finset

variable {I P : Type*} [DecidableEq I] [AddCommGroup P]

def lower (v : Finset I → P) (i : I) (s : Finset I) : P :=
  if i ∈ s then 0 else v (insert i s)

def turn (v : Finset I → P) (i : I) : Finset I → P :=
  v + lower v i

def Fixed (v : Finset I → P) : Prop := ∀ i j, turn v i = turn v j

def pair (I : Type*) (u : P × P) (s : Finset I) : P :=
  if #s = 0 then u.1 else if #s = 1 then u.2 else 0

theorem lower_eq {v : Finset I → P} (h : Fixed v) (i j : I) :
    lower v i = lower v j := add_left_cancel (h i j)

theorem singleton_eq {v : Finset I → P} (h : Fixed v) (i j : I) :
    v {i} = v {j} := by simpa [lower] using congrFun (lower_eq h i j) ∅

theorem higher_zero {v : Finset I → P} (h : Fixed v) {s : Finset I}
    (hs : 1 < #s) : v s = 0 := by
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < #s)
  obtain ⟨j,hj,hne⟩ := Finset.exists_mem_ne hs i
  have h' := congrFun (lower_eq h i j) (s.erase i)
  simpa [lower, hne, hj, insert_erase hi] using h'

theorem normal_form {v : Finset I → P} (h : Fixed v) (i : I) :
    v = pair I (v ∅, v {i}) := by
  funext s
  by_cases hx : #s = 0
  · rw [card_eq_zero.mp hx]
    simp [pair]
  by_cases hy : #s = 1
  · obtain ⟨j, rfl⟩ := card_eq_one.mp hy
    simpa [pair] using singleton_eq h j i
  simp [pair, hx, hy, higher_zero h (show 1 < #s from by omega)]

theorem lower_pair (i : I) (u : P × P) :
    lower (pair I u) i = pair I (u.2,0) := by
  funext s
  by_cases h : i ∈ s
  · have hp := card_pos.mpr (show s.Nonempty from ⟨i,h⟩)
    simp [lower, h, pair, Nat.ne_of_gt hp]
  · simp [lower, h, pair, card_insert_of_notMem h]

theorem turn_pair (i : I) (u : P × P) :
    turn (pair I u) i = pair I (u.1 + u.2, u.2) := by
  rw [turn, lower_pair]
  funext s
  simp only [Pi.add_apply, pair]
  split <;> simp

theorem fixed_pair (u : P × P) : Fixed (pair I u) := by
  intro i j
  rw [turn_pair, turn_pair]

theorem exact_block (i : I) (v : Finset I → P) :
    Fixed v ↔ ∃! u : P × P, pair I u = v ∧
      ∀ j, turn v j = pair I (u.1 + u.2,u.2) := by
  constructor
  · intro h
    have hv := normal_form h i
    refine ⟨(v ∅,v {i}), ⟨hv.symm, fun j => ?_⟩, fun u hu => ?_⟩
    · exact (congrArg (fun w => turn w j) hv).trans (turn_pair j _)
    · apply Prod.ext
      · simpa [pair] using congrFun hu.1 ∅
      · simpa [pair] using congrFun hu.1 {i}
  · rintro ⟨u,⟨rfl,_⟩,_⟩
    exact fixed_pair _

theorem all_permutations {v : Finset I → P} (h : Fixed v)
    (σ : Equiv.Perm I) (s : Finset I) : v (s.map σ.toEmbedding) = v s := by
  cases isEmpty_or_nonempty I with
  | inl hI => rw [show s = ∅ from Finset.eq_empty_of_isEmpty s]; simp
  | inr hi =>
    obtain ⟨i⟩ := hi
    rw [normal_form h i]
    simp [pair]

end Node

end

end TruthMines.OddRadon
