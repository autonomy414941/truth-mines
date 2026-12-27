/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Tables
import Mathlib.Tactic.FinCases

/-!
# The two lower rows and the off-axis counts

At least one exponent of each exterior letter lies off the first
coordinate. The two lower rows therefore contain the exterior degree
and all off-axis tensor letters.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth (descentExponents)
open scoped Classical

open Finset

namespace Table

variable (t : Table)

@[expose] public def off (i : B) := t.margin i 1 + t.margin i 2

public lemma wedge_off (i : B) : t.wedge i 1 + t.wedge i 2 = t.l i + t.pair i 0 := by
  have h := t.sum_wedge i
  rw [Fin.sum_univ_three] at h
  have h0 := t.wedge_pair i 0
  omega

public lemma single_le (i a : B) : t.single i a ≤ t.k i :=
  single_le_sum (f := t.single i) (fun _ _ => Nat.zero_le _) (mem_univ a)

public lemma wedge_le (i a : B) : t.wedge i a ≤ t.l i :=
  (Nat.le_add_right _ _).trans_eq (t.wedge_pair i a)

public lemma off_sum (i : B) :
    t.off i = ∑ c : Cell, if c i = 0 then 0 else t.tri c := by
  unfold off margin
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro c _
  have h : c i = 0 ∨ c i = 1 ∨ c i = 2 := by
    generalize c i = a
    fin_cases a <;> decide
  rcases h with e|e|e <;> simp [e]

end Table

namespace Raw

variable (r : Raw)

@[expose] public def lower : Prop := ∀ i, r.wt i 2 < r.wt i 1
@[expose] public def u (i : B) := r.wt i 1 - 1
@[expose] public def v (i : B) := r.wt i 2
@[expose] public def tail (i : B) := r.u i + r.v i - r.1.l i
@[expose] public def total := ∑ i, r.tail i
@[expose] public def other (i : B) := ∑ j ∈ univ.erase i, r.tail j
@[expose] public def room (i : B) := r.1.l i + r.1.k i + r.other i
@[expose] public def fits : Prop := ∀ i, r.u i ≤ r.room i

public lemma lower_of_ordered (h : r.ordered) : r.lower := fun i => (r.ordered_iff.mp h i).2

public lemma tail_other (i : B) : r.tail i + r.other i = r.total :=
  add_sum_erase _ _ (mem_univ i)

public lemma shift_sum (i : B) :
    descentExponents (r.2 i 0) + descentExponents (r.2 i 1) + descentExponents (r.2 i 2) = 3 := by
  rw [← Fin.sum_univ_three (fun a => descentExponents (r.2 i a)),Equiv.sum_comp]
  rfl

public lemma lower_bound (h : r.lower) (i : B) :
    r.1.l i + r.1.off i ≤ r.u i + r.v i := by
  have hw := r.1.wedge_off i
  have hs := r.shift_sum i
  have hx : descentExponents (r.2 i 0) ≤ 2 := Nat.sub_le _ _
  have hh := h i
  unfold u v Table.off wt Table.count at *
  omega

public lemma tail_add (h : r.lower) (i : B) : r.tail i + r.1.l i = r.u i + r.v i :=
  Nat.sub_add_cancel ((Nat.le_add_right _ _).trans (r.lower_bound h i))

public lemma off_le (h : r.lower) (i : B) : r.1.off i ≤ r.tail i := by
  have h₁ := r.lower_bound h i
  have h₂ := r.tail_add h i
  omega

public lemma v_le (h : r.lower) (i : B) : r.v i ≤ r.u i :=
  Nat.le_sub_one_of_lt (h i)

public lemma first_row (h : r.lower) (i : B) :
    r.wt i 0 + r.u i + r.v i = r.1.n + r.1.k i + 2 * r.1.l i + 2 := by
  have hu := h i
  have he := r.wt_sum i
  rw [Fin.sum_univ_three] at he
  unfold u v
  omega

end Raw

end TruthMines.Results.TripleProductBasic
