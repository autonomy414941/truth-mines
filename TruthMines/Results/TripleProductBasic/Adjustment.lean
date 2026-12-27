/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Tips

/-!
# Rebalancing a table at a failed support inequality

Adjoin the staircase to the three cells, switch its first two
entries and remove it again. This preserves every shifted exponent.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth (descentExponents)
open scoped Classical

open Finset

namespace Raw

variable (r : Raw) (i : B)

@[expose] public def adjust : Raw :=
  ((fun x => match x with
    | .inl c => r.1.tri c + tips r.2 i c - tips (r.2 * exchange i) i c
    | .inr a => r.1 (.inr a)), r.2 * exchange i)

public lemma adjust_k (j : B) : (r.adjust i).1.k j = r.1.k j := rfl
public lemma adjust_l (j : B) : (r.adjust i).1.l j = r.1.l j := rfl

variable {r i}

public lemma adjust_balance (h : r.ordered) (hi : r.room i < r.u i) (c : Cell) :
    (r.adjust i).1.tri c + tips (r.adjust i).2 i c = r.1.tri c + tips r.2 i c := by
  apply Nat.sub_add_cancel
  by_cases he : ∃ a, c = axis i a
  · obtain ⟨a,rfl⟩ := he
    rw [tips_at,tips_at]
    by_cases ha : a ≤ 1
    · exact (show descentExponents _ ≤ 2 from Nat.sub_le _ _).trans (r.free_shift h i hi a ha)
    have ha₀ : a ≠ 0 := fun e => ha (by rw [e]; decide)
    have ha₁ : a ≠ 1 := fun e => ha (by rw [e])
    simp [exchange_self,Equiv.swap_apply_of_ne_of_ne ha₀ ha₁]
  · rw [tips_out _ he]
    exact Nat.zero_le _

public lemma adjust_n (h : r.ordered) (hi : r.room i < r.u i) :
    (r.adjust i).1.n = r.1.n := by
  have he := sum_congr (s₁ := univ) rfl (fun c _ => adjust_balance h hi c)
  rw [sum_add_distrib,sum_add_distrib,tips_sum,tips_sum] at he
  exact Nat.add_right_cancel he

private lemma adjust_margin (h : r.ordered) (hi : r.room i < r.u i) (j a : B) :
    (r.adjust i).1.margin j a + (if j = i then descentExponents ((r.adjust i).2 i a)
      else if a = 0 then 3 else 0) =
    r.1.margin j a + (if j = i then descentExponents (r.2 i a)
      else if a = 0 then 3 else 0) := by
  rw [← tips_margin,← tips_margin,Table.margin,Table.margin,
    ← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro c _
  split
  · exact adjust_balance h hi c
  · rfl

public lemma adjust_wt (h : r.ordered) (hi : r.room i < r.u i) :
    (r.adjust i).wt = r.wt := by
  funext j a
  have he := adjust_margin h hi j a
  have hs : (r.adjust i).1.single j a = r.1.single j a := rfl
  have hw : (r.adjust i).1.wedge j a = r.1.wedge j a := rfl
  unfold wt Table.count
  rw [hs,hw]
  by_cases hj : j = i
  · subst j
    rw [ite_eq_left rfl,ite_eq_left rfl] at he
    omega
  rw [ite_eq_right hj,ite_eq_right hj] at he
  have hm := Nat.add_right_cancel he
  rw [hm,show (r.adjust i).2 j = r.2 j by simp [adjust,exchange_other hj]]

public lemma adjust_ordered (h : r.ordered) (hi : r.room i < r.u i) :
    (r.adjust i).ordered := by
  unfold ordered
  rw [adjust_wt h hi]
  exact h

public lemma adjust_failure (h : r.ordered) (hi : r.room i < r.u i) (j : B) :
    (r.adjust i).room j < (r.adjust i).u j ↔ r.room j < r.u j := by
  simp only [room,other,tail,u,v,adjust_wt h hi,adjust_l,adjust_k]

public lemma adjust_twice (h : r.ordered) (hi : r.room i < r.u i) :
    (r.adjust i).adjust i = r := by
  have he : ((r.adjust i).adjust i).2 = r.2 := by
    change r.2 * exchange i * exchange i = _
    rw [mul_assoc,exchange_mul,mul_one]
  refine Prod.ext ?_ he
  funext x
  rcases x with c|y
  · have ha := adjust_balance (adjust_ordered h hi) ((adjust_failure h hi i).mpr hi) c
    rw [he,adjust_balance h hi] at ha
    exact Nat.add_right_cancel ha
  · rfl

end Raw

end TruthMines.Results.TripleProductBasic
