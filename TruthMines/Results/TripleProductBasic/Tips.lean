/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Axis
public import TruthMines.Results.TripleProductBasic.Relabel

/-!
# Staircase contributions on one coordinate axis

Place the three entries of a staircase on the three table cells of a
fixed axis. In that block they have the prescribed margin. In either
other block they contribute the constant margin (3,0,0).
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth (descentExponents)
open scoped Classical

open Finset

@[expose] public def exchange (i : B) : Weyl :=
  fun j => if j = i then Equiv.swap 0 1 else 1

public lemma exchange_self (i : B) : exchange i i = Equiv.swap 0 1 := by simp [exchange]

public lemma exchange_other {i j : B} (h : j ≠ i) : exchange i j = 1 := by simp [exchange,h]

public lemma exchange_mul (i : B) : exchange i * exchange i = 1 := by
  ext j a
  by_cases h : j = i <;> simp [exchange,h]

public lemma exchange_parity (i : B) : parity (exchange i) = -1 := by
  unfold parity
  rw [prod_eq_single i]
  · rw [exchange_self,Equiv.Perm.sign_swap (by decide : (0 : B) ≠ 1)]
    simp
  · intro j _ hj
    simp [exchange_other hj]
  · simp

@[expose] public def tips (σ : Weyl) (i : B) (c : Cell) : ℕ :=
  ∑ b, if c = axis i b then descentExponents (σ i b) else 0

public lemma tips_at (σ : Weyl) (i a : B) :
    tips σ i (axis i a) = descentExponents (σ i a) := by
  simp [tips,(axis_injective i).eq_iff]

public lemma tips_out (σ : Weyl) {i : B} {c : Cell} (h : ¬∃ a, c = axis i a) :
    tips σ i c = 0 := by
  push Not at h
  simp [tips,h]

public lemma tips_sum (σ : Weyl) (i : B) : ∑ c, tips σ i c = 3 := by
  unfold tips
  rw [sum_comm]
  simp only [Fintype.sum_ite_eq',Equiv.sum_comp]
  rfl

public lemma tips_margin (σ : Weyl) (i j a : B) :
    (∑ c : Cell, if c j = a then tips σ i c else 0) =
      if j = i then descentExponents (σ i a) else if a = 0 then 3 else 0 := by
  have he : (∑ c : Cell, if c j = a then tips σ i c else 0) =
      ∑ b, if axis i b j = a then descentExponents (σ i b) else 0 := by
    unfold tips
    simp only [ite_sum_zero]
    rw [sum_comm]
    apply sum_congr rfl
    intro b _
    have hh (c : Cell) :
        (if c j = a then if c = axis i b then descentExponents (σ i b) else 0 else 0) =
          if c = axis i b then (if c j = a then descentExponents (σ i b) else 0) else 0 := by
      split_ifs <;> rfl
    simp only [hh,Fintype.sum_ite_eq']
  rw [he]
  by_cases h : j = i
  · subst j
    simp [axis_self]
  by_cases ha : a = 0
  · subst a
    simp only [axis,ite_eq_right h,↓reduceIte,Equiv.sum_comp]
    rfl
  · simp [axis,h,ha,Ne.symm ha]

end TruthMines.Results.TripleProductBasic
