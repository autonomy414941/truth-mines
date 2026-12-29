/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.SchurExpansion

/-!
# Cancellation of inadmissible terms by reflection
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth (descentExponents)
open scoped Classical

/-!
## Staircase contributions on one coordinate axis

Place the three entries of a staircase on the three table cells of a
fixed axis. In that block they have the prescribed margin. In either
other block they contribute the constant margin (3,0,0).
-/

section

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

end

/-!
## Rebalancing a table at a failed support inequality

Adjoin the staircase to the three cells, switch its first two
entries and remove it again. This preserves every shifted exponent.
-/

section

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

end

/-!
## Cancellation of all tables without room for integral support

Choose a failing block from the set of failures alone. Since the
adjustment preserves this entire set, even simultaneous failures
cancel in pairs.
-/

section

namespace Raw

private def pick (p : B → Prop) : B := if h : ∃ i, p i then h.choose else 0

private def failed (r : Raw) : B → Prop := fun i => r.room i < r.u i

private lemma failure {r : Raw} (h : ¬r.fits) :
    r.room (pick (failed r)) < r.u (pick (failed r)) := by
  unfold fits at h
  push Not at h
  have he : ∃ i, failed r i := h
  change failed r _
  rw [pick,dite_eq_left he]
  exact he.choose_spec

private def pairUp (r : Raw) : Raw :=
  if r.ordered ∧ ¬r.fits then r.adjust (pick (failed r)) else r

private lemma twice : Function.Involutive pairUp := by
  intro r
  by_cases h : r.ordered ∧ ¬r.fits
  · have hi := failure h.2
    have he : failed (r.adjust (pick (failed r))) = failed r :=
      funext fun i => propext (adjust_failure h.1 hi i)
    have hn : ¬(r.adjust (pick (failed r))).fits :=
      fun hf => not_lt.mpr (hf _) ((adjust_failure h.1 hi _).mpr hi)
    conv_lhs => arg 1; rw [pairUp,ite_eq_left h]
    rw [pairUp,ite_eq_left ⟨adjust_ordered h.1 hi,hn⟩,he]
    exact adjust_twice h.1 hi
  · simp [pairUp,h]

private lemma adjust_neg (P : Parameters) (S : ℂ) (A : Weights)
    {r : Raw} {i : B} (h : r.ordered) (hi : r.room i < r.u i) :
    P.summand S A (r.adjust i) = -P.summand S A r := by
  have ho := adjust_ordered h hi
  have he : (r.adjust i).schurs P.D ho = r.schurs P.D h := by
    unfold schurs
    apply Finset.prod_congr rfl
    intro j _
    have hp : (r.adjust i).partition ho j = r.partition h j :=
      Subtype.ext (by change (r.adjust i).shape j = r.shape j
                      unfold shape
                      rw [adjust_wt h hi])
    rw [hp]
  have hs : P.scalar S A (r.adjust i).1 = P.scalar S A r.1 := by
    simp only [Parameters.scalar,frequency,adjust_n h hi,adjust_k,adjust_l]
  rw [Parameters.summand,Parameters.summand,dite_eq_left ho,dite_eq_left h,he,
    Parameters.coefficient,Parameters.coefficient,hs,show (r.adjust i).2 = r.2 * exchange i from rfl,
    parity_mul,exchange_parity]
  simp

end Raw

public abbrev Good := {r : Raw // r.ordered ∧ r.fits}

open Raw

public theorem good_sum {P : Parameters} {S : ℂ} (A : Weights) (hc : P.cone S) :
    HasSum (fun g : Good => P.summand S A g.val) (P.euler S A) := by
  let e : Equiv.Perm Raw := Function.Involutive.toPerm pairUp twice
  have hs := Parameters.expansion A hc
  have ha := (hs.add (e.hasSum_iff.mpr hs)).div_const 2
  rw [add_self_div_two] at ha
  change HasSum (P.summand S A ∘ (Subtype.val : Good → Raw)) (P.euler S A)
  apply (hasSum_subtype_iff_indicator (s := {r : Raw | r.ordered ∧ r.fits})).mpr
  refine ha.congr_fun fun r => ?_
  change _ = (P.summand S A r + P.summand S A (pairUp r)) / 2
  by_cases ho : r.ordered
  · by_cases hf : r.fits
    · simp [Set.indicator,ho,hf,pairUp,add_self_div_two]
    · rw [pairUp,ite_eq_left ⟨ho,hf⟩,adjust_neg P S A ho (failure hf)]
      simp [Set.indicator,hf]
  · simp [Set.indicator,pairUp,Parameters.summand,ho]

end

end TruthMines.Results.TripleProductBasic
