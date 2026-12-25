module

import Mathlib.Tactic.Ring
public import TruthMines.Results.AperiodicReset.Routes
public import TruthMines.Results.AperiodicReset.Packing

/-!
# The cost of the two phases

The remaining charges are the ordinary greedy charges j+1 capped at
2h+1. The doubled partial sum with cap d is j(j+1) minus the
triangular tail beyond d.
-/

@[expose] public section


open Finset TruthMines.Core.Automata

namespace TruthMines.Results.AperiodicReset

variable {Q α : Type*} [DecidableEq Q] {A : Automaton Q α} {U X S : Finset Q}

private def cost (d j : ℕ) := j*(j+1) - (j-d)*(j-d+1)

private lemma next_cost (d j : ℕ) :
    cost d (j+1) = cost d j + 2*min (j+1) d := by
  unfold cost
  rcases le_or_gt d j with h|h
  · rw [min_eq_right (by omega),show j+1-d=j-d+1 by omega]
    have hi := Nat.mul_le_mul (Nat.sub_le j d) (Nat.add_le_add_right (Nat.sub_le j d) 1)
    have hj : (j-d+1)*(j-d+1+1) + 2*d + j*(j+1) =
        (j+1)*(j+1+1) + (j-d)*(j-d+1) := by
      have hh := Nat.sub_add_cancel h
      nlinarith
    omega
  rw [min_eq_left (by omega),Nat.sub_eq_zero_of_le h.le,Nat.sub_eq_zero_of_le h]
  simp only [Nat.zero_mul,Nat.sub_zero]
  ring

private lemma increasing (d : ℕ) : Monotone (cost d) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [next_cost]
  omega

private lemma finish (R : Region A U) (hX : Independent A X) {S : Finset Q} (hS : S ⊆ U) :
    ∃ w : List α, remain A U S w = ∅ ∧
      2*w.length + cost (2*#(U \ X)+1) (#U-#S) ≤ cost (2*#(U \ X)+1) #U := by
  rcases S.eq_empty_or_nonempty with h|h
  · subst S
    exact ⟨[],by simp [remain,Automaton.image],by simp⟩
  obtain ⟨w,hw,ht⟩ := advance R hX hS h
  obtain ⟨v,hv,hl⟩ := finish R hX (remain_sub A U S w)
  refine ⟨w++v,by rw [R.append]; exact hv,?_⟩
  rw [List.length_append]
  have hs := card_le_card hS
  have hh := increasing (2*#(U \ X)+1) (show #U-#S+1 ≤ #U - #(remain A U S w) by omega)
  rw [next_cost] at hh
  omega
termination_by #S

private lemma estimate (r h a b : ℕ) (ha : 4*a ≤ (h+1)^2)
    (hb : 2*b + cost (2*h+1) h ≤ cost (2*h+1) r) :
    36*(a+b) ≤ 16*r^2 + 22*r + 9 := by
  let z := r-(2*h+1)
  unfold cost at hb
  rw [show h-(2*h+1)=0 by omega,zero_mul,Nat.sub_zero] at hb
  have hz : z ≤ r := Nat.sub_le _ _
  have hs := Nat.mul_le_mul hz (Nat.add_le_add_right hz 1)
  have he : 2*b + h*(h+1) + z*(z+1) ≤ r*(r+1) := by unfold z at *; omega
  have ht : r ≤ 2*h+z+1 := by unfold z; omega
  have hu : 2*r^2 ≤ 9*h^2+18*z^2+4*r := by
    have hu' : 0 ≤ ((h:ℤ)-4*z)^2 := sq_nonneg _
    have hl : 2*((r:ℤ)-1)^2 ≤ 9*(h:ℤ)^2+18*(z:ℤ)^2+2 := by
      have hh : (r:ℤ) ≤ 2*(h:ℤ)+z+1 := by exact_mod_cast ht
      by_cases hr : r = 0
      · subst r
        simp
        nlinarith [sq_nonneg (h:ℤ),sq_nonneg (z:ℤ)]
      have hp : (1:ℤ) ≤ r := by omega
      nlinarith [mul_self_le_mul_self (show (0:ℤ) ≤ (r:ℤ)-1 by omega)
        (show (r:ℤ)-1 ≤ 2*(h:ℤ)+z by omega)]
    have hk : 2*(r:ℤ)^2 ≤ 9*(h:ℤ)^2+18*(z:ℤ)^2+4*r := by linarith
    exact_mod_cast hk
  nlinarith

/-- Absorb r transient states at cost at most (16r²+22r+9)/36.
Only individual letters need to have trivial cycles. -/
theorem aperiodic_absorption (R : Region A U) (ha : AcyclicLetters A) :
    ∃ w : List α, remain A U U w = ∅ ∧ 36*w.length ≤ 16*(#U)^2+22*#U+9 := by
  obtain ⟨w,hw,hl⟩ := pack R ha
  have hs := remain_sub A U U w
  obtain ⟨v,hv,hb⟩ := finish R hw hs
  rw [card_sdiff_of_subset hs] at hb
  exact ⟨w++v,by rw [R.append]; exact hv,by rw [List.length_append]; exact estimate _ _ _ _ hl hb⟩

end TruthMines.Results.AperiodicReset
