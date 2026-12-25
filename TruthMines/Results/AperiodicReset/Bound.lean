module

import Mathlib.Tactic.IntervalCases
public import TruthMines.Results.AperiodicReset.Cost
public import TruthMines.Results.AperiodicReset.Core

/-!
# The reset threshold of aperiodic automata is at most 4n²/9

The saving is on the states outside the sink component. An initial
sequence of letter powers pays for many missing states at a discount.
The independent set left at the end of that sequence shortens the
worst-case paths for all subsequent steps.
-/

@[expose] public section


open Finset TruthMines.Core.Automata

namespace TruthMines.Results.AperiodicReset

variable {Q α : Type*} {A : Automaton Q α}

variable [Fintype Q] [DecidableEq Q]

omit [DecidableEq Q] in
private lemma stabilizes (ha : ∀ (w : List α) (x : Q) (i : ℕ), 0 < i →
    (act A w)^[i] x = x → A.eval x w = x) : Aperiodic A := by
  intro w x
  let f := act A w
  have hc : Fintype.card Q < Fintype.card (Fin (Fintype.card Q + 1)) := by simp
  obtain ⟨i,j,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun t : Fin (Fintype.card Q + 1) => f^[t.val] x) hc
  have hh (k l : ℕ) (h : k < l) (hk : f^[k] x = f^[l] x) :
      f^[k+1] x = f^[k] x := by
    rw [Function.iterate_succ_apply']
    apply ha w _ (l-k) (by omega)
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel h.le]
    exact hk.symm
  rcases lt_or_gt_of_ne hne with h|h
  · exact ⟨i.val,hh i.val j.val h he⟩
  exact ⟨j.val,hh j.val i.val h he.symm⟩

private lemma outside (hs : A.IsSynchronizing) : Region A (univ \ A.sinkFinset) where
  closed x hx w := by
    have hh : x ∈ A.sinkFinset := by simpa using hx
    simpa using A.eval_mem_sinkFinset hh w
  exit x _ := by
    obtain ⟨w,_,hw⟩ := A.exists_word_to_sinkFinset hs x
    exact ⟨w,by simpa using hw⟩

private lemma combine (r k a b : ℕ) (hk : 0 < k)
    (ha : 36*a ≤ 16*r^2 + 22*r + 9) (hb : 8*b + 6 ≤ 3*k^2+3*k) :
    9*(a+b) ≤ 4*(r+k)^2 := by
  have hh : 27*k ≤ 5*k^2+36 := by
    rcases le_or_gt 3 k with h|h
    · nlinarith
    interval_cases k <;> decide
  nlinarith [Nat.mul_le_mul_left r (show 1 ≤ k from hk)]

/-- Aperiodic synchronizing automata, with no restriction on the
alphabet or the size of the sink component. -/
theorem aperiodic_reset_bound_proof (hs : A.IsSynchronizing)
    (h : ∀ (w : List α) (x : Q) (i : ℕ), 0 < i → (act A w)^[i] x = x → A.eval x w = x) :
    9*A.resetThreshold ≤ 4*(Fintype.card Q)^2 := by
  have ha := stabilizes h
  let U := univ \ A.sinkFinset
  have R : Region A U := outside hs
  obtain ⟨v,hv,hl⟩ := aperiodic_absorption R ha.letters
  obtain ⟨w,⟨z,hz⟩,hw⟩ := core hs ha
  have he (x : Q) : A.eval x v ∈ A.sinkFinset := by
    by_contra hn
    have h : A.eval x v ∈ U := mem_sdiff.mpr ⟨mem_univ _,hn⟩
    have hx : x ∈ U := by_contra fun hx => R.closed x hx _ h
    have hh : A.eval x v ∈ remain A U U v :=
      mem_inter.mpr ⟨A.mem_image.mpr ⟨x,hx,rfl⟩,h⟩
    simp [hv] at hh
  have hr : A.IsResetWord (v++w) := by
    refine ⟨z.val,fun x => ?_⟩
    rw [Automaton.eval_append]
    simpa using congrArg Subtype.val (hz ⟨_,he x⟩)
  have hk := card_pos.mpr (A.sinkFinset_nonempty_of_isSynchronizing hs)
  have : Nonempty Q := ⟨z.val⟩
  have hh : #U + #A.sinkFinset = Fintype.card Q := by
    simpa [U] using card_sdiff_add_card_eq_card (subset_univ A.sinkFinset)
  have ht := combine _ _ _ _ hk hl hw
  rw [hh] at ht
  have hc := A.resetThreshold_le_of_isResetWord hr
  rw [List.length_append] at hc
  omega

end TruthMines.Results.AperiodicReset
