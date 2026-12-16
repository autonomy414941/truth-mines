import Mathlib.Data.Fintype.EquivFin
import TruthMines.AvoidingLower.Connectivity
import TruthMines.AvoidingLower.Weight

/-!
# A lower bound for k-avoiding words in binary synchronizing automata

For each `1 ≤ k ≤ n-3` the family needs at least
`k (3 ⌊(n-k-1)/2⌋ + 2)` letters to avoid a specific set of size `k`.
For `k = o(n)` the bound is asymptotic to `3kn/2`.
-/

open Finset TruthMines.CernyCubicResetBound

namespace TruthMines.AvoidingLower

/-- A binary strongly connected synchronizing example at every admissible
size. The quantified avoiding word ensures the lower bound is nonvacuous. -/
theorem binary_family (n k : ℕ) (hk : 1 ≤ k) (hn : k+3 ≤ n) :
    ∃ (A : Automaton (Fin n) Bool) (S : Finset (Fin n)),
      A.IsStronglyConnected ∧ A.IsSynchronizing ∧ #S = k ∧
      (∃ w, Disjoint (A.image univ w) S) ∧
      ∀ w, Disjoint (A.image univ w) S → k*(3*((n-k-1)/2)+2) ≤ w.length := by
  let m := n-k-1
  let j := k-1
  have hm : 2 ≤ m := by unfold m; omega
  have hj : j+1 = k := by unfold j; omega
  have hc : Fintype.card (State j m) = n := by
    unfold State
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    unfold m
    omega
  let e := Fintype.equivFinOfCardEq hc
  let B := machine j m
  let A : Automaton (Fin n) Bool := ⟨fun x a => e (B.step (e.symm x) a)⟩
  let S := (targets j m).image e
  have hev (x : Fin n) (w : List Bool) : A.eval x w = e (B.eval (e.symm x) w) := by
    induction w generalizing x with
    | nil => exact (e.apply_symm_apply x).symm
    | cons a w ih =>
      rw [A.eval_cons, ih, B.eval_cons]
      change e (B.eval (e.symm (e _)) w) = _
      rw [e.symm_apply_apply]
  have hsc : A.IsStronglyConnected := by
    intro x y
    obtain ⟨w, hw⟩ := strongly_connected j m hm (e.symm x) (e.symm y)
    exact ⟨w, by rw [hev, hw, e.apply_symm_apply]⟩
  have hsync : A.IsSynchronizing := by
    obtain ⟨w, x, hw⟩ := synchronizing j m hm
    exact ⟨w, e x, fun y => by rw [hev, hw]⟩
  have hs : #S = k := (card_image_of_injective _ e.injective).trans ((card_targets j m).trans hj)
  refine ⟨A, S, hsc, hsync, hs, ?_, ?_⟩
  · have hx : e entry ∉ S := by
      intro h
      obtain ⟨x, hx, he⟩ := mem_image.mp h
      exact path_not_mem 0 (e.injective he ▸ hx)
    obtain ⟨v, z, hv⟩ := hsync
    obtain ⟨u, hu⟩ := hsc z (e entry)
    refine ⟨v ++ u, disjoint_left.mpr ?_⟩
    intro x ha hb
    obtain ⟨y, _, rfl⟩ := A.mem_image.mp ha
    rw [A.eval_append, hv, hu] at hb
    exact hx hb
  · intro w hw
    have hd : Disjoint (B.image univ w) (targets j m) := by
      refine disjoint_left.mpr ?_
      intro x ha hb
      obtain ⟨y, _, rfl⟩ := B.mem_image.mp ha
      apply disjoint_left.mp hw _ (mem_image.mpr ⟨_, hb, rfl⟩)
      exact A.mem_image.mpr ⟨e y, mem_univ _, by rw [hev, e.symm_apply_apply]⟩
    have hl := length_lower w hd
    rw [hj] at hl
    exact hl

end TruthMines.AvoidingLower
