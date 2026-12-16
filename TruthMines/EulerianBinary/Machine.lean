import TruthMines.CernyCubicResetBound.AutomataAndCorank
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Two reflections with complementary exceptions

Number the states cyclically. The first letter maps x to 1-x,
except that 0 goes to 0. The second maps x to -1-x, except
that -1 goes to 1. The two changes cancel in the total indegree.
-/

open Finset TruthMines.CernyCubicResetBound

namespace TruthMines.EulerianBinary

def machine (n : ℕ) : Automaton (ZMod n) Bool :=
  ⟨fun x b => if b then (if x = -1 then 1 else -1-x) else
    (if x = 0 then 0 else 1-x)⟩

variable {n : ℕ} [NeZero n]

lemma balanced (f : ZMod n → ℕ) :
    (∑ x, f ((machine n).step x false)) + (∑ x, f ((machine n).step x true)) =
      2 * ∑ x, f x := by
  let A := machine n
  let g (x) := f (A.step x true)
  have he (x : ZMod n) :
      f (A.step x false) + g (x-1) = f (1-x) + f (-x) := by
    unfold g A machine
    by_cases h : x = 0
    · simp [h,add_comm]
    have hn : x-1 ≠ -1 := fun e => h (by simpa using sub_eq_iff_eq_add.mp e)
    simp [hn,h,show -1-(x-1) = -x by ring]
  have hw : (∑ x, g (x-1)) = ∑ x, g x :=
    Equiv.sum_comp (Equiv.subRight (1 : ZMod n)) g
  have hh := sum_congr (s₁ := univ) rfl (fun x _ => he x)
  rw [sum_add_distrib,sum_add_distrib,hw,show (∑ x, f (1-x)) = ∑ x, f x from
    Equiv.sum_comp (Equiv.subLeft (1 : ZMod n)) f,show (∑ x, f (-x)) = ∑ x, f x from
    Equiv.sum_comp (Equiv.neg _) f,← two_mul] at hh
  exact hh

lemma balance (S : Finset (ZMod n)) :
    #((machine n).preimage S [false]) + #((machine n).preimage S [true]) = 2*#S := by
  have h := balanced (fun x => if x ∈ S then 1 else 0)
  simpa only [Automaton.preimage,Automaton.eval_singleton,← card_filter,
    filter_mem_eq_inter,univ_inter] using! h

/-- Each state has two incoming edges counted with multiplicity. -/
theorem indegree (x : ZMod n) :
    #((machine n).preimage {x} [false]) + #((machine n).preimage {x} [true]) = 2 := by
  simpa using balance {x}

/-- In a balanced automaton, synchronization implies strong
connectivity. A forward closed set is also closed under preimages. -/
lemma connected_of_balanced {A : Automaton (ZMod n) Bool}
    (hb : ∀ S, #(A.preimage S [false]) + #(A.preimage S [true]) = 2*#S)
    (hs : A.IsSynchronizing) : A.IsStronglyConnected := by
  classical
  obtain ⟨w,z,hw⟩ := hs
  let S := univ.filter (fun y => ∃ v, A.eval z v = y)
  have mem (y) : y ∈ S ↔ ∃ v, A.eval z v = y := by simp [S]
  have hl (b) : S ⊆ A.preimage S [b] := by
    intro x hx
    obtain ⟨v,rfl⟩ := (mem x).mp hx
    exact A.mem_preimage.mpr ((mem _).mpr ⟨v++[b],A.eval_append ..⟩)
  have he (b) : A.preimage S [b] = S := by
    have hh : #(A.preimage S [false]) + #(A.preimage S [true]) = 2*#S := hb S
    have ha := card_le_card (hl false)
    have hb := card_le_card (hl true)
    exact (eq_of_subset_of_card_le (hl b) (by cases b <;> omega)).symm
  have pull (v : List Bool) (x : ZMod n) (hx : A.eval x v ∈ S) : x ∈ S := by
    induction v generalizing x with
    | nil => exact hx
    | cons b v ih =>
      have hh : x ∈ A.preimage S [b] := A.mem_preimage.mpr (ih (A.step x b) hx)
      rwa [he] at hh
  intro x y
  have hz : z ∈ S := (mem _).mpr ⟨[],rfl⟩
  obtain ⟨v,hv⟩ := (mem y).mp (pull w y (by rwa [hw]))
  exact ⟨w++v,by rw [Automaton.eval_append,hw]; exact hv⟩

lemma connected (hs : (machine n).IsSynchronizing) : (machine n).IsStronglyConnected :=
  connected_of_balanced balance hs

end TruthMines.EulerianBinary
