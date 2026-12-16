import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic

/-!
Homogeneous linear systems over a domain. Eliminate a pivot without
division and keep track of the common scale of all free coordinates.
-/

open Finset

namespace TruthMines.PartitionStability

variable {R A B : Type} [CommRing R] [IsDomain R] [Fintype B]

theorem eliminate (s : Finset A) (X : B → R) (M : A → B → R) :
    ∃ (y : B → R) (q : R) (p : Finset B), q ≠ 0 ∧ p.card ≤ s.card ∧
      (∀ j ∉ p, y j = q * X j) ∧ (∀ i ∈ s, ∑ j, M i j * y j = 0) := by
  classical
  induction s using Finset.induction_on generalizing M with
  | empty => exact ⟨X,1,∅,one_ne_zero,le_rfl,by simp,by simp⟩
  | @insert a s ha ih =>
    rw [card_insert_of_notMem ha]
    by_cases h : ∀ j, M a j = 0
    · obtain ⟨y,q,p,hq,hp,hy,hs⟩ := ih M
      refine ⟨y,q,p,hq,hp.trans (Nat.le_succ _),hy,fun i hi => ?_⟩
      rcases mem_insert.mp hi with rfl|hi
      · simp [h]
      · exact hs i hi
    push Not at h
    obtain ⟨b,hb⟩ := h
    let N (i : A) (j : B) := M a b * M i j - M i b * M a j
    obtain ⟨y,q,p,hq,hp,hy,hs⟩ := ih N
    let z (j : B) := M a b * y j - if j = b then ∑ k, M a k * y k else 0
    refine ⟨z,M a b * q,insert b p,mul_ne_zero hb hq,
      (card_insert_le _ _).trans (Nat.add_le_add_right hp _),?_,?_⟩
    · intro j hj
      simp only [mem_insert, not_or] at hj
      simp [z,hj.1,hy j hj.2,mul_assoc]
    intro i hi
    have he : ∑ j, M i j * z j = ∑ j, N i j * y j := by
      simp only [z, N, mul_sub, sub_mul, sum_sub_distrib, mul_ite, mul_zero,
        sum_ite_eq', mem_univ, ite_true, mul_assoc, ← mul_sum]
      have hx (j) : M i j * (M a b * y j) = M a b * (M i j * y j) := mul_left_comm _ _ _
      simp only [hx, ← mul_sum]
    rw [he]
    rcases mem_insert.mp hi with rfl|hi
    · simp [N]
    · exact hs i hi

end TruthMines.PartitionStability
