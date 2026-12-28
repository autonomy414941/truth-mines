/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.SecondOrder.Scaling

/-!
# Realizing digit sequences by non-overlapping codes

The two endpoint terms in each convolution after the second
level already cover the preceding level. Thus every choice of left
counts bounded by q-1 is feasible once its first digit is positive.
We keep one extra level to read the right count at the target length.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.SecondOrder

open Finset
noncomputable section

variable {q n : ℕ}

private lemma available_words (hn : 2 ≤ n) (F : FeasibleProfile q n) :
    q-1 ≤ F.size := by
  have ha := F.l1_pos
  have hb := F.r1_pos
  have hq := F.level1_sum
  have hw (m : ℕ) (hm : 2 ≤ m) (hmn : m ≤ n) :
      q-1 ≤ ∑ j ∈ Icc 1 (m-1), F.l j * F.r (m-j) := by
    induction m, hm using Nat.le_induction with
    | base =>
      rw [show 2-1=1 by rfl, Icc_self, sum_singleton]
      norm_num
      nlinarith
    | succ m hm ih =>
      have hh := ih (by omega)
      rw [← F.level_step m hm (by omega)] at hh
      have hs : ({1,m} : Finset ℕ) ⊆ Icc 1 (m+1-1) := by
        intro j hj
        simp only [mem_insert, mem_singleton, mem_Icc] at hj ⊢
        omega
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _))
      rw [sum_insert (by simp; omega), sum_singleton, Nat.add_sub_cancel,
        show m+1-m=1 by omega]
      nlinarith
  exact hw n hn le_rfl

theorem digits_feasible (hn : 2 ≤ n) (l : ℕ → ℕ) (ha : 1 ≤ l 1)
    (hb : ∀ i, 1 ≤ i → l i < q) :
    ∃ F : FeasibleProfile q n, F.l = l := by
  induction n, hn using Nat.le_induction with
  | base =>
    have := hb 1 le_rfl
    exact ⟨⟨l,fun _ => q-l 1,ha,by omega,by omega,by intros; omega⟩,rfl⟩
  | succ n hn ih =>
    obtain ⟨F,hF⟩ := ih
    subst l
    have hh := available_words hn F
    have hl := hb n (by omega)
    let r (i : ℕ) : ℕ := if i=n then F.size-F.l i else F.r i
    have hr : r 1 = F.r 1 := ite_eq_right (by omega)
    refine ⟨⟨F.l,r,ha,by rw [hr]; exact F.r1_pos,by rw [hr]; exact F.level1_sum,?_⟩,rfl⟩
    intro i hi hu
    have he : ∑ j ∈ Icc 1 (i-1), F.l j * r (i-j) =
        ∑ j ∈ Icc 1 (i-1), F.l j * F.r (i-j) := by
      refine sum_congr rfl fun j hj => ?_
      have := mem_Icc.mp hj
      simp [r, show i-j ≠ n by omega]
    rw [he]
    by_cases h : i = n
    · subst i
      change F.l n + r n = F.size
      simp only [r, ite_true]
      omega
    · simp only [r, h, ite_false]
      exact F.level_step i hi (by omega)

/-- The right count of a one-level extension gives a lower bound
for the actual maximum. -/
theorem right_attained (hn : 2 ≤ n) (F : FeasibleProfile q (n+1)) :
    F.r n ≤ maxNonOverlappingCard q n := by
  let G : FeasibleProfile q n :=
    ⟨F.l,F.r,F.l1_pos,F.r1_pos,F.level1_sum,fun i hi hu => F.level_step i hi (by omega)⟩
  obtain ⟨C,hC,hcard⟩ := exists_code_of_feasibleProfile hn G
  have he : F.l n + F.r n = G.size := F.level_step n hn (by omega)
  rw [← hcard] at he
  exact le_trans (by omega : F.r n ≤ C.card) (card_le_maxNonOverlappingCard hC)

end

end TruthMines.NonOverlappingCodes.SecondOrder
