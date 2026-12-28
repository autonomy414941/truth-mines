/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.ClassicalLengths.Sign

/-!
# Profiles with an unbroken initial run

Use the negative constant term on the right, and at the final
level put the full objective on the right. The first-variation
comparison then applies without assumptions on the later left counts.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.ClassicalLengths

open Finset SecondOrder
noncomputable section

variable {k n i j r m : ℕ} {d t : ℝ}

lemma binary_first (F : FeasibleProfile 2 n) : F.l 1 = 1 ∧ F.r 1 = 1 := by
  have := F.level1_sum
  have := F.l1_pos
  have := F.r1_pos
  omega

lemma Root.size_identity (p : Root k n d t) :
    (comp k (n-k-1):ℝ)*t^n = d * v k t (n-k-1) := by
  have := p.length.room
  rw [← p.root,v,scaled,mul_left_comm,← pow_add, show k+1+(n-k-1)=n by omega]

theorem Root.extension (p : Root k n d t) (F : FeasibleProfile 2 n)
    (hs : ∀ i, 1 ≤ i → i ≤ k → F.l i = 1) :
    F.size ≤ comp k (n-k-1) := by
  have hn := p.length.room
  let A (i : ℕ) := if i=n then 0 else scaled F.l t i
  let R (i : ℕ) := if i=0 then -1 else if i=n then (F.size:ℝ)*t^n else scaled F.r t i
  have ha (i : ℕ) : 0 ≤ A i := by
    unfold A
    split
    · exact le_rfl
    · exact scaled_nonneg _ p.t_pos.le _
  have hx (i : ℕ) (hi : 1 ≤ i) (hik : i ≤ k) : A i = t^i := by
    simp [A, show i ≠ n by omega, scaled, hs i hi hik]
  have hr (j : ℕ) (hj : j ≤ n) : R j = source t j + applySeq A R j := by
    cases j with
    | zero => simp [R,source]
    | succ j =>
      rw [apply_succ]
      have hsum : ∑ i ∈ Icc 1 j, A i * R (j+1-i) =
          (↑(∑ i ∈ Icc 1 j, F.l i * F.r (j+1-i)):ℝ) * t^(j+1) := by
        rw [Nat.cast_sum, sum_mul]
        refine sum_congr rfl fun i hi => ?_
        have := mem_Icc.mp hi
        simp only [A, R, ite_eq_right (by omega : i ≠ n), ite_eq_right (by omega : j+1-i ≠ n),
          ite_eq_right (by omega : j+1-i ≠ 0), Nat.cast_mul]
        exact scaled_product _ _ _ (by omega)
      rw [hsum, show R 0 = -1 by simp [R]]
      by_cases hj0 : j=0
      · subst j
        simp [source,A,R,show 1 ≠ n by omega,scaled,(binary_first F).1,(binary_first F).2]
        ring
      have hh : source t (j+1) = 0 := by cases j with
        | zero => contradiction
        | succ j => rfl
      rw [hh]
      rcases hj.eq_or_lt with he | he
      · rw [show A (j+1) = 0 by simp [A,he],he, show R n = (F.size:ℝ)*t^n by
          simp [R, show n ≠ 0 by omega],show j = n-1 by omega]
        simp [FeasibleProfile.size]
      · have hh := F.level_step (j+1) (by omega) (by omega)
        rw [Nat.add_sub_cancel] at hh
        simp only [R,A,ite_eq_right he.ne,ite_eq_right (by omega : j+1 ≠ 0),
          ← hh,Nat.cast_add,scaled]
        ring
  have hu := extended_le p.t_pos.le hr hx ha (fun _ => p.sign)
  rw [p.right_late (by omega : k+1 ≤ n), ← p.size_identity,
    show R n = (F.size:ℝ)*t^n by simp [R,show n ≠ 0 by omega]] at hu
  exact_mod_cast le_of_mul_le_mul_right hu (pow_pos p.t_pos n)

end

end TruthMines.NonOverlappingCodes.ClassicalLengths
