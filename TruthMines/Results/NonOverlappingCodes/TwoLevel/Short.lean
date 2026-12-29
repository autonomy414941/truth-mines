/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.Length10Classifications
public import TruthMines.Results.NonOverlappingCodes.SmallLengthClassifications
public import TruthMines.Results.NonOverlappingCodes.TwoLevel.Root

/-!
# Boundary cases

The tables on lengths seven through ten already give their optima. We
only need to identify the attaining choices of the second coefficient.
For length six, there are two alphabets between the first plateau and
the threshold. The half-horizon bound only has three parameters there.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.TwoLevel

open Finset

private def shortBound (a b x u : ℕ) : ℕ :=
  let y := a*b - x
  let v := a*y + x*b - u
  max (a*b+y) (a*a+x) * (a*v + x*y + u*b) + a*(x*v + u*y) + u*v

private lemma six_DP {q : ℕ} (F : FeasibleProfile q 6) (ho : F.r 1 ≤ F.l 1) :
    F.size ≤ shortBound (F.l 1) (F.r 1) (F.l 2) (F.l 3) := by
  refine (profile_size_le_halfHorizonDP (by decide : 4 ≤ 6) F).trans ?_
  have h2 := F.level_step 2 le_rfl (by decide)
  have h3 := F.level_step 3 (by decide) (by decide)
  rw [sum_Icc_one_one] at h2
  rw [sum_Icc_one_two] at h3
  norm_num at h2 h3
  have he2 : F.l 1*F.r 1 - F.l 2 = F.r 2 := by omega
  have he3 : F.l 1*F.r 2 + F.l 2*F.r 1 - F.l 3 = F.r 3 := by omega
  have h46 : Icc 4 6 = ({4,5,6} : Finset ℕ) := by decide
  have h13 : Icc 1 3 = ({1,2,3} : Finset ℕ) := by decide
  have h23 : Icc 2 3 = ({2,3} : Finset ℕ) := by decide
  have h12 : Icc 1 2 = ({1,2} : Finset ℕ) := by decide
  unfold halfHorizonDP shortBound
  simp only [he2, he3]
  norm_num [h46, h13, h23, h12, halfHorizonBase, halfHorizonWeight_succ _ _ 1, halfHorizonWeight_succ _ _ 0, halfHorizonBranchL,
    halfHorizonBranchR, max_eq_right ho]
  ring_nf
  exact le_rfl

private def sixTest (q M : ℕ) : Bool :=
  (List.range (q/2+1)).all fun b =>
    let a := q-b
    (List.range (a*b+1)).all fun x =>
      (List.range (a*(a*b-x)+x*b+1)).all fun u => decide (shortBound a b x u ≤ M)

private lemma six_upper {q M : ℕ} (hq : 2 ≤ q) (hc : sixTest q M = true) :
    maxNonOverlappingCard q 6 ≤ M := by
  apply maxNonOverlappingCard_le_of_profile_bound hq (by decide)
  intro F ho
  have h1 := F.level1_sum
  have h2 := F.level_step 2 le_rfl (by decide)
  have h3 := F.level_step 3 (by decide) (by decide)
  rw [sum_Icc_one_one] at h2
  rw [sum_Icc_one_two] at h3
  norm_num at h2 h3
  refine (six_DP F ho).trans ?_
  simp only [sixTest, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hc
  specialize hc (F.r 1) (by omega)
  rw [show q-F.r 1 = F.l 1 by omega] at hc
  specialize hc (F.l 2) (by omega)
  rw [show F.l 1*F.r 1-F.l 2 = F.r 2 by omega] at hc
  exact hc (F.l 3) (by omega)

set_option maxHeartbeats 2000000 in
private lemma six8 : maxNonOverlappingCard 8 6 ≤ blackburnBound 6 8 :=
  six_upper (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma six9 : maxNonOverlappingCard 9 6 ≤ 33872 :=
  six_upper (by decide) (by decide +kernel)

/- For the short lengths the exceptional entries above the first
plateau are all attained with second counts from two to six. -/
set_option maxHeartbeats 1500000 in
theorem short_trial {q n : ℕ} (hn : 6 ≤ n) (hn' : n ≤ 10) (hq : n+2 ≤ q)
    (hbetter : blackburnBound n q < maxNonOverlappingCard q n) :
    ∃ k ≤ pivot n q+1, maxNonOverlappingCard q n ≤
      multiWordShiftR (pivot n q) (q-pivot n q) k n := by
  have ht : q < blackburnThreshold n := by
    by_contra! h
    exact hbetter.ne (exact_blackburn_threshold (by omega) h).symm
  interval_cases n
  · norm_num [blackburnThreshold] at ht
    interval_cases q
    · exact (hbetter.not_ge six8).elim
    · exact ⟨2, by decide, six9.trans (by decide)⟩
  · rw [maxNonOverlappingCard_7_eq (by omega)] at hbetter ⊢
    norm_num [blackburnThreshold] at ht
    interval_cases q <;> first
      | exact (hbetter.ne rfl).elim
      | exact ⟨2, by decide, by decide⟩
      | exact ⟨3, by decide, by decide⟩
  · rw [maxNonOverlappingCard_8_eq (by omega)] at hbetter ⊢
    norm_num [blackburnThreshold] at ht
    interval_cases q <;> first
      | exact (hbetter.ne rfl).elim
      | exact ⟨2, by decide, by decide⟩
      | exact ⟨3, by decide, by decide⟩
  · rw [maxNonOverlappingCard_9_eq (by omega)] at hbetter ⊢
    norm_num [blackburnThreshold] at ht
    interval_cases q <;> first
      | exact (hbetter.ne rfl).elim
      | exact ⟨2, by decide, by decide⟩
      | exact ⟨3, by decide, by decide⟩
      | exact ⟨4, by decide, by decide⟩
  · rw [maxNonOverlappingCard_10_eq (by omega)] at hbetter ⊢
    norm_num [blackburnThreshold] at ht
    interval_cases q <;> first
      | exact (hbetter.ne rfl).elim
      | exact ⟨2, by decide, by decide⟩
      | exact ⟨3, by decide, by decide⟩
      | exact ⟨4, by decide, by decide⟩
      | exact ⟨5, by decide, by decide⟩
      | exact ⟨6, by decide, by decide⟩

end TruthMines.NonOverlappingCodes.TwoLevel
