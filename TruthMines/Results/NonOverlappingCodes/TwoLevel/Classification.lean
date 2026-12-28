/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.TwoLevel.Candidates
public import TruthMines.Results.NonOverlappingCodes.TwoLevel.Short

/-!
# Exceptional alphabets for non-overlapping codes

We give a criterion for all pairs in Chee's second open problem. For
lengths at least six and alphabets of size at least the length plus two,
the maximum cardinality itself is the largest of four explicit integers.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.TwoLevel

variable {a b k n q : ℕ}

/-- The two transfer candidates, evaluated by the same recurrence. -/
def trials (n q : ℕ) : ℕ :=
  let a := pivot n q
  let b := q-a
  let m := center n a b
  max (multiWordShiftR a b m n) (multiWordShiftR a b (m+1) n)

/-- A transfer gives an actual code. The partition equation one length
higher evaluates its size without unfolding the convolution. -/
private lemma attained (hn : 3 ≤ n) (ha : 1 ≤ a) (hb : 1 ≤ b) (hk : k ≤ a*b) :
    multiWordShiftR a b k n ≤ maxNonOverlappingCard (a+b) n := by
  let F := multiWordShiftProfile a b k n ha hb hk hn
  obtain ⟨C,hC,hcard⟩ := exists_code_of_feasibleProfile (by omega) F
  have he := (multiWordShiftProfile a b k (n+1) ha hb hk (by omega)).level_step
    n (by omega) (by omega)
  change multiWordShiftL a k n + multiWordShiftR a b k n = F.size at he
  have hl : multiWordShiftL a k n = 0 := by
    obtain ⟨j,rfl⟩ : ∃ j, n = j+3 := ⟨n-3, by omega⟩
    rfl
  rw [hl, zero_add, ← hcard] at he
  exact he.le.trans (card_le_maxNonOverlappingCard hC)

private lemma trials_le (hn : 6 ≤ n) (hq : n+2 ≤ q) :
    trials n q ≤ maxNonOverlappingCard q n := by
  obtain ⟨hl,hu⟩ := pivot_bounds (by omega) hq
  have hfit := trial_fits (by omega : 1 ≤ pivot n q) hu
  have h := center_le (pivot_band hn hq)
  have he : pivot n q + (q-pivot n q) = q := by omega
  have htrial (k : ℕ) (hk : k ≤ pivot n q+1) :
      multiWordShiftR (pivot n q) (q-pivot n q) k n ≤ maxNonOverlappingCard q n := by
    simpa only [he] using attained (n := n) (by omega) (by omega) (by omega) (hk.trans hfit)
  exact max_le (htrial _ (by omega)) (htrial _ (by omega))

/-- The maximum size of a non-overlapping code on a sufficiently large
alphabet is given by two splits and two level-two transfers. -/
theorem exact_size (hn : 6 ≤ n) (hq : n+2 ≤ q) :
    maxNonOverlappingCard q n = max (adjacent n q) (trials n q) := by
  rw [← split_eq (by omega) hq]
  refine le_antisymm ?_
    (max_le (blackburnBound_le_maxNonOverlappingCard (by omega)) (trials_le hn hq))
  have htrial (k : ℕ) (hk : k ≤ pivot n q+1) :
      multiWordShiftR (pivot n q) (q-pivot n q) k n ≤ trials n q :=
    two_candidates (pivot_band hn hq) hk
  by_cases hn' : 11 ≤ n
  · apply maxNonOverlappingCard_le_of_profile_bound (by omega) (by omega)
    intro F ho
    rcases le_or_gt F.size (blackburnBound n q) with h | h
    · exact h.trans (le_max_left _ _)
    obtain ⟨k,hk,hF⟩ := profile_bound hn' hq F ho h
    exact hF.trans ((htrial k hk).trans (le_max_right _ _))
  rcases le_or_gt (maxNonOverlappingCard q n) (blackburnBound n q) with h | h
  · exact h.trans (le_max_left _ _)
  obtain ⟨k,hk,hF⟩ := short_trial hn (by omega) hq h
  exact hF.trans ((htrial k hk).trans (le_max_right _ _))

/-- All exceptional pairs in the sense of Chee (Section IV, second
open problem). The right side uses only the input integers, arithmetic
and two evaluations of a second-order linear recurrence. -/
theorem chee_exceptional_iff (hn : 2 ≤ n) (hq : 2 ≤ q) :
    blackburnBound n q < maxNonOverlappingCard q n ↔
      (5 ≤ n ∧ q ≤ n-2) ∨ (6 ≤ n ∧ n+2 ≤ q ∧ adjacent n q < trials n q) := by
  by_cases hs : 5 ≤ n ∧ q ≤ n-2
  · exact iff_of_true
      (maxNonOverlappingCard_gt_blackburnBound_of_le_sub_two hs.1 hq hs.2) (.inl hs)
  by_cases hn' : 6 ≤ n
  · by_cases hq' : n+2 ≤ q
    · rw [exact_size hn' hq', split_eq hn hq']
      simp [hn', hq', hs]
    have h := maxNonOverlappingCard_eq_blackburnBound_of_plateau hn' (b := 1)
      le_rfl (by omega) (by simp; omega) (by simp; omega)
      (q := q)
    rw [h.2]
    omega
  have ht : blackburnThreshold n ≤ q := by
    interval_cases n <;> norm_num [blackburnThreshold] <;> omega
  rw [exact_blackburn_threshold hn ht]
  omega

end TruthMines.NonOverlappingCodes.TwoLevel
