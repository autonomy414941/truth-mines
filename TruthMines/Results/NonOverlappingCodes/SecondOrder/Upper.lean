/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.SecondOrder.Cut
public import TruthMines.Results.NonOverlappingCodes.SecondOrder.Envelope

/-!
# The upper bound with the logarithmic coefficient

The count of actual words is bounded by an integer profile.
After optimizing the rescaling, no parameter other than the
alphabet size and length appears in the bound.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.SecondOrder

open Finset
noncomputable section

variable {q n : ℕ}

private lemma profile_upper (hq : 2 ≤ q) (hn : 1024 ≤ n) (F : FeasibleProfile q n) :
    (n:ℝ)^2 * F.size / (q:ℝ)^n ≤
      (1-1/q)/Real.exp 1 * (n + alphabetLog q n) + 68 := by
  obtain ⟨k,hl,hk,hpow⟩ := upper_index hq hn
  obtain ⟨t,ht,f,he⟩ := scale_at_cut F hq (h := n/2) (by omega) (by omega)
  let d := (q:ℝ)*t-1
  let c := 1/(q:ℝ)
  let E := (k+10:ℝ)*d + c^k
  have hd : 0 ≤ d := f.positive
  have he0 : 0 ≤ E := by unfold E c; positivity
  have he' : E ≤ (k+10:ℝ)*d + 1/n := add_le_add_right hpow _
  have hu := envelope hn hd hk (by linarith [f.hi] : 0 ≤ 1-1/(q:ℝ))
    (by linarith [f.lo]) hl he0 he'
  have ht' : 0 < t := by
    have := f.positive
    by_contra! hh
    nlinarith [Nat.cast_nonneg (α := ℝ) q]
  rw [div_le_iff₀ (by positivity : 0 < (q:ℝ)^n)]
  refine le_of_mul_le_mul_right ?_ (pow_pos ht' n)
  rw [mul_assoc, mul_assoc _ ((q:ℝ)^n), ← mul_pow, show (q:ℝ)*t = 1+d by unfold d; ring]
  exact (mul_le_mul_of_nonneg_left (cut_bound (by omega) F ht f he k) (sq_nonneg _)).trans hu

/-- An upper bound for the optimum, uniform in the alphabet. -/
theorem upper (hq : 2 ≤ q) (hn : 1024 ≤ n) :
    (n:ℝ)^2 * maxNonOverlappingCard q n / (q:ℝ)^n ≤
      (1-1/q)/Real.exp 1 * (n + alphabetLog q n) + 68 := by
  obtain ⟨C,hC,hmax⟩ := exists_maxNonOverlappingCode q n
  rw [← hmax]
  rcases C.eq_empty_or_nonempty with hem | hne
  · rw [hem, card_empty, Nat.cast_zero, mul_zero, zero_div]
    have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
    have ha : 0 ≤ 1 - 1/(q:ℝ) := sub_nonneg.mpr (one_div_le_one_div_of_le
      (by norm_num : (0:ℝ) < 1) hq' |>.trans (by norm_num))
    have hl : 0 ≤ alphabetLog q n := by
      simpa using log_bounds hq (i := 0) (by simp; omega : q^0 ≤ n)
    positivity
  · obtain ⟨F,hF⟩ := exists_feasibleProfile_ge_card hq (by omega) hC hne
    refine le_trans ?_ (profile_upper hq hn F)
    gcongr

end

end TruthMines.NonOverlappingCodes.SecondOrder
