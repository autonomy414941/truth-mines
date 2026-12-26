module

public import TruthMines.Results.CompressionRate.Lower

/-!
# Strict gain on large blocks at small prices

Take any default mask opposite to a missing trace on a prescribed large
domain. Its ordinary rule works for every sample. Reassigning the unused
message at that domain gives an additional success for a prescribed
sample. Averaging over these choices gives a uniform strict gain.
-/

@[expose] public section

namespace TruthMines.Results.CompressionRate

open Finset Real

open CubeJoin
open scoped symmDiff

noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X] {F : Finset (Finset X)}

/-- Discounted number of successful messages for an observation. -/
def score (t : ℝ) (s : Obs F) (D : Finset X → Finset X) : ℝ :=
  ∑ T, if Hit s T (D T) then exp (-t * T.card) else 0

def bonus (c : ℝ) (s : Obs F) : ℝ :=
  if F.vcDim < s.1.card then c else 0

omit [Fintype X] in
theorem bonus_le {c : ℝ} (hc : 0 ≤ c) (s : Obs F) : bonus c s ≤ c := by
  unfold bonus
  split <;> simp [hc]

theorem sum_score (w : Obs F → ℝ) (D : Finset X → Finset X) (t : ℝ) :
    (∑ T, exp (-t * T.card) * load w T (D T)) = ∑ s, w s * score t s D := by
  simp only [load, score, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  simp only [mul_comm]

private def extra (q : Obs F) (T : Finset X) : Finset X :=
  if F.vcDim < q.1.card ∧ T = q.1 then q.2.val else mask F q.1 ∆ T

private theorem score_extra (s q : Obs F) {t : ℝ} (ht : 0 ≤ t) :
    exp (-t * s.1.card) + (if q = s ∧ F.vcDim < s.1.card then exp (-t * s.1.card) else 0)
      ≤ score t s (extra q) := by
  let T := marks s.1 (s.1 ∩ s.2.val) (mask F q.1)
  have hn : ¬(F.vcDim < q.1.card ∧ T = q.1) :=
    fun h => marks_ne s.2.property _ _ h.1 h.2
  have hs : T ⊆ s.1 := inter_subset_left
  have hit : Hit s T (extra q T) := by
    rw [extra, ite_eq_right hn]
    exact ⟨hs, marks_correct _ _ _⟩
  let f := fun U => if Hit s U (extra q U) then exp (-t * U.card) else 0
  have hf (U) : 0 ≤ f U := by unfold f; split <;> positivity
  change _ ≤ ∑ U, f U
  rw [← add_sum_erase _ f (mem_univ T)]
  apply add_le_add
  · rw [show f T = exp (-t * T.card) by simp [f, hit]]
    exact exp_le_exp.2 (mul_le_mul_of_nonpos_left
      (by exact_mod_cast card_le_card hs) (neg_nonpos.2 ht))
  split
  · rename_i h
    obtain ⟨rfl, hq⟩ := h
    have ne : q.1 ≠ T := fun eq => hn ⟨hq, eq.symm⟩
    have hh : Hit q q.1 (extra q q.1) := by simp [Hit, extra, hq]
    apply le_trans _ (single_le_sum (fun U _ => hf U) (mem_erase.2 ⟨ne, mem_univ _⟩))
    simp [f, hh]
  · exact sum_nonneg fun _ _ => hf _

/-- Average the additional success over all possible designated samples. -/
private theorem avg_extra (s : Obs F) {t : ℝ} (ht : 0 ≤ t) :
    ((Fintype.card (Obs F) : ℝ) + if F.vcDim < s.1.card then 1 else 0) *
        exp (-t * s.1.card) ≤ ∑ q : Obs F, score t s (extra q) := by
  apply le_trans _ (sum_le_sum (s := univ) (fun q _ => score_extra s q ht))
  by_cases h : F.vcDim < s.1.card <;> simp [h, sum_add_distrib, add_mul]

/-- At sufficiently small prices, improve by a fixed factor on each
large block without losing on the small ones. -/
private theorem small_price {a c t : ℝ} (ha : (F.vcDim : ℝ) ≤ a) (ht : 0 ≤ t)
    (hgap : exp (c + t * Fintype.card X) * Fintype.card (Obs F) ≤
      (Fintype.card (Obs F) : ℝ) + 1) (s : Obs F) :
    Fintype.card (Obs F) * exp (-t * a + bonus c s) ≤ ∑ q : Obs F, score t s (extra q) := by
  apply le_trans _ (avg_extra s ht)
  unfold bonus
  split
  · have hs : (s.1.card : ℝ) ≤ Fintype.card X := by exact_mod_cast card_le_univ _
    have ha' : 0 ≤ a := (Nat.cast_nonneg _).trans ha
    calc
      _ ≤ Fintype.card (Obs F) * exp (c + t * Fintype.card X + -t * s.1.card) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        exact exp_le_exp.2 (by nlinarith)
      _ ≤ _ := by
        rw [exp_add, ← mul_assoc, mul_comm (Fintype.card (Obs F) : ℝ) (exp _)]
        exact mul_le_mul_of_nonneg_right hgap (exp_pos _).le
  · rename_i h
    rw [add_zero, add_zero]
    have hs : (s.1.card : ℝ) ≤ a :=
      le_trans (by exact_mod_cast le_of_not_gt h) ha
    exact mul_le_mul_of_nonneg_left (exp_le_exp.2
      (mul_le_mul_of_nonpos_left hs (neg_nonpos.2 ht))) (Nat.cast_nonneg _)

omit [DecidableEq X] in
theorem obs_pos (hF : F.Nonempty) : 0 < (Fintype.card (Obs F) : ℝ) := by
  obtain ⟨f, hf⟩ := hF
  exact_mod_cast Fintype.card_pos_iff.2 (show Nonempty (Obs F) from ⟨∅, f, hf⟩)

theorem score_small_price (hF : F.Nonempty) {a c t : ℝ} (ha : (F.vcDim : ℝ) ≤ a)
    (ht : 0 ≤ t) (hgap : exp (c + t * Fintype.card X) * Fintype.card (Obs F) ≤
      (Fintype.card (Obs F) : ℝ) + 1) (w : Obs F → ℝ) (hw : ∀ s, 0 ≤ w s) :
    ∃ D, ∑ s, w s * exp (-t * a + bonus c s) ≤ ∑ s, w s * score t s D := by
  classical
  obtain ⟨D, _, hd⟩ := univ.exists_max_image (fun D => ∑ s, w s * score t s D) univ_nonempty
  refine ⟨D, ?_⟩
  apply le_of_mul_le_mul_left _ (obs_pos hF)
  rw [mul_sum]
  calc
    _ ≤ ∑ s, w s * ∑ q : Obs F, score t s (extra q) := by
      apply sum_le_sum
      intro s _
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (small_price ha ht hgap s) (hw s)
    _ = ∑ q : Obs F, ∑ s, w s * score t s (extra q) := by
      simp only [mul_sum]
      rw [sum_comm]
    _ ≤ ∑ _ : Obs F, ∑ s, w s * score t s D := sum_le_sum fun _ _ => hd _ (mem_univ _)
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_univ]

end

end TruthMines.Results.CompressionRate
