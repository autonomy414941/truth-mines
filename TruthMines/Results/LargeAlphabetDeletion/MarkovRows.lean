module

public import TruthMines.Results.LargeAlphabetDeletion.Markov

/-!
# The Markov source loses only second order in the swap estimate

Two transition bounds suffice. First the next trace letter has any given
value with probability at most the largest source transition. Then the
shortfall recursion introduces another such factor.
-/

@[expose] public section

namespace TruthMines.Results.LargeAlphabetDeletion

noncomputable section

open TruthMines.Core.InformationTheory.DeletionChannel.Words Finset Real

variable {q n : ℕ} {d : ℝ}

lemma sourceAvg_pick (hq : 0 < q) (hd : 0 < d) (hd' : d < 1)
    (z : State q) (n : ℕ) (a : Fin q) (c : ℝ) (f : Word q → ℝ) (b : Fin q) :
    sourceAvg d z n (fun x => if b = a then c*f x else 0) =
      if b = a then c*sourceAvg d z n f else 0 := by
  split <;> simp only [sourceAvg_mul, sourceAvg_const hq hd hd', *]

lemma first_letter_le (hq : 0 < q) (hd : 0 < d) (hd' : d < 1)
    (a : Fin q) (n : ℕ) (z : State q) :
    sourceAvg d z n (prob d a 0) ≤ peak q d := by
  have hp := peak_pos hq hd hd'
  have hs := sub_pos.mpr hd'
  induction n generalizing z with
  | zero => simpa [prob, hit] using hp.le
  | succ n ih =>
    rw [sourceAvg_succ]
    have step (b : Fin q) :
        sourceAvg d (some b) n (fun x => prob d a 0 (b::x)) ≤
          d*peak q d + if b = a then 1-d else 0 := by
      simp only [prob_first, sourceAvg_add, sourceAvg_mul, sourceAvg_const hq hd hd']
      exact add_le_add_left (mul_le_mul_of_nonneg_left (ih (some b)) hd.le) _
    apply (sum_le_sum (s := univ) (fun b _ => mul_le_mul_of_nonneg_left
      (step b) (sourceK_pos hq hd hd' z b).le)).trans
    simp only [mul_add, sum_add_distrib, ← sum_mul, sourceK_sum hq hd hd', one_mul,
      mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
    linarith only [mul_le_mul_of_nonneg_right (sourceK_le hq hd hd' z a) hs.le]

lemma shortfall_le (hq : 0 < q) (hd : 0 < d) (hd' : d < 1)
    (a : Fin q) (n : ℕ) (z : State q) :
    sourceAvg d z n (shortfall d a) ≤ swapPrice d * peak q d ^ 2 := by
  have hp := peak_pos hq hd hd'
  have ht := swapPrice_pos hd hd'
  have hs := sub_pos.mpr hd'
  induction n generalizing z with
  | zero =>
    simp [shortfall, prob, hit, loss, channel]
    positivity
  | succ n ih =>
    rw [sourceAvg_succ]
    have step (b : Fin q) :
        sourceAvg d (some b) n (fun x => shortfall d a (b::x)) ≤
          d * (swapPrice d * peak q d ^ 2) +
            if b = a then (1-d)*swapPrice d * peak q d else 0 := by
      apply (sourceAvg_mono hq hd hd' (some b) n (shortfall_step hd hd' a b)).trans
      rw [sourceAvg_add, sourceAvg_mul, sourceAvg_pick hq hd hd']
      apply add_le_add (mul_le_mul_of_nonneg_left (ih (some b)) hd.le)
      split
      · exact mul_le_mul_of_nonneg_left (first_letter_le hq hd hd' a n (some b)) (by positivity)
      exact le_refl _
    apply (sum_le_sum (s := univ) (fun b _ => mul_le_mul_of_nonneg_left
      (step b) (sourceK_pos hq hd hd' z b).le)).trans
    simp only [mul_add, sum_add_distrib, ← sum_mul, sourceK_sum hq hd hd', one_mul,
      mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
    linarith only [mul_le_mul_of_nonneg_right (sourceK_le hq hd hd' z a)
      (show 0 ≤ (1-d)*swapPrice d * peak q d by positivity)]

lemma netRow_ge (hq : 0 < q) (hd : 0 < d) (hd' : d < 1) (n : ℕ) (z : State q) :
    n * (noise d - swapPrice d * peak q d ^ 2) ≤ sourceAvg d z n (netRow d) := by
  induction n generalizing z with
  | zero => simp [netRow, row, channel, adjacentPairs]
  | succ n ih =>
    rw [sourceAvg_succ]
    have step (a : Fin q) :
        (↑(n+1 : ℕ) : ℝ) * (noise d - swapPrice d * peak q d ^ 2) ≤
          sourceAvg d (some a) n (fun x => netRow d (a::x)) := by
      apply le_trans _ (sourceAvg_mono hq hd hd' (some a) n (netRow_step (d := d) a))
      have e : sourceAvg d (some a) n (fun x => netRow d x + noise d - shortfall d a x) =
          sourceAvg d (some a) n (netRow d) + noise d - sourceAvg d (some a) n (shortfall d a) := by
        conv_rhs => rw [← sourceAvg_const hq hd hd' (some a) n (noise d)]
        simp only [sourceAvg, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
      rw [e, Nat.cast_add, Nat.cast_one]
      linarith only [ih (some a), shortfall_le hq hd hd' a n (some a)]
    apply le_trans _ (sum_le_sum (s := univ) (fun a _ => mul_le_mul_of_nonneg_left
      (step a) (sourceK_pos hq hd hd' z a).le))
    rw [← sum_mul, sourceK_sum hq hd hd', one_mul]

end

end TruthMines.Results.LargeAlphabetDeletion
