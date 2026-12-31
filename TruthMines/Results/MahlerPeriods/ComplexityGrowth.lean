module

public import TruthMines.Results.MahlerPeriods.LinearComplexity
public import TruthMines.Results.MahlerPeriods.Repetitions
public import TruthMines.Results.MahlerPeriods.AutomaticWords

/-!
# Digit complexity of irrational numbers algebraic over curve periods

A linear bound along any subsequence puts the number in an approximation
field. Disjointness then forces it into the algebraic numbers, where
the repetition estimate for periods rules out the original bound.
-/

public section
noncomputable section

namespace TruthMines.MahlerPeriods.Digits
open TruthMines.Core.Combinatorics.Words (along sampling_of_frequently)

open Core.NumberTheory.Transcendence Filter

export TruthMines.Core.Combinatorics.Words
  (few_at_multiples few_at_multiples_of_four few_blocks_of_not_growth few_words_of_not_growth)

variable {b : ℕ} {x : ℝ}

/-- In every integer base the ratio of block complexity to block
length tends to infinity for every irrational real algebraic over
the field of curve periods. -/
theorem algebraic_complexity_growth (hb : 1 < b) (hx : Irrational x)
    (ha : IsAlgebraic Curves.periodField (x : ℂ)) :
    Tendsto (fun n : ℕ => (complexity b x n : ℝ) / n) atTop atTop := by
  by_contra h
  obtain ⟨K, hK⟩ := few_words_of_not_growth hb h
  obtain ⟨s, hs⟩ := sampling_of_frequently hK
  have hm := algebraic_of_mem (mem_of_few_words hb hs) ha
  exact h (complexity_growth hb hx (Curves.periodField.algebraMap_mem (⟨_, hm⟩ : qbar)))

/-- Irrational automatic numbers are transcendental over the field of
curve periods. Both the digit base and the kernel base are arbitrary. -/
theorem automatic_transcendental {q : ℕ} (hq : 1 < q) (hb : 1 < b) (hx : Irrational x)
    (h : IsAutomatic q (digit b x)) : Transcendental Curves.periodField (x : ℂ) := by
  intro ha
  let K := q * (b ^ (kernel q (digit b x)).ncard) ^ 2
  have ht := algebraic_complexity_growth hb hx ha
  obtain ⟨n, hn, hn'⟩ := ((ht.eventually (eventually_gt_atTop (K : ℝ))).and
    (eventually_gt_atTop 0)).exists
  have hl : (complexity b x n : ℝ) / n ≤ K := by
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast h.linearBound hq hb n hn'
  exact hn.not_ge hl

end TruthMines.MahlerPeriods.Digits
