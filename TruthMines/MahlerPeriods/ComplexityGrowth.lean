module

public import TruthMines.MahlerPeriods.LinearComplexity
public import TruthMines.MahlerPeriods.Repetitions
public import TruthMines.MahlerPeriods.AutomaticWords

/-!
# Digit complexity of irrational numbers algebraic over curve periods

A linear bound along any subsequence puts the number in an approximation
field. Disjointness then forces it into the algebraic numbers, where
the repetition estimate for periods rules out the original bound.
-/

public section
noncomputable section

namespace TruthMines.MahlerPeriods.Digits

open Core.NumberTheory.Transcendence Filter

variable {b : ℕ} {x : ℝ}

theorem few_at_multiples_of_four {f : ℕ → ℕ} (hf : Monotone f)
    (h : ¬ Tendsto (fun n : ℕ => (f n : ℝ) / n) atTop atTop) :
    ∃ K : ℕ, ∃ᶠ n in atTop, f (4 * n) ≤ K * n := by
  rw [tendsto_atTop, not_forall] at h
  obtain ⟨C, hC⟩ := h
  obtain ⟨D, hD⟩ := exists_nat_gt C
  refine ⟨D * 8, frequently_atTop.mpr fun N => ?_⟩
  obtain ⟨n, hn, hh⟩ := frequently_atTop.mp (not_eventually.mp hC) (4 * (N + 1))
  have hn' : 0 < n := by omega
  have he : (f n : ℝ) < D * (n : ℝ) :=
    (div_lt_iff₀ (by positivity)).mp ((lt_of_not_ge hh).trans hD)
  have he' : f n ≤ D * n := by exact_mod_cast he.le
  refine ⟨n / 4, by omega, ?_⟩
  rw [mul_assoc]
  exact (hf (show 4 * (n / 4) ≤ n by omega)).trans
    (he'.trans (Nat.mul_le_mul_left D (by omega)))

theorem few_blocks_of_not_growth {d : ℕ → ℤ} (hd : (Set.range d).Finite)
    (h : ¬ Tendsto (fun n : ℕ => (words d n : ℝ) / n) atTop atTop) :
    ∃ K : ℕ, ∃ᶠ n in atTop, words d (4 * n) ≤ K * n :=
  few_at_multiples_of_four (fun _ _ hle => words_mono hd hle) h

theorem few_words_of_not_growth (hb : 1 < b)
    (h : ¬ Tendsto (fun n : ℕ => (complexity b x n : ℝ) / n) atTop atTop) :
    ∃ K : ℕ, ∃ᶠ n in atTop, complexity b x (4 * n) ≤ K * n :=
  few_blocks_of_not_growth (finite_digits hb x) h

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
