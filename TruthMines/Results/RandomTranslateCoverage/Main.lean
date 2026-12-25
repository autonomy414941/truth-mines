module

public import TruthMines.Results.RandomTranslateCoverage.Simultaneous

/-!
# Sharp coverage by translates of a random set
-/

@[expose] public section

namespace TruthMines.Results.RandomTranslateCoverage

open Filter Real Finset

/-- Count distinct failures jointly across all budgets under independent sampling.
This is the input to `exact_slice`, which conditions on the source size. -/
theorem simultaneous_block_probability : SimultaneousBlockProbability := by
  classical
  obtain ⟨k₀,h₀⟩ := eventually_atTop.mp eventual_window
  refine ⟨k₀, ?_⟩
  intro k hk N _ hN C hc h hr rep hrep
  have w := h₀ k hk N hN C hc hr
  obtain ⟨m,b,r,hm,hs⟩ := w.schedule rfl hrep
  have hone (a : ZMod N) : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hw := hs.regular.and (hs.estimates _ hone)
  have hn := NeZero.pos N
  have hp := hw (distinctFailures k (AdmitsBlocks rep k C)) (by
    intro x hx hh
    obtain ⟨hi,hbad⟩ := (mem_filter.mp hx).2
    obtain ⟨hb,hl,hq⟩ := hs.partition x hi
    apply hbad
    refine ⟨b x,hb,by rwa [hl],hq,?_⟩
    have ht := hh.2 hi hh.1 0 0 le_rfl (by simp [mass, hn.ne'])
    rw [zero_add] at ht
    rw [hl]
    exact ht)
  rw [word_size] at hp
  have hh : 0 < h := w.hp
  apply (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 2*h)).trans
  rw [mul_left_comm]
  exact mul_le_of_le_one_right (by positivity) (w.risk_total (hm.trans w.block_range.2))

/-- Simultaneous sharp coverage up to a growing budget, including sources
below square-root size. All logarithms are natural. -/
theorem sharp_random_translate_coverage_aux :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ N : ℕ, ∀ [NeZero N], k ^ 2 ≤ N →
      ∀ C : ℝ, 1 ≤ C →
      let h := Real.log (Real.log k)
      N * Real.exp (2 * C) * h ^ 20 ≤ (k : ℝ) ^ 2 * Real.log k →
      1 - 1 / h ≤ profileProbability N k C (1 / h) := by
  exact profile_probability_of_block_probability simultaneous_block_probability

end TruthMines.Results.RandomTranslateCoverage
