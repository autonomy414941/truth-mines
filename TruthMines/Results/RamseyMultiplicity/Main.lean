module

public import TruthMines.Results.RamseyMultiplicity.BlueBound
public import TruthMines.Results.RamseyMultiplicity.Limit

/-!
# Uniform upper bounds for the Ramsey multiplicity of cliques

Write cₜ for the limiting minimum proportion of monochromatic t-subsets
in a two-colouring of the complete graph. Theorem `tendsto_minDensity`
identifies this limit with `multiplicity t`. We prove

* `multiplicity_uniform` gives cₜ < 0.776365 · 2 / 2^choose(t,2) for every t ≥ 6.
* `multiplicity_large` gives cₜ < 0.760438372 · 2 / 2^choose(t,2) for every t ≥ 64.

The factor 2 / 2^choose(t,2) is the independent fair-colouring benchmark.
The improvement concerns the uniform bound. Better individual estimates
are known for t = 6, 7, 8.

## Construction and proof

Use Thomason's family with one fewer matching factor than in the usual
general bound. For t = n+1 the label graph is K₄ ⊗ M₄^(⊗(n−1)), with
parity as tensor product. Give each vertex one independent uniform label.
Negative quadratic sign gives one colour. Positive sign, including equal
labels, gives the other. The bias is −2^(−n).

After rooting at the first vertex, the two normalized counts reduce to
`red n` and `blue n` by restriction of quadratic forms. On the red side a
pivot in the radical leaves the bias unchanged and any other admissible
pivot doubles it. On the blue side a pair of pivots doubles the absolute
bias while removing two vertices. Thus a single scalar bias and a sign
suffice even for the restricted forms. Theorem `sampling_identity` counts
both colours exactly for t ≥ 2 and `ratio_colouring` gives the resulting
bound at every finite order. `multiplicity_le_ratio` passes to cₜ.
For t ≥ 6 the largest factor from this sequence occurs at t = 12.
Theorems `ratio_le_peak` and `ratio_peak` certify its exact rational value.

## Comparison

* Jagger, Šťovíček and Thomason, *Multiplicities of subgraphs* (1996).
  The previous general factor 0.835 is reported for t ≥ 7 by Parczyk,
  Pokutta, Spiegel and Szabó in the concluding remarks of
  <https://doi.org/10.1007/s10208-024-09675-6> and for t ≥ 6 by Even-Zohar
  and Feinstein, Section 2.1 of <https://arxiv.org/abs/2612.16697>.
* Even-Zohar and Linial, Section 4 of <https://arxiv.org/abs/1312.1205>,
  describe the quadratic tensor family and the t = 6 instance with five
  factors. The contribution here is a uniform analysis across clique sizes.
-/

@[expose] public section

namespace TruthMines.Results.RamseyMultiplicity

/-- An explicit factor relative to the random benchmark, valid at every order. -/
theorem ratio_colouring (n N : ℕ) (hn : 1 ≤ n) :
    ∃ E : Fin N → Fin N → Bool, (∀ i j, E i j = E j i) ∧
      (2:ℚ)^((n+1).choose 2) * monoCount E (n+1) ≤ 2 * ratio n * N.choose (n+1) := by
  obtain ⟨V, A, F, Q, _, H⟩ := exists_quad n hn
  obtain ⟨E, hE, h⟩ := exists_colouring Q (n+1) N (by omega)
  refine ⟨E, hE, ?_⟩
  have hg : -d n ≠ 0 := neg_ne_zero.mpr (d_pos n).ne'
  rw [H.root_count, H.root_count, H.red_count n hg, H.blue_count n (.inr rfl) hg] at h
  unfold ratio
  linarith

theorem multiplicity_le_ratio (n : ℕ) (hn : 1 ≤ n) :
    multiplicity (n+1) ≤ (ratio n : ℝ) * (2 / 2^((n+1).choose 2)) := by
  have hh (N : ℕ) : (2:ℝ)^((n+1).choose 2) * minimum (n+1) N ≤
      2 * (ratio n : ℝ) * N.choose (n+1) := by
    obtain ⟨E,hs,h⟩ := ratio_colouring n N hn
    have hc : (minimum (n+1) N : ℝ) ≤ monoCount E (n+1) := by
      exact_mod_cast minimum_le (n+1) ⟨E,hs⟩
    exact (mul_le_mul_of_nonneg_left hc (by positivity)).trans (by exact_mod_cast h)
  apply ciSup_le
  intro N
  apply (minDensity_mono (n+1) (le_max_left N (n+1))).trans
  let M := max N (n+1)
  have hc : 0 < (M.choose (n+1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (le_max_right N (n+1))
  unfold minDensity
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ hc (by positivity)).mpr
  linarith [hh M]

/-- Uniform two-colour Ramsey multiplicity bound relative to independent fair edges. -/
theorem multiplicity_uniform_proof (t : ℕ) (ht : 6 ≤ t) :
    multiplicity t < 776365 / 1000000 * (2 / 2^(t.choose 2)) := by
  obtain _|n := t
  · omega
  apply lt_of_le_of_lt (multiplicity_le_ratio n (by omega))
  apply mul_lt_mul_of_pos_right _ (by positivity)
  have h := (Rat.cast_lt (K := ℝ)).mpr (ratio_uniform n (by omega))
  push_cast at h
  exact h

/-- Sharper uniform bound for all cliques of size at least 64. -/
theorem multiplicity_large_proof (t : ℕ) (ht : 64 ≤ t) :
    multiplicity t < 760438372 / 1000000000 * (2 / 2^(t.choose 2)) := by
  obtain _|n := t
  · omega
  apply lt_of_le_of_lt (multiplicity_le_ratio n (by omega))
  apply mul_lt_mul_of_pos_right _ (by positivity)
  have h := (Rat.cast_lt (K := ℝ)).mpr (ratio_large n (by omega))
  push_cast at h
  exact h

end TruthMines.Results.RamseyMultiplicity
