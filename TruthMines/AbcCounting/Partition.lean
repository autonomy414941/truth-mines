import TruthMines.AbcCounting.Fractions

/-!
# From bounded clusters to a count in an arbitrary interval

The input concerns a single very short interval. Its length is inversely
proportional to the allowed ratio of radical to denominator, apart from
a small power of the height. The conclusion is uniform in the position
and length of the interval and in the allowed ratio.
-/

open Real Finset TruthMines.Core.NumberTheory ABC.Effective

noncomputable section

namespace AbcCounting

/-- All primitive triples of height at most exp H have defect at most 2H. -/
lemma defect_le {t : RawTriple} (ht : Admissible t) : defect t ≤ 2 * log t.2.2 := by
  have ha := ht.1
  have hb := ht.2.1
  have hc := sum_pos ht
  have hr : rad t ≤ t.2.2 ^ 3 := by
    rw [rad, ABC.radical_eq]
    refine (Nat.radical_le_self_iff.mpr (by positivity)).trans ?_
    have h := ht.2.2.1
    rw [pow_succ, sq]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
  have hl := log_le_log (Nat.cast_pos.mpr (rad_pos t))
    (show (rad t : ℝ) ≤ (t.2.2 : ℝ) ^ 3 by exact_mod_cast hr)
  rw [log_pow] at hl
  unfold defect
  norm_num at hl
  linarith

/-- A logarithmic coordinate measuring the distance to the closer endpoint
when the smaller addend comes first. -/
def position (t : RawTriple) : ℝ := -log (frac t : ℝ)

/-- Uniform boundedness at the scale exp(−Z−εH−k). -/
def BoundedClusters (ε : ℝ) : Prop :=
  ∃ (B : ℕ) (k : ℝ), 0 ≤ k ∧ ∀ (H Z : ℝ), 0 ≤ H → 0 ≤ Z → Z ≤ 2 * H →
    ∀ s : Finset RawTriple,
      (∀ t ∈ s, Admissible t ∧ t.1 ≤ t.2.1 ∧ log t.2.2 ≤ H ∧ defect t ≤ Z) →
      (∀ t ∈ s, ∀ u ∈ s, |position t - position u| ≤ exp (-(Z + ε * H + k)) / 2) →
      #s ≤ B

end AbcCounting
