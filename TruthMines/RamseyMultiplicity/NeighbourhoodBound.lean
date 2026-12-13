module

public import TruthMines.RamseyMultiplicity.Main
public import TruthMines.RamseyMultiplicity.Punctured
public import TruthMines.RamseyMultiplicity.WeightedSampling

/-!
# Ramsey multiplicity from a punctured quadratic neighbourhood

Sample uniformly from the *nonzero* positive vectors of an elliptic
binary quadratic form in dimension 2t. Count a pair red when its label
sum is positive. Both colours are counted with replacement.

The resulting ratio improves the full-space bound at t = 10, 11, 12
and at other sizes. For a uniform bound only t = 11 and 12 need this
construction. The remaining cases use the full-space bounds.
-/

@[expose] public section

namespace TruthMines.RamseyMultiplicity

open Finset

/-- Twice the proportion of nonzero singular vectors. -/
def neighbourhoodMass (k : ℕ) : ℚ := 1 - d k - 2 * (d k * d k)

/-- Ratio to the independent fair-colouring benchmark on t vertices. -/
def neighbourhoodRatio (t k : ℕ) : ℚ :=
  (puncturedRed t (-d k) (d k * d k) + blue t 1 (-d k)) / (2 * neighbourhoodMass k ^ t)

theorem neighbourhoodMass_pos (k : ℕ) (hk : 2 ≤ k) : 0 < neighbourhoodMass k := by
  have h := d_mono hk
  rw [show d 2 = 1/4 by norm_num [d]] at h
  unfold neighbourhoodMass
  nlinarith [d_pos k]

/-- Every elliptic dimension 2k at least four gives a bound for every t ≥ 2. -/
theorem multiplicity_le_neighbourhood (t k : ℕ) (ht : 2 ≤ t) (hk : 2 ≤ k) :
    multiplicity t ≤ (neighbourhoodRatio t k : ℝ) * (2 / 2^(t.choose 2)) := by
  obtain ⟨V, A, F, Q, hcard, H⟩ := exists_quad k (by omega)
  have hg : -d k ≠ 0 := neg_ne_zero.mpr (d_pos k).ne'
  have hu : uniform V 0 = d k * d k := by
    rw [uniform, hcard, Nat.cast_pow, d, ← mul_pow, ← inv_pow]
    norm_num
  have hp := neighbourhoodMass_pos k hk
  let w := fun x => (neighbourhoodMass k)⁻¹ * punctured Q (uniform V) x
  have hw : ∑ x, w x = 1 := by
    unfold w
    rw [← mul_sum, H.punctured_mass, hu, ← sub_eq_add_neg]
    exact inv_mul_cancel₀ hp.ne'
  have hn (x : V) : 0 ≤ w x := by
    refine mul_nonneg (by positivity) ?_
    unfold punctured
    split
    · exact le_rfl
    · rcases Q.sign x with h|h <;> simp [marked, h, uniform]
  apply (multiplicity_le_weighted Q hw hn ht).trans
  apply le_of_eq
  congr 2
  have hb : count Q (-1) t (punctured Q (uniform V)) = blue t 1 (-d k) := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [add_comm 2, punctured_blue_eq, H.blue_count _ (.inl rfl) hg]
  unfold w neighbourhoodRatio
  rw [count_scale, count_scale, H.punctured_red _ hg, hu, hb]
  ring

/-- Use whichever of the two label distributions has the smaller count. -/
def combinedRatio (t : ℕ) : ℚ := min (ratio (t-1)) (neighbourhoodRatio t t)

theorem multiplicity_le_combined (t : ℕ) (ht : 2 ≤ t) :
    multiplicity t ≤ (combinedRatio t : ℝ) * (2 / 2^(t.choose 2)) := by
  unfold combinedRatio
  rcases min_choice (ratio (t-1)) (neighbourhoodRatio t t) with h|h
  · rw [h]
    obtain _|n := t
    · omega
    exact multiplicity_le_ratio n (by omega)
  · rw [h]
    exact multiplicity_le_neighbourhood t t ht ht

theorem combined_peak :
    combinedRatio 12 = neighbourhoodRatio 12 12 ∧
    769 / 1000 < combinedRatio 12 ∧ combinedRatio 12 < 76962364 / 100000000 := by
  decide +kernel

/-- Exact rational comparisons at the two exceptional sizes. -/
theorem peak_comparisons :
    77633798 / 100000000 < ratio 10 ∧
    neighbourhoodRatio 11 11 < 762844554 / 1000000000 ∧
    77636462 / 100000000 < ratio 11 ∧
    769623639 / 1000000000 < neighbourhoodRatio 12 12 := by
  decide +kernel

/-- Only clique sizes eleven and twelve need the punctured construction
to bring the factor below 0.76962364. -/
theorem fullSpace_except_peak (n : ℕ) (hn : 5 ≤ n) (ha : n ≠ 10) (hb : n ≠ 11) :
    ratio n < 769 / 1000 := by
  by_cases h : n < 18
  · have H : ∀ i : Fin 13, i.val + 5 ≠ 10 → i.val + 5 ≠ 11 →
        ratio (i.val + 5) < 769 / 1000 := by decide +kernel
    have hh := H ⟨n-5, by omega⟩
    simpa only [Nat.sub_add_cancel hn] using hh (by simpa only [Nat.sub_add_cancel hn] using ha)
      (by simpa only [Nat.sub_add_cancel hn] using hb)
  · apply ratio_strict (k := 9) (by omega) (by omega) <;> norm_num [d]

/-- The worst combined ratio is attained uniquely at clique size twelve. -/
theorem combined_lt_peak (t : ℕ) (ht : 6 ≤ t) (hne : t ≠ 12) :
    combinedRatio t < combinedRatio 12 := by
  apply lt_trans _ combined_peak.2.1
  by_cases he : t = 11
  · subst t
    decide +kernel
  · exact (min_le_left _ _).trans_lt (fullSpace_except_peak (t-1) (by omega) (by omega) (by omega))

/-- For every t ≥ 6, the limiting minimum proportion of monochromatic
t-sets is less than 0.76962364 times the random benchmark. -/
theorem multiplicity_uniform_neighbourhood (t : ℕ) (ht : 6 ≤ t) :
    multiplicity t < 76962364 / 100000000 * (2 / 2^(t.choose 2)) := by
  have hr : combinedRatio t ≤ combinedRatio 12 := by
    by_cases h : t = 12
    · rw [h]
    · exact (combined_lt_peak t ht h).le
  apply (multiplicity_le_combined t (by omega)).trans_lt
  apply mul_lt_mul_of_pos_right _ (by positivity)
  have hc := (Rat.cast_lt (K := ℝ)).mpr (hr.trans_lt combined_peak.2.2)
  push_cast at hc
  exact hc

end TruthMines.RamseyMultiplicity
