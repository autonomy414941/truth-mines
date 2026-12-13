import TruthMines.AbcCounting.Cluster
import TruthMines.AbcCounting.PowerCount
import TruthMines.AbcCounting.Powered
import TruthMines.Core.NumberTheory.ABC.Main
import TruthMines.Core.NumberTheory.Vojta.Unbounded.LinearForms.Bounds

/-!
# Sharp exponents for counts of abc triples

The arithmetic inputs are the uniform linear forms bound and the ordinary
abc theorem. The counting argument uses
the freedom to select a different unimodular frame at every place.
-/

open Filter Real TruthMines.Core.NumberTheory ABC.Effective
open TruthMines.Core.NumberTheory.Vojta.Unbounded.LinearForms

noncomputable section

namespace AbcCounting

/-- Uniform in the log-height cap H, defect cap Z, and position interval. -/
theorem local_count {ε : ℝ} (he : 0 < ε) : IntervalBound ε :=
  (boundedClusters_of_forms uniformFormsBound he).intervals he

/-- For every positive ratio cap A and every X ≥ 1, the number of ordered
primitive triples with c ≤ X and rad(abc) ≤ A c is at most C(ε) X^ε A. -/
theorem ratio_count {ε : ℝ} (he : 0 < ε) : RatioBound ε := by
  obtain ⟨K,hK⟩ := ABC.abc.variants.lt_constant_mul _ (half_pos he)
  have hk : 0 < 1 + |K| := by positivity
  apply FullBound.ratios
  refine ((local_count (half_pos (half_pos he))).global (half_pos he)).transfer hk ?_ he
  rintro ⟨a,b,c⟩ ht
  have h := hK a b c ht.1 ht.2.1 (sum_pos ht) (Admissible.pairwise ht) ht.2.2.1
  exact h.le.trans (mul_le_mul_of_nonneg_right
    ((le_abs_self K).trans (le_add_of_nonneg_left zero_le_one)) (by positivity))

theorem signed_count (ε : ℝ) (he : 0 < ε) : SignedBound ε :=
  (ratio_count he).signed

/-- Mazur's counting question in the notation of Kane's Conjecture 2. -/
theorem mazur_count {a b c ε : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1) (hb : 0 < b) (hb' : b ≤ 1)
    (hc : 0 < c) (hc' : c ≤ 1) (hd : 1 < a+b+c) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, X ^ (a+b+c-1-ε) < ((mazur a b c X).ncard : ℝ) ∧
      ((mazur a b c X).ncard : ℝ) < X ^ (a+b+c-1+ε) :=
  mazur_of_signed signed_count ha ha' hb hb' hc hc' hd he

/-- Mazur's original power parameters and strict height cutoff. -/
theorem powered_count {a b c ε : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hd : 1 < a⁻¹+b⁻¹+c⁻¹) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, X ^ (a⁻¹+b⁻¹+c⁻¹-1-ε) < ((poweredTriples a b c X).ncard : ℝ) ∧
      ((poweredTriples a b c X).ncard : ℝ) < X ^ (a⁻¹+b⁻¹+c⁻¹-1+ε) :=
  powered_of_signed signed_count ha hb hc hd he

/-- The upper bound for the strict product-radical condition. -/
theorem power_upper {r ε : ℝ} (hr : 1 ≤ r) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ((box r X).ncard : ℝ) < X ^ (min r 3 - 1 + ε) := by
  obtain ⟨C,_,h⟩ := (ratio_count (half_pos he)).box_upper
  filter_upwards [eventually_ge_atTop (1:ℝ),
    power_gap (show min r 3 - 1 + ε/2 < min r 3 - 1 + ε by linarith) C] with X hX hu
  exact (h hr hX).trans_lt hu

/-- For r > 1, the exponent is min(r − 1, 2). -/
theorem power_count {r ε : ℝ} (hr : 1 < r) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, X ^ (min r 3 - 1 - ε) < ((box r X).ncard : ℝ) ∧
      ((box r X).ncard : ℝ) < X ^ (min r 3 - 1 + ε) :=
  (box_lower signed_count hr he).and (power_upper hr.le he)

/-- At r = 1 the number of hits grows faster than any power of log X
and slower than every positive power of X. -/
theorem abc_hits {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, exp (6.78078 * (√(log X) / log (log X))) < ((box 1 X).ncard : ℝ) ∧
      ((box 1 X).ncard : ℝ) < X ^ ε := by
  have hk : AbcSpectrum.coefficient * 6.78078^2 < 16 := by
    rw [AbcSpectrum.coefficient, exp_neg, ← div_eq_mul_inv, div_mul_eq_mul_div,
      div_lt_iff₀ (exp_pos _)]
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.89510) 10
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  filter_upwards [hits_lower (by norm_num) hk, power_upper le_rfl he] with X hl hu
  exact ⟨hl, by norm_num at hu; exact hu⟩

end AbcCounting
