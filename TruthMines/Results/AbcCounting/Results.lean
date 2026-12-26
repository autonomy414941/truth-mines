module

public import TruthMines.Results.AbcCounting.PowerCount
public import TruthMines.Results.AbcCounting.Powered

/-!
# Sharp exponents for counts of `abc` triples

The uniform short-interval, radical-ratio, signed-triple, and product-radical upper bounds live in
`TruthMines.Core.NumberTheory.AbcCounting.{RatioCount,SignedTriples}` and are imported here for
the two-sided Mazur, Kane, and Bernert–Browning–Lichtman–Teräväinen exponent theorems.
-/

open Filter Real
  TruthMines.Core.NumberTheory
  TruthMines.Core.NumberTheory.ABC.Effective
  TruthMines.Core.NumberTheory.AbcCounting

@[expose] public noncomputable section

namespace TruthMines.Results.AbcCounting

/-- Mazur's counting question in the notation of Kane's Conjecture 2. -/
theorem mazur_count_proof {a b c ε : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1) (hb : 0 < b) (hb' : b ≤ 1)
    (hc : 0 < c) (hc' : c ≤ 1) (hd : 1 < a + b + c) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, X ^ (a + b + c - 1 - ε) < ((mazur a b c X).ncard : ℝ) ∧
      ((mazur a b c X).ncard : ℝ) < X ^ (a + b + c - 1 + ε) :=
  mazur_of_signed signed_count ha ha' hb hb' hc hc' hd he

/-- Mazur's original power parameters and strict height cutoff. -/
theorem powered_count_proof {a b c ε : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hd : 1 < a⁻¹ + b⁻¹ + c⁻¹) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, X ^ (a⁻¹ + b⁻¹ + c⁻¹ - 1 - ε) < ((poweredTriples a b c X).ncard : ℝ) ∧
      ((poweredTriples a b c X).ncard : ℝ) < X ^ (a⁻¹ + b⁻¹ + c⁻¹ - 1 + ε) :=
  powered_of_signed signed_count ha hb hc hd he

/-- For `r > 1`, the exponent is `min(r - 1, 2)`. -/
theorem power_count_proof {r ε : ℝ} (hr : 1 < r) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, X ^ (min r 3 - 1 - ε) < ((box r X).ncard : ℝ) ∧
      ((box r X).ncard : ℝ) < X ^ (min r 3 - 1 + ε) :=
  (box_lower signed_count hr he).and (power_upper hr.le he)

/-- At `r = 1` the number of hits grows faster than any power of `log X`
and slower than every positive power of `X`. -/
theorem abc_hits_proof {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, exp (6.78078 * (√(log X) / log (log X))) < ((box 1 X).ncard : ℝ) ∧
      ((box 1 X).ncard : ℝ) < X ^ ε := by
  have hk : AbcSpectrum.coefficient * 6.78078 ^ 2 < 16 := by
    rw [AbcSpectrum.coefficient, exp_neg, ← div_eq_mul_inv, div_mul_eq_mul_div,
      div_lt_iff₀ (exp_pos _)]
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.89510) 10
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  filter_upwards [hits_lower (by norm_num) hk, power_upper le_rfl he] with X hl hu
  exact ⟨hl, by norm_num at hu; exact hu⟩

end TruthMines.Results.AbcCounting
