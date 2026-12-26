module

public import TruthMines.Results.AbcCounting.Parameters
public import TruthMines.Results.AbcSpectrum.Solution

/-!
# Lower bounds for product-radical counts

The strict product-radical set `box r X` (`rad(abc) < c^r` with `c ≤ X`) and its uniform upper
bound `power_upper` live in `TruthMines.Core.NumberTheory.AbcCounting.SignedTriples`. Here we prove
the matching lower bound `box_lower` for `r > 1` from `Moduli.mazur_lower` and the quantitative
subpolynomial lower bound `hits_lower` at `r = 1` from `AbcSpectrum.height_count`.
-/

open Filter Real Finset
  TruthMines.Core.NumberTheory
  TruthMines.Core.NumberTheory.ABC.Effective
  TruthMines.Core.NumberTheory.AbcCounting

@[expose] public noncomputable section

namespace TruthMines.Results.AbcCounting

theorem box_lower {r ε : ℝ} (h : ∀ δ : ℝ, 0 < δ → SignedBound δ)
    (hr : 1 < r) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, X ^ (min r 3 - 1 - ε) < ((box r X).ncard : ℝ) := by
  obtain ⟨s, hs, hs'⟩ := exists_between (max_lt (lt_min hr (by norm_num : (1 : ℝ) < 3))
    (sub_lt_self (min r 3) (half_pos he)))
  have hs₁ := (le_max_left ..).trans_lt hs
  have hs₂ := (le_max_right ..).trans_lt hs
  have hs₃ := hs'.trans_le (min_le_right ..)
  have ha : 0 < s / 3 := by linarith
  have ha' : s / 3 ≤ 1 := by linarith
  have hd : 1 < s / 3 + s / 3 + s / 3 := by linarith
  have hr' : s / 3 + s / 3 + s / 3 < r := by linarith [hs'.trans_le (min_le_left ..)]
  filter_upwards [Moduli.mazur_lower h ha ha' ha ha' ha ha' hd (half_pos he),
    power_gap (show min r 3 - 1 - ε < s / 3 + s / 3 + s / 3 - 1 - ε / 2 by linarith) 6] with X hl hg
  have hu : ((mazur (s / 3) (s / 3) (s / 3) X).ncard : ℝ) ≤ 6 * (box r X).ncard := by
    exact_mod_cast count_image ha.le ha.le ha.le hr'
  exact lt_of_mul_lt_mul_left ((hg.trans hl).trans_le hu) (by norm_num)

/-- Cumulative lower bound at `r = 1` from the height-band construction.
This counts triples, allowing repeated values of `c`. -/
theorem hits_lower {k : ℝ} (hk : 0 < k) (hc : AbcSpectrum.coefficient * k ^ 2 < 16) :
    ∀ᶠ X : ℝ in atTop, exp (k * (√(log X) / log (log X))) < ((box 1 X).ncard : ℝ) := by
  filter_upwards [tendsto_log_atTop.eventually (AbcSpectrum.height_count hk hc),
    eventually_gt_atTop (1 : ℝ), tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with X hw hX hl
  have hX' := zero_lt_one.trans hX
  have hu : 0 ≤ k * (√(log X) / log (log X)) :=
    mul_nonneg hk.le (div_nonneg (sqrt_nonneg _) (Real.log_nonneg hl))
  have hb := hw le_rfl hu (by rw [zero_add])
  apply hb.trans_le
  apply Nat.cast_le.mpr
  apply Set.ncard_le_ncard _ (box_finite _ _)
  rintro t ⟨ha, hb, hs, hg, _, hH, hR⟩
  have ht : Admissible t := ⟨ha, hb, hs, hg⟩
  have hh := Nat.cast_pos (α := ℝ) |>.mpr (sum_pos ht)
  have hp := Nat.cast_pos (α := ℝ) |>.mpr (rad_pos t)
  refine ⟨⟨ht, ?_⟩, (log_le_log_iff hh hX').mp hH⟩
  rw [rpow_one, ← log_lt_log_iff hp hh, rad, ABC.radical_eq]
  rwa [add_zero] at hR

end TruthMines.Results.AbcCounting
