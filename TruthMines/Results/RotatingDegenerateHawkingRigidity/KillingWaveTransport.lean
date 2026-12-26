module

public import TruthMines.Results.RotatingDegenerateHawkingRigidity.CurvatureWave

@[expose] public section

noncomputable section

open Filter Finset intervalIntegral Matrix MeasureTheory Set
open scoped ContDiff Real Topology

namespace TruthMines.Results.RotatingDegenerateHawkingRigidity

/-! ### 14. Two-Sided Quintic Hermite `C²` Radial Carleman Cutoff and 4D Coupled Singular Wave–Transport Unique Continuation -/

/-- Quintic Hermite `C²` step function `0` on `(-∞, 0]`, `10 s³ - 15 s⁴ + 6 s⁵` on `(0, 1)`, and
`1` on `[1, ∞)`. -/
def hermiteStepC2 (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else if 1 ≤ s then 1 else s ^ 3 * (10 - 15 * s + 6 * s ^ 2)

/-- First derivative `30 s² (1 - s)²` (clamped to `0` outside `(0, 1)`) of `hermiteStepC2`. -/
def hermiteStepC2Deriv (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else if 1 ≤ s then 0 else 30 * s ^ 2 * (1 - s) ^ 2

/-- Second derivative `60 s (1 - s) (1 - 2 s)` (clamped to `0` outside `(0, 1)`) of `hermiteStepC2`. -/
def hermiteStepC2Deriv2 (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else if 1 ≤ s then 0 else 60 * s * (1 - s) * (1 - 2 * s)

lemma hermiteStepC2_symm (s : ℝ) : hermiteStepC2 (1 - s) = 1 - hermiteStepC2 s := by
  unfold hermiteStepC2
  by_cases hs0 : s ≤ 0
  · have h1 : ¬ (1 - s ≤ 0) := by linarith
    have h2 : 1 ≤ 1 - s := by linarith
    simp [hs0, h1, h2]
  · by_cases hs1 : 1 ≤ s
    · by_cases h1 : 1 - s ≤ 0
      · simp [hs0, hs1, h1]
      · exfalso; linarith
    · have h1 : ¬ (1 - s ≤ 0) := by linarith
      have h2 : ¬ (1 ≤ 1 - s) := by linarith
      simp only [hs0, hs1, h1, h2, ↓reduceIte]
      ring

lemma hermiteStepC2Deriv_symm (s : ℝ) : hermiteStepC2Deriv (1 - s) = hermiteStepC2Deriv s := by
  unfold hermiteStepC2Deriv
  by_cases hs0 : s ≤ 0
  · by_cases h1 : 1 - s ≤ 0
    · exfalso; linarith
    · have h2 : 1 ≤ 1 - s := by linarith
      simp [hs0, h1, h2]
  · by_cases hs1 : 1 ≤ s
    · by_cases h1 : 1 - s ≤ 0
      · simp [hs0, hs1, h1]
      · exfalso; linarith
    · have h1 : ¬ (1 - s ≤ 0) := by linarith
      have h2 : ¬ (1 ≤ 1 - s) := by linarith
      simp only [hs0, hs1, h1, h2, ↓reduceIte]
      ring

lemma hermiteStepC2_bounds (s : ℝ) :
    0 ≤ hermiteStepC2 s ∧ hermiteStepC2 s ≤ 1 ∧
    |hermiteStepC2Deriv s| ≤ 2 ∧ |hermiteStepC2Deriv2 s| ≤ 16 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold hermiteStepC2
    split_ifs with h0 h1
    · norm_num
    · norm_num
    · have hs_pos : 0 < s := lt_of_not_ge h0
      have hpoly : 0 ≤ 10 - 15 * s + 6 * s ^ 2 := by
        nlinarith [sq_nonneg (s - 5 / 4)]
      exact mul_nonneg (pow_nonneg hs_pos.le 3) hpoly
  · have hsym := hermiteStepC2_symm s
    have hnn : 0 ≤ hermiteStepC2 (1 - s) := by
      unfold hermiteStepC2
      split_ifs with h0 h1
      · norm_num
      · norm_num
      · have hs_pos : 0 < 1 - s := lt_of_not_ge h0
        have hpoly : 0 ≤ 10 - 15 * (1 - s) + 6 * (1 - s) ^ 2 := by
          nlinarith [sq_nonneg ((1 - s) - 5 / 4)]
        exact mul_nonneg (pow_nonneg hs_pos.le 3) hpoly
    linarith
  · unfold hermiteStepC2Deriv
    split_ifs with h0 h1
    · simp
    · simp
    · have hs0 : 0 < s := lt_of_not_ge h0
      have hs1 : s < 1 := lt_of_not_ge h1
      have hnn : 0 ≤ 30 * s ^ 2 * (1 - s) ^ 2 := by positivity
      rw [abs_of_nonneg hnn]
      have ham : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (s - 1 / 2)]
      have hsq : s ^ 2 * (1 - s) ^ 2 ≤ (1 / 4) ^ 2 := by
        have h1' : s ^ 2 * (1 - s) ^ 2 = (s * (1 - s)) ^ 2 := by ring
        rw [h1']
        exact pow_le_pow_left₀ (by positivity) ham 2
      linarith
  · unfold hermiteStepC2Deriv2
    split_ifs with h0 h1
    · simp
    · simp
    · have hs0 : 0 < s := lt_of_not_ge h0
      have hs1 : s < 1 := lt_of_not_ge h1
      have hprod : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (s - 1 / 2)]
      have habs2 : |1 - 2 * s| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      calc |60 * s * (1 - s) * (1 - 2 * s)|
          = (60 * (s * (1 - s))) * |1 - 2 * s| := by
              have hpos : 0 ≤ 60 * s * (1 - s) := by nlinarith
              rw [abs_mul, abs_of_nonneg hpos]; ring
        _ ≤ (60 * (1 / 4)) * 1 :=
              mul_le_mul (by linarith) habs2 (abs_nonneg _) (by norm_num)
        _ ≤ 16 := by norm_num

private lemma tendsto_const_mul_abs_nhdsWithin_zero (C : ℝ) :
    Tendsto (fun t : ℝ => C * |t|) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
  have hc : Continuous (fun t : ℝ => C * |t|) := continuous_const.mul continuous_abs
  have ht := hc.tendsto (0 : ℝ)
  simp only [abs_zero, mul_zero] at ht
  exact ht.mono_left nhdsWithin_le_nhds

lemma hasDerivAt_hermiteStepC2 (s : ℝ) :
    HasDerivAt hermiteStepC2 (hermiteStepC2Deriv s) s := by
  by_cases hs_neg : s < 0
  · have hev : hermiteStepC2 =ᶠ[nhds s] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hs_neg] with z (hz : z < 0)
      unfold hermiteStepC2; simp [le_of_lt hz]
    have hval : hermiteStepC2Deriv s = 0 := by unfold hermiteStepC2Deriv; simp [le_of_lt hs_neg]
    rw [hval]
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
  · by_cases hs_gt1 : 1 < s
    · have hev : hermiteStepC2 =ᶠ[nhds s] fun _ => (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hs_gt1] with z (hz : 1 < z)
        unfold hermiteStepC2
        have hnot0 : ¬ (z ≤ 0) := by linarith
        simp [hnot0, le_of_lt hz]
      have hval : hermiteStepC2Deriv s = 0 := by
        unfold hermiteStepC2Deriv
        have hnot0 : ¬ (s ≤ 0) := by linarith
        simp [hnot0, le_of_lt hs_gt1]
      rw [hval]
      exact (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq hev
    · by_cases hs0 : s = 0
      · subst hs0
        have hval : hermiteStepC2Deriv 0 = 0 := by unfold hermiteStepC2Deriv; simp
        rw [hval, hasDerivAt_iff_tendsto_slope_zero]
        have hquad : ∀ t : ℝ, |hermiteStepC2 t| ≤ 31 * t ^ 2 := by
          intro t
          unfold hermiteStepC2
          split_ifs with h0 h1
          · simp; positivity
          · rw [abs_one]; nlinarith [sq_nonneg (t - 1)]
          · have ht0 : 0 < t := lt_of_not_ge h0
            have ht1 : t < 1 := lt_of_not_ge h1
            have hpoly : |10 - 15 * t + 6 * t ^ 2| ≤ 31 :=
              abs_le.mpr ⟨by nlinarith [sq_nonneg t], by nlinarith [sq_nonneg t]⟩
            calc |t ^ 3 * (10 - 15 * t + 6 * t ^ 2)|
                = t ^ 2 * (t * |10 - 15 * t + 6 * t ^ 2|) := by
                    rw [abs_mul, abs_of_pos (pow_pos ht0 3)]; ring
              _ ≤ t ^ 2 * (1 * 31) := mul_le_mul_of_nonneg_left
                    (mul_le_mul ht1.le hpoly (abs_nonneg _) zero_le_one) (sq_nonneg t)
              _ = 31 * t ^ 2 := by ring
        have h0_val : hermiteStepC2 0 = 0 := by unfold hermiteStepC2; simp
        refine squeeze_zero_norm' ?_ (tendsto_const_mul_abs_nhdsWithin_zero 31)
        filter_upwards [self_mem_nhdsWithin] with t ht
        have ht_ne : t ≠ 0 := ht
        simp only [zero_add, h0_val, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
        calc |t|⁻¹ * |hermiteStepC2 t|
            ≤ |t|⁻¹ * (31 * t ^ 2) :=
                mul_le_mul_of_nonneg_left (hquad t) (inv_nonneg.mpr (abs_nonneg t))
          _ = 31 * |t| := by
                have hsq : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
                rw [hsq]; field_simp [abs_ne_zero.mpr ht_ne]
      · by_cases hs1 : s = 1
        · subst hs1
          have hval : hermiteStepC2Deriv 1 = 0 := by unfold hermiteStepC2Deriv; norm_num
          rw [hval, hasDerivAt_iff_tendsto_slope_zero]
          have hquad1 : ∀ t : ℝ, |hermiteStepC2 (1 + t) - 1| ≤ 31 * t ^ 2 := by
            intro t
            have hsym := hermiteStepC2_symm (-t)
            have h1t : 1 - (-t) = 1 + t := by ring
            rw [h1t] at hsym
            have hdiff : hermiteStepC2 (1 + t) - 1 = - hermiteStepC2 (-t) := by linarith
            rw [hdiff, abs_neg]
            unfold hermiteStepC2
            split_ifs with h0 h1'
            · simp; positivity
            · rw [abs_one]; nlinarith [sq_nonneg (-t - 1)]
            · have ht0 : 0 < -t := lt_of_not_ge h0
              have ht1 : -t < 1 := lt_of_not_ge h1'
              have hpoly : |10 - 15 * (-t) + 6 * (-t) ^ 2| ≤ 31 :=
                abs_le.mpr ⟨by nlinarith [sq_nonneg t], by nlinarith [sq_nonneg t]⟩
              calc |(-t) ^ 3 * (10 - 15 * (-t) + 6 * (-t) ^ 2)|
                  = t ^ 2 * ((-t) * |10 - 15 * (-t) + 6 * (-t) ^ 2|) := by
                      rw [abs_mul, abs_of_pos (pow_pos ht0 3)]; ring
                _ ≤ t ^ 2 * (1 * 31) := mul_le_mul_of_nonneg_left
                      (mul_le_mul ht1.le hpoly (abs_nonneg _) zero_le_one) (sq_nonneg t)
                _ = 31 * t ^ 2 := by ring
          have h1_val : hermiteStepC2 1 = 1 := by unfold hermiteStepC2; norm_num
          refine squeeze_zero_norm' ?_ (tendsto_const_mul_abs_nhdsWithin_zero 31)
          filter_upwards [self_mem_nhdsWithin] with t ht
          have ht_ne : t ≠ 0 := ht
          simp only [h1_val, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
          calc |t|⁻¹ * |hermiteStepC2 (1 + t) - 1|
              ≤ |t|⁻¹ * (31 * t ^ 2) :=
                  mul_le_mul_of_nonneg_left (hquad1 t) (inv_nonneg.mpr (abs_nonneg t))
            _ = 31 * |t| := by
                  have hsq : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
                  rw [hsq]; field_simp [abs_ne_zero.mpr ht_ne]
        · have hs_pos : 0 < s := lt_of_le_of_ne (le_of_not_gt hs_neg) (Ne.symm hs0)
          have hs_lt1 : s < 1 := lt_of_le_of_ne (le_of_not_gt hs_gt1) hs1
          have hev : hermiteStepC2 =ᶠ[nhds s]
              fun z : ℝ => 10 * z ^ 3 - 15 * z ^ 4 + 6 * z ^ 5 := by
            filter_upwards [Ioo_mem_nhds hs_pos hs_lt1] with z hz
            unfold hermiteStepC2
            simp only [not_le.mpr hz.1, not_le.mpr hz.2, ↓reduceIte]; ring
          have hpoly_d : HasDerivAt (fun z : ℝ => 10 * z ^ 3 - 15 * z ^ 4 + 6 * z ^ 5)
              (30 * s ^ 2 * (1 - s) ^ 2) s := by
            have hd3 : HasDerivAt (fun z : ℝ => 10 * z ^ 3) (10 * (3 * s ^ 2)) s := by
              simpa using ((hasDerivAt_id s).pow 3).const_mul 10
            have hd4 : HasDerivAt (fun z : ℝ => 15 * z ^ 4) (15 * (4 * s ^ 3)) s := by
              simpa using ((hasDerivAt_id s).pow 4).const_mul 15
            have hd5 : HasDerivAt (fun z : ℝ => 6 * z ^ 5) (6 * (5 * s ^ 4)) s := by
              simpa using ((hasDerivAt_id s).pow 5).const_mul 6
            convert (hd3.sub hd4).add hd5 using 1; ring
          have hval : hermiteStepC2Deriv s = 30 * s ^ 2 * (1 - s) ^ 2 := by
            unfold hermiteStepC2Deriv
            simp [not_le.mpr hs_pos, not_le.mpr hs_lt1]
          rw [hval]
          exact hpoly_d.congr_of_eventuallyEq hev

lemma hasDerivAt_hermiteStepC2Deriv (s : ℝ) :
    HasDerivAt hermiteStepC2Deriv (hermiteStepC2Deriv2 s) s := by
  by_cases hs_neg : s < 0
  · have hev : hermiteStepC2Deriv =ᶠ[nhds s] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hs_neg] with z (hz : z < 0)
      unfold hermiteStepC2Deriv; simp [le_of_lt hz]
    have hval : hermiteStepC2Deriv2 s = 0 := by unfold hermiteStepC2Deriv2; simp [le_of_lt hs_neg]
    rw [hval]
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
  · by_cases hs_gt1 : 1 < s
    · have hev : hermiteStepC2Deriv =ᶠ[nhds s] fun _ => (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hs_gt1] with z (hz : 1 < z)
        unfold hermiteStepC2Deriv
        have hnot0 : ¬ (z ≤ 0) := by linarith
        simp [hnot0, le_of_lt hz]
      have hval : hermiteStepC2Deriv2 s = 0 := by
        unfold hermiteStepC2Deriv2
        have hnot0 : ¬ (s ≤ 0) := by linarith
        simp [hnot0, le_of_lt hs_gt1]
      rw [hval]
      exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
    · by_cases hs0 : s = 0
      · subst hs0
        have hval : hermiteStepC2Deriv2 0 = 0 := by unfold hermiteStepC2Deriv2; simp
        rw [hval, hasDerivAt_iff_tendsto_slope_zero]
        have hquad : ∀ t : ℝ, |hermiteStepC2Deriv t| ≤ 30 * t ^ 2 := by
          intro t
          unfold hermiteStepC2Deriv
          split_ifs with h0 h1
          · simp; positivity
          · simp; positivity
          · have ht0 : 0 < t := lt_of_not_ge h0
            have ht1 : t < 1 := lt_of_not_ge h1
            rw [abs_of_nonneg (by positivity)]
            have h1s : (1 - t) ^ 2 ≤ 1 := by nlinarith
            nlinarith [sq_nonneg t]
        have h0_val : hermiteStepC2Deriv 0 = 0 := by unfold hermiteStepC2Deriv; simp
        refine squeeze_zero_norm' ?_ (tendsto_const_mul_abs_nhdsWithin_zero 30)
        filter_upwards [self_mem_nhdsWithin] with t ht
        have ht_ne : t ≠ 0 := ht
        simp only [zero_add, h0_val, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
        calc |t|⁻¹ * |hermiteStepC2Deriv t|
            ≤ |t|⁻¹ * (30 * t ^ 2) :=
                mul_le_mul_of_nonneg_left (hquad t) (inv_nonneg.mpr (abs_nonneg t))
          _ = 30 * |t| := by
                have hsq : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
                rw [hsq]; field_simp [abs_ne_zero.mpr ht_ne]
      · by_cases hs1 : s = 1
        · subst hs1
          have hval : hermiteStepC2Deriv2 1 = 0 := by unfold hermiteStepC2Deriv2; norm_num
          rw [hval, hasDerivAt_iff_tendsto_slope_zero]
          have hquad1 : ∀ t : ℝ, |hermiteStepC2Deriv (1 + t)| ≤ 30 * t ^ 2 := by
            intro t
            have hsym := hermiteStepC2Deriv_symm (-t)
            have h1t : 1 - (-t) = 1 + t := by ring
            rw [h1t] at hsym
            rw [hsym]
            unfold hermiteStepC2Deriv
            split_ifs with h0 h1'
            · simp; positivity
            · simp; positivity
            · have ht0 : 0 < -t := lt_of_not_ge h0
              have ht1 : -t < 1 := lt_of_not_ge h1'
              rw [abs_of_nonneg (by positivity)]
              have h1s : (1 - (-t)) ^ 2 ≤ 1 := by nlinarith
              nlinarith [sq_nonneg t]
          have h1_val : hermiteStepC2Deriv 1 = 0 := by unfold hermiteStepC2Deriv; norm_num
          refine squeeze_zero_norm' ?_ (tendsto_const_mul_abs_nhdsWithin_zero 30)
          filter_upwards [self_mem_nhdsWithin] with t ht
          have ht_ne : t ≠ 0 := ht
          simp only [h1_val, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
          calc |t|⁻¹ * |hermiteStepC2Deriv (1 + t)|
              ≤ |t|⁻¹ * (30 * t ^ 2) :=
                  mul_le_mul_of_nonneg_left (hquad1 t) (inv_nonneg.mpr (abs_nonneg t))
            _ = 30 * |t| := by
                  have hsq : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
                  rw [hsq]; field_simp [abs_ne_zero.mpr ht_ne]
        · have hs_pos : 0 < s := lt_of_le_of_ne (le_of_not_gt hs_neg) (Ne.symm hs0)
          have hs_lt1 : s < 1 := lt_of_le_of_ne (le_of_not_gt hs_gt1) hs1
          have hev : hermiteStepC2Deriv =ᶠ[nhds s]
              fun z : ℝ => 30 * z ^ 2 - 60 * z ^ 3 + 30 * z ^ 4 := by
            filter_upwards [Ioo_mem_nhds hs_pos hs_lt1] with z hz
            unfold hermiteStepC2Deriv
            simp only [not_le.mpr hz.1, not_le.mpr hz.2, ↓reduceIte]; ring
          have hpoly_d : HasDerivAt (fun z : ℝ => 30 * z ^ 2 - 60 * z ^ 3 + 30 * z ^ 4)
              (60 * s * (1 - s) * (1 - 2 * s)) s := by
            have hd2 : HasDerivAt (fun z : ℝ => 30 * z ^ 2) (30 * (2 * s ^ 1)) s := by
              simpa using ((hasDerivAt_id s).pow 2).const_mul 30
            have hd3 : HasDerivAt (fun z : ℝ => 60 * z ^ 3) (60 * (3 * s ^ 2)) s := by
              simpa using ((hasDerivAt_id s).pow 3).const_mul 60
            have hd4 : HasDerivAt (fun z : ℝ => 30 * z ^ 4) (30 * (4 * s ^ 3)) s := by
              simpa using ((hasDerivAt_id s).pow 4).const_mul 30
            convert (hd2.sub hd3).add hd4 using 1; ring
          have hval : hermiteStepC2Deriv2 s = 60 * s * (1 - s) * (1 - 2 * s) := by
            unfold hermiteStepC2Deriv2
            simp [not_le.mpr hs_pos, not_le.mpr hs_lt1]
          rw [hval]
          exact hpoly_d.congr_of_eventuallyEq hev

lemma continuous_hermiteStepC2 : Continuous hermiteStepC2 :=
  continuous_iff_continuousAt.mpr fun s => (hasDerivAt_hermiteStepC2 s).continuousAt

lemma continuous_hermiteStepC2Deriv : Continuous hermiteStepC2Deriv :=
  continuous_iff_continuousAt.mpr fun s => (hasDerivAt_hermiteStepC2Deriv s).continuousAt

lemma continuous_hermiteStepC2Deriv2 : Continuous hermiteStepC2Deriv2 := by
  rw [continuous_iff_continuousAt]
  intro s
  by_cases hs_lt0 : s < 0
  · refine (continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℝ)) s).congr ?_
    filter_upwards [Iio_mem_nhds hs_lt0] with z (hz : z < 0)
    unfold hermiteStepC2Deriv2; simp [le_of_lt hz]
  · by_cases hs_gt1 : 1 < s
    · refine (continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℝ)) s).congr ?_
      filter_upwards [Ioi_mem_nhds hs_gt1] with z (hz : 1 < z)
      unfold hermiteStepC2Deriv2
      have hn0 : ¬ (z ≤ 0) := by linarith
      simp [hn0, le_of_lt hz]
    · by_cases hs0 : s = 0
      · subst hs0
        rw [Metric.continuousAt_iff]
        intro ε hε
        refine ⟨min (1 / 2) (ε / 61), lt_min (by norm_num) (by positivity), ?_⟩
        intro z hz
        rw [Real.dist_eq, sub_zero] at hz
        have hval0 : hermiteStepC2Deriv2 0 = 0 := by unfold hermiteStepC2Deriv2; simp
        rw [Real.dist_eq, hval0, sub_zero]
        unfold hermiteStepC2Deriv2
        split_ifs with h0 h1
        · simpa using hε
        · exfalso; have := lt_of_lt_of_le hz (min_le_left _ _); rw [abs_lt] at this; linarith
        · have hz0 : 0 < z := lt_of_not_ge h0
          have hz_half : z < 1 / 2 := by
            have := lt_of_lt_of_le hz (min_le_left _ _); rwa [abs_of_pos hz0] at this
          have hz_eps : z < ε / 61 := by
            have := lt_of_lt_of_le hz (min_le_right _ _); rwa [abs_of_pos hz0] at this
          have h1z : |1 - z| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
          have h12z : |1 - 2 * z| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
          calc |60 * z * (1 - z) * (1 - 2 * z)|
              = 60 * z * (|1 - z| * |1 - 2 * z|) := by
                  rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 60 * z)]; ring
            _ ≤ 60 * z * (1 * 1) := mul_le_mul_of_nonneg_left
                  (mul_le_mul h1z h12z (abs_nonneg _) zero_le_one) (by positivity)
            _ < 61 * (ε / 61) := by nlinarith
            _ = ε := by ring
      · by_cases hs1 : s = 1
        · subst hs1
          rw [Metric.continuousAt_iff]
          intro ε hε
          refine ⟨min (1 / 2) (ε / 61), lt_min (by norm_num) (by positivity), ?_⟩
          intro z hz
          rw [Real.dist_eq] at hz
          have hval1 : hermiteStepC2Deriv2 1 = 0 := by unfold hermiteStepC2Deriv2; norm_num
          rw [Real.dist_eq, hval1, sub_zero]
          unfold hermiteStepC2Deriv2
          split_ifs with h0 h1
          · simpa using hε
          · simpa using hε
          · have hz1 : z < 1 := lt_of_not_ge h1
            have h1z_pos : 0 < 1 - z := by linarith
            have h1z_half : 1 - z < 1 / 2 := by
              have := lt_of_lt_of_le hz (min_le_left _ _); rw [abs_lt] at this; linarith
            have h1z_eps : 1 - z < ε / 61 := by
              have := lt_of_lt_of_le hz (min_le_right _ _); rw [abs_lt] at this; linarith
            have hz_le1 : |z| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
            have h12z : |1 - 2 * z| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
            calc |60 * z * (1 - z) * (1 - 2 * z)|
                = 60 * (1 - z) * (|z| * |1 - 2 * z|) := by
                    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 60),
                        abs_of_pos h1z_pos]; ring
              _ ≤ 60 * (1 - z) * (1 * 1) := mul_le_mul_of_nonneg_left
                    (mul_le_mul hz_le1 h12z (abs_nonneg _) zero_le_one) (by positivity)
              _ < 61 * (ε / 61) := by nlinarith
              _ = ε := by ring
        · have hs_pos : 0 < s := lt_of_le_of_ne (le_of_not_gt hs_lt0) (Ne.symm hs0)
          have hs_lt1 : s < 1 := lt_of_le_of_ne (le_of_not_gt hs_gt1) hs1
          have hpoly_c : ContinuousAt (fun z : ℝ => 60 * z * (1 - z) * (1 - 2 * z)) s :=
            (by fun_prop : Continuous fun z : ℝ => 60 * z * (1 - z) * (1 - 2 * z)).continuousAt
          refine hpoly_c.congr ?_
          filter_upwards [Ioo_mem_nhds hs_pos hs_lt1] with z hz
          unfold hermiteStepC2Deriv2
          simp [not_le.mpr hz.1, not_le.mpr hz.2]

/-- Two-sided `C²` radial Carleman cutoff `χ_{a, t₂, b}(t) = H(t - a) · H((b - t) / (b - t₂))`:
equals `0` (with first derivative `0`) at `t = a` and `t = b`, equals `1` (with `χ' = χ'' = 0`)
on `[a + 1, t₂]`, and restricts all cutoff derivatives to `[a, a + 1] ∪ [t₂, b]`. -/
def twoSidedRadialCutoffC2 (a t₂ b t : ℝ) : ℝ :=
  hermiteStepC2 (t - a) * hermiteStepC2 ((b - t) / (b - t₂))

/-- First derivative `χ'_{a, t₂, b}(t)` of `twoSidedRadialCutoffC2`. -/
def twoSidedRadialCutoffC2Deriv (a t₂ b t : ℝ) : ℝ :=
  hermiteStepC2Deriv (t - a) * hermiteStepC2 ((b - t) / (b - t₂)) -
  (1 / (b - t₂)) * hermiteStepC2 (t - a) * hermiteStepC2Deriv ((b - t) / (b - t₂))

/-- Second derivative `χ''_{a, t₂, b}(t)` of `twoSidedRadialCutoffC2`. -/
def twoSidedRadialCutoffC2Deriv2 (a t₂ b t : ℝ) : ℝ :=
  hermiteStepC2Deriv2 (t - a) * hermiteStepC2 ((b - t) / (b - t₂)) -
  (2 / (b - t₂)) * hermiteStepC2Deriv (t - a) * hermiteStepC2Deriv ((b - t) / (b - t₂)) +
  (1 / (b - t₂) ^ 2) * hermiteStepC2 (t - a) * hermiteStepC2Deriv2 ((b - t) / (b - t₂))

lemma hasDerivAt_twoSidedRadialCutoffC2 {a t₂ b : ℝ} (htb : t₂ < b) (t : ℝ) :
    HasDerivAt (twoSidedRadialCutoffC2 a t₂ b) (twoSidedRadialCutoffC2Deriv a t₂ b t) t := by
  have hden_ne : b - t₂ ≠ 0 := sub_ne_zero.mpr htb.ne'
  have h1 : HasDerivAt (fun z : ℝ => hermiteStepC2 (z - a)) (hermiteStepC2Deriv (t - a)) t := by
    have hs : HasDerivAt (fun z : ℝ => z - a) 1 t := (hasDerivAt_id t).sub_const a
    simpa only [Function.comp_def, mul_one] using (hasDerivAt_hermiteStepC2 (t - a)).comp t hs
  have h2 : HasDerivAt (fun z : ℝ => hermiteStepC2 ((b - z) / (b - t₂)))
      (-(1 / (b - t₂)) * hermiteStepC2Deriv ((b - t) / (b - t₂))) t := by
    have hs : HasDerivAt (fun z : ℝ => (b - z) / (b - t₂)) ((-1) / (b - t₂)) t :=
      (((hasDerivAt_const t b).fun_sub (hasDerivAt_id t)).div_const (b - t₂)).congr_deriv (by ring)
    simpa only [Function.comp_def] using
      ((hasDerivAt_hermiteStepC2 ((b - t) / (b - t₂))).comp t hs).congr_deriv (by ring)
  unfold twoSidedRadialCutoffC2 twoSidedRadialCutoffC2Deriv
  exact (h1.fun_mul h2).congr_deriv (by field_simp [hden_ne]; ring)

lemma hasDerivAt_twoSidedRadialCutoffC2Deriv {a t₂ b : ℝ} (htb : t₂ < b) (t : ℝ) :
    HasDerivAt (twoSidedRadialCutoffC2Deriv a t₂ b) (twoSidedRadialCutoffC2Deriv2 a t₂ b t) t := by
  have hden_ne : b - t₂ ≠ 0 := sub_ne_zero.mpr htb.ne'
  have h1 : HasDerivAt (fun z : ℝ => hermiteStepC2 (z - a)) (hermiteStepC2Deriv (t - a)) t := by
    have hs : HasDerivAt (fun z : ℝ => z - a) 1 t := (hasDerivAt_id t).sub_const a
    simpa only [Function.comp_def, mul_one] using (hasDerivAt_hermiteStepC2 (t - a)).comp t hs
  have h1' : HasDerivAt (fun z : ℝ => hermiteStepC2Deriv (z - a)) (hermiteStepC2Deriv2 (t - a)) t := by
    have hs : HasDerivAt (fun z : ℝ => z - a) 1 t := (hasDerivAt_id t).sub_const a
    simpa only [Function.comp_def, mul_one] using (hasDerivAt_hermiteStepC2Deriv (t - a)).comp t hs
  have h2 : HasDerivAt (fun z : ℝ => hermiteStepC2 ((b - z) / (b - t₂)))
      (-(1 / (b - t₂)) * hermiteStepC2Deriv ((b - t) / (b - t₂))) t := by
    have hs : HasDerivAt (fun z : ℝ => (b - z) / (b - t₂)) ((-1) / (b - t₂)) t :=
      (((hasDerivAt_const t b).fun_sub (hasDerivAt_id t)).div_const (b - t₂)).congr_deriv (by ring)
    simpa only [Function.comp_def] using
      ((hasDerivAt_hermiteStepC2 ((b - t) / (b - t₂))).comp t hs).congr_deriv (by ring)
  have h2' : HasDerivAt (fun z : ℝ => hermiteStepC2Deriv ((b - z) / (b - t₂)))
      (-(1 / (b - t₂)) * hermiteStepC2Deriv2 ((b - t) / (b - t₂))) t := by
    have hs : HasDerivAt (fun z : ℝ => (b - z) / (b - t₂)) ((-1) / (b - t₂)) t :=
      (((hasDerivAt_const t b).fun_sub (hasDerivAt_id t)).div_const (b - t₂)).congr_deriv (by ring)
    simpa only [Function.comp_def] using
      ((hasDerivAt_hermiteStepC2Deriv ((b - t) / (b - t₂))).comp t hs).congr_deriv (by ring)
  unfold twoSidedRadialCutoffC2Deriv twoSidedRadialCutoffC2Deriv2
  have hp1 := h1'.fun_mul h2
  have hp2 := (h1.const_mul (1 / (b - t₂))).fun_mul h2'
  exact (hp1.fun_sub hp2).congr_deriv (by field_simp [hden_ne]; ring)

lemma continuous_twoSidedRadialCutoffC2 (a t₂ b : ℝ) :
    Continuous (twoSidedRadialCutoffC2 a t₂ b) := by
  unfold twoSidedRadialCutoffC2
  exact (continuous_hermiteStepC2.comp (continuous_id.sub continuous_const)).mul
    (continuous_hermiteStepC2.comp ((continuous_const.sub continuous_id).div_const _))

lemma continuous_twoSidedRadialCutoffC2Deriv (a t₂ b : ℝ) :
    Continuous (twoSidedRadialCutoffC2Deriv a t₂ b) := by
  unfold twoSidedRadialCutoffC2Deriv
  exact ((continuous_hermiteStepC2Deriv.comp (continuous_id.sub continuous_const)).mul
    (continuous_hermiteStepC2.comp ((continuous_const.sub continuous_id).div_const _))).sub
    ((continuous_const.mul (continuous_hermiteStepC2.comp (continuous_id.sub continuous_const))).mul
      (continuous_hermiteStepC2Deriv.comp ((continuous_const.sub continuous_id).div_const _)))

lemma continuous_twoSidedRadialCutoffC2Deriv2 (a t₂ b : ℝ) :
    Continuous (twoSidedRadialCutoffC2Deriv2 a t₂ b) := by
  unfold twoSidedRadialCutoffC2Deriv2
  exact (((continuous_hermiteStepC2Deriv2.comp (continuous_id.sub continuous_const)).mul
    (continuous_hermiteStepC2.comp ((continuous_const.sub continuous_id).div_const _))).sub
    ((continuous_const.mul (continuous_hermiteStepC2Deriv.comp (continuous_id.sub continuous_const))).mul
      (continuous_hermiteStepC2Deriv.comp ((continuous_const.sub continuous_id).div_const _)))).add
    ((continuous_const.mul (continuous_hermiteStepC2.comp (continuous_id.sub continuous_const))).mul
      (continuous_hermiteStepC2Deriv2.comp ((continuous_const.sub continuous_id).div_const _)))

lemma twoSidedRadialCutoffC2_properties {a t₂ b : ℝ} (htb : t₂ < b) :
    twoSidedRadialCutoffC2 a t₂ b a = 0 ∧
    twoSidedRadialCutoffC2Deriv a t₂ b a = 0 ∧
    twoSidedRadialCutoffC2 a t₂ b b = 0 ∧
    twoSidedRadialCutoffC2Deriv a t₂ b b = 0 ∧
    (∀ t : ℝ, 0 ≤ twoSidedRadialCutoffC2 a t₂ b t ∧ twoSidedRadialCutoffC2 a t₂ b t ≤ 1) ∧
    (∀ t ∈ Icc (a + 1) t₂,
      twoSidedRadialCutoffC2 a t₂ b t = 1 ∧
      twoSidedRadialCutoffC2Deriv a t₂ b t = 0 ∧
      twoSidedRadialCutoffC2Deriv2 a t₂ b t = 0) ∧
    (∀ t : ℝ,
      |twoSidedRadialCutoffC2Deriv a t₂ b t| ≤ 2 + 2 / (b - t₂) ∧
      |twoSidedRadialCutoffC2Deriv2 a t₂ b t| ≤
        16 + 8 / (b - t₂) + 16 / (b - t₂) ^ 2) := by
  have hden_pos : 0 < b - t₂ := sub_pos.mpr htb
  have hH0 : hermiteStepC2 0 = 0 := by unfold hermiteStepC2; simp
  have hHD0 : hermiteStepC2Deriv 0 = 0 := by unfold hermiteStepC2Deriv; simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold twoSidedRadialCutoffC2; rw [sub_self, hH0, zero_mul]
  · unfold twoSidedRadialCutoffC2Deriv; rw [sub_self, hH0, hHD0]; ring
  · unfold twoSidedRadialCutoffC2; rw [sub_self, zero_div, hH0, mul_zero]
  · unfold twoSidedRadialCutoffC2Deriv; rw [sub_self, zero_div, hH0, hHD0]; ring
  · intro t
    unfold twoSidedRadialCutoffC2
    have hb1 := hermiteStepC2_bounds (t - a)
    have hb2 := hermiteStepC2_bounds ((b - t) / (b - t₂))
    exact ⟨mul_nonneg hb1.1 hb2.1, by nlinarith [hb1.1, hb1.2.1, hb2.1, hb2.2.1]⟩
  · intro t ht
    have hge1_1 : 1 ≤ t - a := by linarith [ht.1]
    have hge1_2 : 1 ≤ (b - t) / (b - t₂) := by
      rw [one_le_div hden_pos]; linarith [ht.2]
    have hn0_1 : ¬ (t - a ≤ 0) := by linarith
    have hn0_2 : ¬ ((b - t) / (b - t₂) ≤ 0) := by linarith
    have hv1 : hermiteStepC2 (t - a) = 1 := by unfold hermiteStepC2; simp [hn0_1, hge1_1]
    have hv2 : hermiteStepC2 ((b - t) / (b - t₂)) = 1 := by
      unfold hermiteStepC2; simp [hn0_2, hge1_2]
    have hd1 : hermiteStepC2Deriv (t - a) = 0 := by unfold hermiteStepC2Deriv; simp [hn0_1, hge1_1]
    have hd2 : hermiteStepC2Deriv ((b - t) / (b - t₂)) = 0 := by
      unfold hermiteStepC2Deriv; simp [hn0_2, hge1_2]
    have hdd1 : hermiteStepC2Deriv2 (t - a) = 0 := by
      unfold hermiteStepC2Deriv2; simp [hn0_1, hge1_1]
    have hdd2 : hermiteStepC2Deriv2 ((b - t) / (b - t₂)) = 0 := by
      unfold hermiteStepC2Deriv2; simp [hn0_2, hge1_2]
    refine ⟨by unfold twoSidedRadialCutoffC2; rw [hv1, hv2]; ring,
            by unfold twoSidedRadialCutoffC2Deriv; rw [hd1, hd2]; ring,
            by unfold twoSidedRadialCutoffC2Deriv2; rw [hdd1, hd1, hd2, hdd2]; ring⟩
  · intro t
    have hb1 := hermiteStepC2_bounds (t - a)
    have hb2 := hermiteStepC2_bounds ((b - t) / (b - t₂))
    have habs_H1 : |hermiteStepC2 (t - a)| ≤ 1 := by
      rw [abs_of_nonneg hb1.1]; exact hb1.2.1
    have habs_H2 : |hermiteStepC2 ((b - t) / (b - t₂))| ≤ 1 := by
      rw [abs_of_nonneg hb2.1]; exact hb2.2.1
    refine ⟨?_, ?_⟩
    · unfold twoSidedRadialCutoffC2Deriv
      calc |hermiteStepC2Deriv (t - a) * hermiteStepC2 ((b - t) / (b - t₂)) -
              (1 / (b - t₂)) * hermiteStepC2 (t - a) * hermiteStepC2Deriv ((b - t) / (b - t₂))|
          ≤ |hermiteStepC2Deriv (t - a) * hermiteStepC2 ((b - t) / (b - t₂))| +
            |(1 / (b - t₂)) * hermiteStepC2 (t - a) * hermiteStepC2Deriv ((b - t) / (b - t₂))| :=
              abs_sub _ _
        _ = |hermiteStepC2Deriv (t - a)| * |hermiteStepC2 ((b - t) / (b - t₂))| +
            (1 / (b - t₂)) * |hermiteStepC2 (t - a)| * |hermiteStepC2Deriv ((b - t) / (b - t₂))| := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hden_pos)]
        _ ≤ 2 * 1 + (1 / (b - t₂)) * 1 * 2 := add_le_add
              (mul_le_mul hb1.2.2.1 habs_H2 (abs_nonneg _) (by norm_num))
              (mul_le_mul (mul_le_mul_of_nonneg_left habs_H1 (by positivity))
                hb2.2.2.1 (abs_nonneg _) (by positivity))
        _ = 2 + 2 / (b - t₂) := by ring
    · unfold twoSidedRadialCutoffC2Deriv2
      have htri : ∀ x y z : ℝ, |x - y + z| ≤ |x| + |y| + |z| := fun x y z =>
        (abs_add_le (x - y) z).trans (add_le_add_left (abs_sub x y) _)
      calc |hermiteStepC2Deriv2 (t - a) * hermiteStepC2 ((b - t) / (b - t₂)) -
              (2 / (b - t₂)) * hermiteStepC2Deriv (t - a) *
                hermiteStepC2Deriv ((b - t) / (b - t₂)) +
              (1 / (b - t₂) ^ 2) * hermiteStepC2 (t - a) *
                hermiteStepC2Deriv2 ((b - t) / (b - t₂))|
          ≤ |hermiteStepC2Deriv2 (t - a)| * |hermiteStepC2 ((b - t) / (b - t₂))| +
            (2 / (b - t₂)) * |hermiteStepC2Deriv (t - a)| *
              |hermiteStepC2Deriv ((b - t) / (b - t₂))| +
            (1 / (b - t₂) ^ 2) * |hermiteStepC2 (t - a)| *
              |hermiteStepC2Deriv2 ((b - t) / (b - t₂))| := by
              refine (htri _ _ _).trans_eq ?_
              rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
                  abs_of_pos (div_pos (by norm_num) hden_pos),
                  abs_of_pos (div_pos (by norm_num) (pow_pos hden_pos 2))]
        _ ≤ 16 * 1 + (2 / (b - t₂)) * 2 * 2 + (1 / (b - t₂) ^ 2) * 1 * 16 := add_le_add
              (add_le_add
                (mul_le_mul hb1.2.2.2 habs_H2 (abs_nonneg _) (by norm_num))
                (mul_le_mul (mul_le_mul_of_nonneg_left hb1.2.2.1 (by positivity))
                  hb2.2.2.1 (abs_nonneg _) (by positivity)))
              (mul_le_mul (mul_le_mul_of_nonneg_left habs_H1 (by positivity))
                hb2.2.2.2 (abs_nonneg _) (by positivity))
        _ = 16 + 8 / (b - t₂) + 16 / (b - t₂) ^ 2 := by ring

/-! ### 15. Pole-Free `S²` Chain-Rule Laplacian, `Vec3` Profile Lifting, and Global `S²` Coupled Unique Continuation -/

/-- Extends an inequality `f y ≤ g y` between continuous functions on `ℝ` from the open meridian
interval `Ioo (-1, 1)` to the closed interval `Icc (-1, 1)` (including both poles `y = ±1`)
by continuity and radial contraction `y' = (1 - η) y`. -/
lemma le_on_Icc_of_le_on_Ioo_continuous {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (h_ioo : ∀ y ∈ Ioo (-1 : ℝ) 1, f y ≤ g y) :
    ∀ y ∈ Icc (-1 : ℝ) 1, f y ≤ g y := by
  intro y hy
  by_contra hlt
  have hgt : 0 < f y - g y := sub_pos.mpr (lt_of_not_ge hlt)
  rcases Metric.continuous_iff.mp (hf.sub hg) y ((f y - g y) / 2) (half_pos hgt) with
    ⟨δ, hδ_pos, hball⟩
  let η : ℝ := min (1 / 2 : ℝ) (δ / 2)
  have hη_pos : 0 < η := lt_min (by norm_num) (half_pos hδ_pos)
  have hη_half : η ≤ 1 / 2 := min_le_left _ _
  have hη_δ : η ≤ δ / 2 := min_le_right _ _
  let y' : ℝ := (1 - η) * y
  have hy'_ioo : y' ∈ Ioo (-1 : ℝ) 1 := by
    dsimp [y']
    exact ⟨by nlinarith [hy.1, hy.2, hη_pos, hη_half],
           by nlinarith [hy.1, hy.2, hη_pos, hη_half]⟩
  have habs_y : |y| ≤ 1 := abs_le.mpr hy
  have hdist : dist y' y < δ := by
    rw [Real.dist_eq, show y' - y = -η * y by dsimp [y']; ring, abs_mul, abs_neg,
        abs_of_pos hη_pos]
    have h1 : η * |y| ≤ η * 1 := mul_le_mul_of_nonneg_left habs_y hη_pos.le
    linarith
  have hd := hball y' hdist
  rw [Real.dist_eq, abs_lt] at hd
  dsimp at hd
  have hioo := h_ioo y' hy'_ioo
  linarith [hd.1]

/-- Smooth `C²` upper radial clamp `clampUpperC2 b t = b + quarticSatC2 (t - b)`:
maps `ℝ → (-∞, b + 1/2]`, equals `t` identically (with derivative `1` and second derivative `0`)
for all `t ≤ b`, and saturates smoothly at `b + 1/2` for `t ≥ b + 1`. -/
def clampUpperC2 (b t : ℝ) : ℝ :=
  b + quarticSatC2 (t - b)

def clampUpperC2Deriv (b t : ℝ) : ℝ :=
  quarticSatC2Deriv (t - b)

def clampUpperC2Deriv2 (b t : ℝ) : ℝ :=
  quarticSatC2Deriv2 (t - b)

lemma hasDerivAt_clampUpperC2 (b t : ℝ) :
    HasDerivAt (clampUpperC2 b) (clampUpperC2Deriv b t) t := by
  unfold clampUpperC2 clampUpperC2Deriv
  have h1 : HasDerivAt (fun z => z - b) 1 t := by
    simpa using (hasDerivAt_id t).sub_const b
  have h2 := (hasDerivAt_quarticSatC2 (t - b)).comp t h1
  simpa [mul_one] using h2.const_add b

lemma hasDerivAt_clampUpperC2Deriv (b t : ℝ) :
    HasDerivAt (clampUpperC2Deriv b) (clampUpperC2Deriv2 b t) t := by
  unfold clampUpperC2Deriv clampUpperC2Deriv2
  have h1 : HasDerivAt (fun z => z - b) 1 t := by
    simpa using (hasDerivAt_id t).sub_const b
  change HasDerivAt (quarticSatC2Deriv ∘ fun z => z - b) (quarticSatC2Deriv2 (t - b)) t
  simpa [mul_one] using (hasDerivAt_quarticSatC2Deriv (t - b)).comp t h1

lemma continuous_clampUpperC2 (b : ℝ) : Continuous (clampUpperC2 b) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_clampUpperC2 b t).continuousAt

lemma continuous_clampUpperC2Deriv (b : ℝ) : Continuous (clampUpperC2Deriv b) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_clampUpperC2Deriv b t).continuousAt

lemma continuous_clampUpperC2Deriv2 (b : ℝ) : Continuous (clampUpperC2Deriv2 b) := by
  unfold clampUpperC2Deriv2
  exact continuous_quarticSatC2Deriv2.comp (continuous_id.sub continuous_const)

lemma clampUpperC2_properties (b : ℝ) :
    (∀ t : ℝ, clampUpperC2 b t ≤ b + 1 / 2) ∧
    (∀ t ≤ b,
      clampUpperC2 b t = t ∧
      clampUpperC2Deriv b t = 1 ∧
      clampUpperC2Deriv2 b t = 0) := by
  refine ⟨fun t => ?_, fun t ht => ?_⟩
  · unfold clampUpperC2
    by_cases hle : t - b ≤ 0
    · unfold quarticSatC2; simp only [hle, ↓reduceIte]; linarith
    · have hu : 0 ≤ t - b := le_of_not_ge hle
      have hb := (quarticSatC2_nonneg_bounds hu).2
      linarith
  · have hle : t - b ≤ 0 := sub_nonpos.mpr ht
    refine ⟨?_, ?_, ?_⟩
    · unfold clampUpperC2 quarticSatC2; simp only [hle, ↓reduceIte]; ring
    · unfold clampUpperC2Deriv quarticSatC2Deriv; simp only [hle, ↓reduceIte]
    · unfold clampUpperC2Deriv2 quarticSatC2Deriv2; simp only [hle, ↓reduceIte]

/-- Clamped latitude `y ↦ max (-1) (min 1 y) ∈ [-1, 1]` and globally `unitSphere2`-valued
extension `sphereChartClamped2 y φ = sphereChart2 (max (-1) (min 1 y)) φ`. -/
def clampLat1 (y : ℝ) : ℝ :=
  max (-1 : ℝ) (min 1 y)

lemma continuous_clampLat1 : Continuous clampLat1 :=
  continuous_const.max (continuous_const.min continuous_id)

lemma clampLat1_mem_Icc (y : ℝ) : clampLat1 y ∈ Icc (-1 : ℝ) 1 := by
  unfold clampLat1
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

lemma clampLat1_eq_of_mem {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) : clampLat1 y = y := by
  unfold clampLat1
  rw [min_eq_right hy.2, max_eq_right hy.1]

def sphereChartClamped2 (y φ : ℝ) : Vec3 :=
  sphereChart2 (clampLat1 y) φ

lemma continuous_sphereChartClamped2 : Continuous (Function.uncurry sphereChartClamped2) :=
  continuous_sphereChart2.comp ((continuous_clampLat1.comp continuous_fst).prodMk continuous_snd)

lemma sphereChartClamped2_mem_unitSphere2 (y φ : ℝ) :
    sphereChartClamped2 y φ ∈ unitSphere2 :=
  sphereChart2_mem_unitSphere2 (clampLat1_mem_Icc y) φ

lemma sphereChartClamped2_eq_of_mem {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) (φ : ℝ) :
    sphereChartClamped2 y φ = sphereChart2 y φ := by
  unfold sphereChartClamped2
  rw [clampLat1_eq_of_mem hy]

/-- Globally continuous unit meridian tangent vector `e_θ(y, φ) = (-y cos φ, -y sin φ, √(1 - y²))`
and smooth unit azimuthal tangent vector `e_φ(φ) = (-sin φ, cos φ, 0)` on `S² ⊂ ℝ³`. -/
def sphereMeridianVec3 (y φ : ℝ) : Vec3 :=
  let yc := clampLat1 y
  mkVec3 (-yc * Real.cos φ) (-yc * Real.sin φ) (Real.sqrt (1 - yc ^ 2))

def sphereAzimuthVec3 (φ : ℝ) : Vec3 :=
  mkVec3 (-Real.sin φ) (Real.cos φ) 0

def sphereChartClampedDphi3 (y φ : ℝ) : Vec3 :=
  Real.sqrt (1 - (clampLat1 y) ^ 2) • sphereAzimuthVec3 φ

def sphereChartClampedDphi2_3 (y φ : ℝ) : Vec3 :=
  let s := Real.sqrt (1 - (clampLat1 y) ^ 2)
  mkVec3 (-s * Real.cos φ) (-s * Real.sin φ) 0

lemma continuous_mkVec3_of_coords {α : Type*} [TopologicalSpace α] {f0 f1 f2 : α → ℝ}
    (h0 : Continuous f0) (h1 : Continuous f1) (h2 : Continuous f2) :
    Continuous (fun a => mkVec3 (f0 a) (f1 a) (f2 a)) := by
  have hrew : (fun a => mkVec3 (f0 a) (f1 a) (f2 a)) =
      fun a => f0 a • basisVec3 0 + f1 a • basisVec3 1 + f2 a • basisVec3 2 := by
    ext a i
    fin_cases i <;> simp [mkVec3, basisVec3]
  rw [hrew]
  exact ((h0.smul continuous_const).add (h1.smul continuous_const)).add (h2.smul continuous_const)

lemma continuous_sphereMeridianVec3 : Continuous (Function.uncurry sphereMeridianVec3) := by
  have cyc : Continuous fun p : ℝ × ℝ => clampLat1 p.1 := continuous_clampLat1.comp continuous_fst
  exact continuous_mkVec3_of_coords
    (cyc.neg.mul (Real.continuous_cos.comp continuous_snd))
    (cyc.neg.mul (Real.continuous_sin.comp continuous_snd))
    (Real.continuous_sqrt.comp (continuous_const.sub (cyc.pow 2)))

lemma continuous_sphereAzimuthVec3 : Continuous sphereAzimuthVec3 :=
  continuous_mkVec3_of_coords
    (Real.continuous_sin.neg) Real.continuous_cos continuous_const

lemma continuous_sphereChartClampedDphi3 :
    Continuous (Function.uncurry sphereChartClampedDphi3) := by
  have cyc : Continuous fun p : ℝ × ℝ => clampLat1 p.1 := continuous_clampLat1.comp continuous_fst
  exact (Real.continuous_sqrt.comp (continuous_const.sub (cyc.pow 2))).smul
    (continuous_sphereAzimuthVec3.comp continuous_snd)

lemma continuous_sphereChartClampedDphi2_3 :
    Continuous (Function.uncurry sphereChartClampedDphi2_3) := by
  have cyc : Continuous fun p : ℝ × ℝ => clampLat1 p.1 := continuous_clampLat1.comp continuous_fst
  have cs : Continuous fun p : ℝ × ℝ => Real.sqrt (1 - (clampLat1 p.1) ^ 2) :=
    Real.continuous_sqrt.comp (continuous_const.sub (cyc.pow 2))
  exact continuous_mkVec3_of_coords
    (cs.neg.mul (Real.continuous_cos.comp continuous_snd))
    (cs.neg.mul (Real.continuous_sin.comp continuous_snd))
    continuous_const

/-- First and second coordinate derivatives of `sphereChart2` on the open meridian belt
`y ∈ Ioo (-1, 1)`. -/
def sphereChartDy3 (y φ : ℝ) : Vec3 :=
  (1 / Real.sqrt (1 - y ^ 2)) •
    mkVec3 (-y * Real.cos φ) (-y * Real.sin φ) (Real.sqrt (1 - y ^ 2))

def sphereChartDphi3 (y φ : ℝ) : Vec3 :=
  Real.sqrt (1 - y ^ 2) • sphereAzimuthVec3 φ

def sphereChartDyy3 (y φ : ℝ) : Vec3 :=
  let s := Real.sqrt (1 - y ^ 2)
  mkVec3 (-(Real.cos φ / s ^ 3)) (-(Real.sin φ / s ^ 3)) 0

def sphereChartDyp3 (y φ : ℝ) : Vec3 :=
  let s := Real.sqrt (1 - y ^ 2)
  mkVec3 ((y / s) * Real.sin φ) (-(y / s) * Real.cos φ) 0

def sphereChartDpp3 (y φ : ℝ) : Vec3 :=
  let s := Real.sqrt (1 - y ^ 2)
  mkVec3 (-s * Real.cos φ) (-s * Real.sin φ) 0

lemma continuousOn_sphereChartDy3 :
    ContinuousOn (Function.uncurry sphereChartDy3) {p : ℝ × ℝ | p.1 ∈ Ioo (-1 : ℝ) 1} := by
  have hs_ne : ∀ p ∈ {p : ℝ × ℝ | p.1 ∈ Ioo (-1 : ℝ) 1}, Real.sqrt (1 - p.1 ^ 2) ≠ 0 :=
    fun p hp => (Real.sqrt_pos.mpr (by nlinarith [hp.1, hp.2])).ne'
  have cs : Continuous fun p : ℝ × ℝ => Real.sqrt (1 - p.1 ^ 2) :=
    Real.continuous_sqrt.comp (continuous_const.sub (continuous_fst.pow 2))
  have cvec : Continuous fun p : ℝ × ℝ =>
      mkVec3 (-p.1 * Real.cos p.2) (-p.1 * Real.sin p.2) (Real.sqrt (1 - p.1 ^ 2)) :=
    continuous_mkVec3_of_coords
      (continuous_fst.neg.mul (Real.continuous_cos.comp continuous_snd))
      (continuous_fst.neg.mul (Real.continuous_sin.comp continuous_snd))
      cs
  exact (continuousOn_const.div cs.continuousOn hs_ne).smul cvec.continuousOn

lemma continuousOn_sphereChartDyy3 :
    ContinuousOn (Function.uncurry sphereChartDyy3) {p : ℝ × ℝ | p.1 ∈ Ioo (-1 : ℝ) 1} := by
  have hs3_ne : ∀ p ∈ {p : ℝ × ℝ | p.1 ∈ Ioo (-1 : ℝ) 1}, (Real.sqrt (1 - p.1 ^ 2)) ^ 3 ≠ 0 :=
    fun p hp => pow_ne_zero 3 (Real.sqrt_pos.mpr (by nlinarith [hp.1, hp.2])).ne'
  have cs3 : Continuous fun p : ℝ × ℝ => (Real.sqrt (1 - p.1 ^ 2)) ^ 3 :=
    (Real.continuous_sqrt.comp (continuous_const.sub (continuous_fst.pow 2))).pow 3
  have hrew : Function.uncurry sphereChartDyy3 = fun p : ℝ × ℝ =>
      (-(Real.cos p.2 / (Real.sqrt (1 - p.1 ^ 2)) ^ 3)) • basisVec3 0 +
      (-(Real.sin p.2 / (Real.sqrt (1 - p.1 ^ 2)) ^ 3)) • basisVec3 1 := by
    ext p i; fin_cases i <;> simp [Function.uncurry, sphereChartDyy3, mkVec3, basisVec3]
  rw [hrew]
  exact (((Real.continuous_cos.comp continuous_snd).continuousOn.div cs3.continuousOn hs3_ne).neg.smul
      continuousOn_const).add
    ((((Real.continuous_sin.comp continuous_snd).continuousOn.div cs3.continuousOn hs3_ne).neg.smul
      continuousOn_const))

lemma continuousOn_sphereChartDyp3 :
    ContinuousOn (Function.uncurry sphereChartDyp3) {p : ℝ × ℝ | p.1 ∈ Ioo (-1 : ℝ) 1} := by
  have hs_ne : ∀ p ∈ {p : ℝ × ℝ | p.1 ∈ Ioo (-1 : ℝ) 1}, Real.sqrt (1 - p.1 ^ 2) ≠ 0 :=
    fun p hp => (Real.sqrt_pos.mpr (by nlinarith [hp.1, hp.2])).ne'
  have cs : Continuous fun p : ℝ × ℝ => Real.sqrt (1 - p.1 ^ 2) :=
    Real.continuous_sqrt.comp (continuous_const.sub (continuous_fst.pow 2))
  have hrew : Function.uncurry sphereChartDyp3 = fun p : ℝ × ℝ =>
      ((p.1 / Real.sqrt (1 - p.1 ^ 2)) * Real.sin p.2) • basisVec3 0 +
      (-(p.1 / Real.sqrt (1 - p.1 ^ 2)) * Real.cos p.2) • basisVec3 1 := by
    ext p i; fin_cases i <;> simp [Function.uncurry, sphereChartDyp3, mkVec3, basisVec3]
  rw [hrew]
  have cq := continuous_fst.continuousOn.div cs.continuousOn hs_ne
  exact ((cq.mul (Real.continuous_sin.comp continuous_snd).continuousOn).smul continuousOn_const).add
    ((cq.neg.mul (Real.continuous_cos.comp continuous_snd).continuousOn).smul continuousOn_const)

lemma hasDerivAt_sphereChart2_y_vec {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) (φ : ℝ) :
    HasDerivAt (fun z => sphereChart2 z φ) (sphereChartDy3 y φ) y :=
  hasDerivAt_vec3_of_coords (hasDerivAt_sphereChart2_y hy φ)

lemma hasDerivAt_sphereChart2_phi_vec (y φ : ℝ) :
    HasDerivAt (fun ψ => sphereChart2 y ψ) (sphereChartDphi3 y φ) φ :=
  hasDerivAt_vec3_of_coords (hasDerivAt_sphereChart2_phi y φ)

lemma hasDerivAt_sphereChartDy3_y {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) (φ : ℝ) :
    HasDerivAt (fun z => sphereChartDy3 z φ) (sphereChartDyy3 y φ) y := by
  apply hasDerivAt_vec3_of_coords
  intro i
  have hy2_pos : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  set s : ℝ := Real.sqrt (1 - y ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hy2_pos
  have hs_sq : s ^ 2 = 1 - y ^ 2 := Real.sq_sqrt hy2_pos.le
  have hpoly : HasDerivAt (fun z : ℝ => 1 - z ^ 2) (-2 * y) y := by
    have hsq : HasDerivAt (fun z : ℝ => z ^ 2) (2 * y) y := by
      convert (hasDerivAt_id' y).fun_mul (hasDerivAt_id' y) using 1
      · ext z; ring
      · ring
    convert (hasDerivAt_const y (1 : ℝ)).sub hsq using 1; ring
  have hsqrt : HasDerivAt (fun z : ℝ => Real.sqrt (1 - z ^ 2)) (-y / s) y := by
    convert hpoly.sqrt hy2_pos.ne' using 1
    dsimp [s]; field_simp [hs_pos.ne']
  have hquot : HasDerivAt (fun z : ℝ => -z / Real.sqrt (1 - z ^ 2)) (-(1 / s ^ 3)) y := by
    have hneg : HasDerivAt (fun z : ℝ => -z) (-1) y := (hasDerivAt_id' y).fun_neg
    have h1 := hneg.fun_div hsqrt hs_pos.ne'
    convert h1 using 1
    change -(1 / s ^ 3) = (-1 * s - -y * (-y / s)) / s ^ 2
    field_simp [hs_pos.ne']
    linear_combination hs_sq
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · have hfn : (fun z => sphereChartDy3 z φ 0) =
        fun z => (-z / Real.sqrt (1 - z ^ 2)) * Real.cos φ := by
      ext z; simp [sphereChartDy3, mkVec3, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]
    rw [hfn]
    convert hquot.mul_const (Real.cos φ) using 1
    simp [sphereChartDyy3, mkVec3, s]; ring
  · have hfn : (fun z => sphereChartDy3 z φ 1) =
        fun z => (-z / Real.sqrt (1 - z ^ 2)) * Real.sin φ := by
      ext z; simp [sphereChartDy3, mkVec3, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]
    rw [hfn]
    convert hquot.mul_const (Real.sin φ) using 1
    simp [sphereChartDyy3, mkVec3, s]; ring
  · have heq : (fun z => sphereChartDy3 z φ 2) =ᶠ[nhds y] fun _ => (1 : ℝ) := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
      have hpos : 0 < Real.sqrt (1 - z ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hz.1, hz.2])
      simp [sphereChartDy3, mkVec3]
      exact inv_mul_cancel₀ hpos.ne'
    simpa [sphereChartDyy3, mkVec3] using (hasDerivAt_const y (1 : ℝ)).congr_of_eventuallyEq heq

lemma hasDerivAt_sphereChartDy3_phi (y φ : ℝ) :
    HasDerivAt (fun ψ => sphereChartDy3 y ψ) (sphereChartDyp3 y φ) φ := by
  apply hasDerivAt_vec3_of_coords
  intro i
  set s : ℝ := Real.sqrt (1 - y ^ 2)
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · have hfn : (fun ψ => sphereChartDy3 y ψ 0) = fun ψ => (-y / s) * Real.cos ψ := by
      ext ψ; simp [sphereChartDy3, mkVec3, s, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]
    rw [hfn]
    convert (Real.hasDerivAt_cos φ).const_mul (-y / s) using 1
    simp [sphereChartDyp3, mkVec3, s]; ring
  · have hfn : (fun ψ => sphereChartDy3 y ψ 1) = fun ψ => (-y / s) * Real.sin ψ := by
      ext ψ; simp [sphereChartDy3, mkVec3, s, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]
    rw [hfn]
    convert (Real.hasDerivAt_sin φ).const_mul (-y / s) using 1
    simp [sphereChartDyp3, mkVec3, s]; ring
  · have hfn : (fun ψ => sphereChartDy3 y ψ 2) = fun _ => (1 / s) * s := by
      ext ψ; simp [sphereChartDy3, mkVec3, s]
    rw [hfn]
    simpa [sphereChartDyp3, mkVec3] using hasDerivAt_const φ ((1 / s) * s)

lemma hasDerivAt_sphereChartDphi3_y {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) (φ : ℝ) :
    HasDerivAt (fun z => sphereChartDphi3 z φ) (sphereChartDyp3 y φ) y := by
  apply hasDerivAt_vec3_of_coords
  intro i
  have hy2_pos : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  set s : ℝ := Real.sqrt (1 - y ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hy2_pos
  have hpoly : HasDerivAt (fun z : ℝ => 1 - z ^ 2) (-2 * y) y := by
    have hsq : HasDerivAt (fun z : ℝ => z ^ 2) (2 * y) y := by
      convert (hasDerivAt_id' y).fun_mul (hasDerivAt_id' y) using 1
      · ext z; ring
      · ring
    convert (hasDerivAt_const y (1 : ℝ)).sub hsq using 1; ring
  have hsqrt : HasDerivAt (fun z : ℝ => Real.sqrt (1 - z ^ 2)) (-y / s) y := by
    convert hpoly.sqrt hy2_pos.ne' using 1
    dsimp [s]; field_simp [hs_pos.ne']
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · have hfn : (fun z => sphereChartDphi3 z φ 0) =
        fun z => Real.sqrt (1 - z ^ 2) * (-Real.sin φ) := by
      ext z; simp [sphereChartDphi3, sphereAzimuthVec3, mkVec3]
    rw [hfn]
    convert hsqrt.mul_const (-Real.sin φ) using 1
    simp [sphereChartDyp3, mkVec3, s]; ring
  · have hfn : (fun z => sphereChartDphi3 z φ 1) =
        fun z => Real.sqrt (1 - z ^ 2) * Real.cos φ := by
      ext z; simp [sphereChartDphi3, sphereAzimuthVec3, mkVec3]
    rw [hfn]
    convert hsqrt.mul_const (Real.cos φ) using 1
    simp [sphereChartDyp3, mkVec3, s]; ring
  · have hfn : (fun z => sphereChartDphi3 z φ 2) = fun _ => (0 : ℝ) := by
      ext z; simp [sphereChartDphi3, sphereAzimuthVec3, mkVec3]
    rw [hfn]
    simpa [sphereChartDyp3, mkVec3] using hasDerivAt_const y (0 : ℝ)

lemma hasDerivAt_sphereChartDphi3_phi (y φ : ℝ) :
    HasDerivAt (fun ψ => sphereChartDphi3 y ψ) (sphereChartDpp3 y φ) φ := by
  apply hasDerivAt_vec3_of_coords
  intro i
  set s : ℝ := Real.sqrt (1 - y ^ 2)
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · have hfn : (fun ψ => sphereChartDphi3 y ψ 0) = fun ψ => -s * Real.sin ψ := by
      ext ψ; simp [sphereChartDphi3, sphereAzimuthVec3, mkVec3, s]
    rw [hfn]
    convert (Real.hasDerivAt_sin φ).const_mul (-s) using 1
    simp [sphereChartDpp3, mkVec3, s]
  · have hfn : (fun ψ => sphereChartDphi3 y ψ 1) = fun ψ => s * Real.cos ψ := by
      ext ψ; simp [sphereChartDphi3, sphereAzimuthVec3, mkVec3, s]
    rw [hfn]
    convert (Real.hasDerivAt_cos φ).const_mul s using 1
    simp [sphereChartDpp3, mkVec3, s]
  · have hfn : (fun ψ => sphereChartDphi3 y ψ 2) = fun _ => (0 : ℝ) := by
      ext ψ; simp [sphereChartDphi3, sphereAzimuthVec3, mkVec3]
    rw [hfn]
    simpa [sphereChartDpp3, mkVec3] using hasDerivAt_const φ (0 : ℝ)

/-- **Exact `S²` Vector Harmonic Identity (`Δ_{S²} q = -2 q`)**:
Everywhere on the open belt `y ∈ (-1, 1)`, the embedding `q(y, φ) = sphereChart2 y φ ∈ S² ⊂ ℝ³`
satisfies `(-2 * y) • ∂_y q + (1 - y²) • ∂_y² q + (1 / (1 - y²)) • ∂_φ² q = (-2 : ℝ) • q`. -/
theorem sphereChart2_harmonic_vec_eq {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) (φ : ℝ) :
    (-2 * y) • sphereChartDy3 y φ + (1 - y ^ 2) • sphereChartDyy3 y φ +
      (1 / (1 - y ^ 2)) • sphereChartDpp3 y φ = (-2 : ℝ) • sphereChart2 y φ := by
  have hy2_pos : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  set s : ℝ := Real.sqrt (1 - y ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hy2_pos
  have hs_sq : s ^ 2 = 1 - y ^ 2 := Real.sq_sqrt hy2_pos.le
  ext i
  fin_cases i
  · simp only [sphereChartDy3, sphereChartDyy3, sphereChartDpp3, sphereChart2, mkVec3]
    change -2 * y * (1 / s * (-y * Real.cos φ)) + (1 - y ^ 2) * -(Real.cos φ / s ^ 3) +
      1 / (1 - y ^ 2) * (-s * Real.cos φ) = -2 * (s * Real.cos φ)
    rw [← hs_sq]
    field_simp [hs_pos.ne']
    linear_combination 2 * Real.cos φ * hs_sq
  · simp only [sphereChartDy3, sphereChartDyy3, sphereChartDpp3, sphereChart2, mkVec3]
    change -2 * y * (1 / s * (-y * Real.sin φ)) + (1 - y ^ 2) * -(Real.sin φ / s ^ 3) +
      1 / (1 - y ^ 2) * (-s * Real.sin φ) = -2 * (s * Real.sin φ)
    rw [← hs_sq]
    field_simp [hs_pos.ne']
    linear_combination 2 * Real.sin φ * hs_sq
  · simp only [sphereChartDy3, sphereChartDyy3, sphereChartDpp3, sphereChart2, mkVec3]
    change -2 * y * (1 / s * s) + (1 - y ^ 2) * 0 + 1 / (1 - y ^ 2) * 0 = -2 * y
    rw [one_div_mul_cancel hs_pos.ne']
    ring

/-! ### 4D Pole-Free Variable-Coefficient Sphere-Phase Coupled Wave–Transport Unique Continuation -/

/-- `C¹` 4D radial transport test profile on `[a, b] × [-1, 1] × [0, 2π] × [0, 2π]` vanishing
at the radial endpoints `t = a` and `t = b`. -/
structure C1TransportProfile4D (a b : ℝ) where
  u : ℝ → ℝ → ℝ → ℝ → ℝ
  ut : ℝ → ℝ → ℝ → ℝ → ℝ
  cont_u : Continuous fun p : ℝ × ℝ × ℝ × ℝ => u p.1 p.2.1 p.2.2.1 p.2.2.2
  cont_ut : Continuous fun p : ℝ × ℝ × ℝ × ℝ => ut p.1 p.2.1 p.2.2.1 p.2.2.2
  deriv_u_t : ∀ t y φ ψ : ℝ, HasDerivAt (fun z => u z y φ ψ) (ut t y φ ψ) t
  bdry_a : ∀ y φ ψ : ℝ, u a y φ ψ = 0
  bdry_b : ∀ y φ ψ : ℝ, u b y φ ψ = 0

/-- Un-cutoff `C¹` 4D radial transport profile on `ℝ × [-1, 1] × [0, 2π] × [0, 2π]`. -/
structure UncutoffTransportProfile4D where
  u : ℝ → ℝ → ℝ → ℝ → ℝ
  ut : ℝ → ℝ → ℝ → ℝ → ℝ
  cont_u : Continuous fun p : ℝ × ℝ × ℝ × ℝ => u p.1 p.2.1 p.2.2.1 p.2.2.2
  cont_ut : Continuous fun p : ℝ × ℝ × ℝ × ℝ => ut p.1 p.2.1 p.2.2.1 p.2.2.2
  deriv_u_t : ∀ t y φ ψ : ℝ, HasDerivAt (fun z => u z y φ ψ) (ut t y φ ψ) t

/-- Un-cutoff pole-free 4D `(t, y, φ, ψ)` `C²` variable-coefficient co-rotating sphere-phase
wave profile on `(-∞, b] × [-1, 1] × [0, 2π] × [0, 2π]`, zero-mean in the co-rotating phase
`ψ ∈ [0, 2π]` across the entire closed `2`-sphere `y ∈ [-1, 1]` (including both poles `y = ±1`). -/
structure UncutoffVarCoeffSpherePhaseWaveProfile4D (b : ℝ) (C : VarCoeffSphereWaveCoeffs b) where
  w : ℝ → ℝ → ℝ → ℝ → ℝ
  wt : ℝ → ℝ → ℝ → ℝ → ℝ
  wtt : ℝ → ℝ → ℝ → ℝ → ℝ
  ws : ℝ → ℝ → ℝ → ℝ → ℝ
  wts : ℝ → ℝ → ℝ → ℝ → ℝ
  wss : ℝ → ℝ → ℝ → ℝ → ℝ
  wy_norm : ℝ → ℝ → ℝ → ℝ → ℝ
  wty_norm : ℝ → ℝ → ℝ → ℝ → ℝ
  wp_norm : ℝ → ℝ → ℝ → ℝ → ℝ
  ang_div : ℝ → ℝ → ℝ → ℝ → ℝ
  wy : ℝ → ℝ → ℝ → ℝ → ℝ
  wty : ℝ → ℝ → ℝ → ℝ → ℝ
  wyy : ℝ → ℝ → ℝ → ℝ → ℝ
  wyp : ℝ → ℝ → ℝ → ℝ → ℝ
  wys : ℝ → ℝ → ℝ → ℝ → ℝ
  wp : ℝ → ℝ → ℝ → ℝ → ℝ
  wtp : ℝ → ℝ → ℝ → ℝ → ℝ
  wpp : ℝ → ℝ → ℝ → ℝ → ℝ
  wps : ℝ → ℝ → ℝ → ℝ → ℝ
  cont_w : Continuous fun p : ℝ × ℝ × ℝ × ℝ => w p.1 p.2.1 p.2.2.1 p.2.2.2
  cont_wt : Continuous fun p : ℝ × ℝ × ℝ × ℝ => wt p.1 p.2.1 p.2.2.1 p.2.2.2
  cont_wtt : Continuous fun p : ℝ × ℝ × ℝ × ℝ => wtt p.1 p.2.1 p.2.2.1 p.2.2.2
  cont_ws : Continuous fun p : ℝ × ℝ × ℝ × ℝ => ws p.1 p.2.1 p.2.2.1 p.2.2.2
  cont_wts : Continuous fun p : ℝ × ℝ × ℝ × ℝ => wts p.1 p.2.1 p.2.2.1 p.2.2.2
  cont_wss : Continuous fun p : ℝ × ℝ × ℝ × ℝ => wss p.1 p.2.1 p.2.2.1 p.2.2.2
  cont_wy_norm : Continuous fun p : ℝ × ℝ × ℝ × ℝ => wy_norm p.1 p.2.1 p.2.2.1 p.2.2.2
  cont_wty_norm : Continuous fun p : ℝ × ℝ × ℝ × ℝ => wty_norm p.1 p.2.1 p.2.2.1 p.2.2.2
  cont_wp_norm : Continuous fun p : ℝ × ℝ × ℝ × ℝ => wp_norm p.1 p.2.1 p.2.2.1 p.2.2.2
  cont_ang_div : Continuous fun p : ℝ × ℝ × ℝ × ℝ => ang_div p.1 p.2.1 p.2.2.1 p.2.2.2
  contOn_wy : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ => wy p.1 p.2.1 p.2.2.1 p.2.2.2)
    {p | p.2.1 ∈ Ioo (-1 : ℝ) 1}
  contOn_wty : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ => wty p.1 p.2.1 p.2.2.1 p.2.2.2)
    {p | p.2.1 ∈ Ioo (-1 : ℝ) 1}
  contOn_wyy : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ => wyy p.1 p.2.1 p.2.2.1 p.2.2.2)
    {p | p.2.1 ∈ Ioo (-1 : ℝ) 1}
  contOn_wyp : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ => wyp p.1 p.2.1 p.2.2.1 p.2.2.2)
    {p | p.2.1 ∈ Ioo (-1 : ℝ) 1}
  contOn_wys : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ => wys p.1 p.2.1 p.2.2.1 p.2.2.2)
    {p | p.2.1 ∈ Ioo (-1 : ℝ) 1}
  contOn_wp : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ => wp p.1 p.2.1 p.2.2.1 p.2.2.2)
    {p | p.2.1 ∈ Ioo (-1 : ℝ) 1}
  contOn_wtp : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ => wtp p.1 p.2.1 p.2.2.1 p.2.2.2)
    {p | p.2.1 ∈ Ioo (-1 : ℝ) 1}
  contOn_wpp : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ => wpp p.1 p.2.1 p.2.2.1 p.2.2.2)
    {p | p.2.1 ∈ Ioo (-1 : ℝ) 1}
  contOn_wps : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ => wps p.1 p.2.1 p.2.2.1 p.2.2.2)
    {p | p.2.1 ∈ Ioo (-1 : ℝ) 1}
  deriv_w_t : ∀ t y φ ψ, HasDerivAt (fun z => w z y φ ψ) (wt t y φ ψ) t
  deriv_wt_t : ∀ t y φ ψ, HasDerivAt (fun z => wt z y φ ψ) (wtt t y φ ψ) t
  deriv_ws_t : ∀ t y φ ψ, HasDerivAt (fun z => ws z y φ ψ) (wts t y φ ψ) t
  deriv_wy_t : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ψ, HasDerivAt (fun z => wy z y φ ψ) (wty t y φ ψ) t
  deriv_wp_t : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ψ, HasDerivAt (fun z => wp z y φ ψ) (wtp t y φ ψ) t
  deriv_w_y : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ψ, HasDerivAt (fun z => w t z φ ψ) (wy t y φ ψ) y
  deriv_wt_y : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ψ, HasDerivAt (fun z => wt t z φ ψ) (wty t y φ ψ) y
  deriv_wy_y : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ψ, HasDerivAt (fun z => wy t z φ ψ) (wyy t y φ ψ) y
  deriv_wp_y : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ψ, HasDerivAt (fun z => wp t z φ ψ) (wyp t y φ ψ) y
  deriv_ws_y : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ψ, HasDerivAt (fun z => ws t z φ ψ) (wys t y φ ψ) y
  deriv_w_p : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ψ, HasDerivAt (fun z => w t y z ψ) (wp t y φ ψ) φ
  deriv_wt_p : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ψ, HasDerivAt (fun z => wt t y z ψ) (wtp t y φ ψ) φ
  deriv_wy_p : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ψ, HasDerivAt (fun z => wy t y z ψ) (wyp t y φ ψ) φ
  deriv_wp_p : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ψ, HasDerivAt (fun z => wp t y z ψ) (wpp t y φ ψ) φ
  deriv_ws_p : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ψ, HasDerivAt (fun z => ws t y z ψ) (wps t y φ ψ) φ
  deriv_w_s : ∀ t y φ ψ, HasDerivAt (fun z => w t y φ z) (ws t y φ ψ) ψ
  deriv_wt_s : ∀ t y φ ψ, HasDerivAt (fun z => wt t y φ z) (wts t y φ ψ) ψ
  deriv_ws_s : ∀ t y φ ψ, HasDerivAt (fun z => ws t y φ z) (wss t y φ ψ) ψ
  deriv_wy_s : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ψ, HasDerivAt (fun z => wy t y φ z) (wys t y φ ψ) ψ
  deriv_wp_s : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ψ, HasDerivAt (fun z => wp t y φ z) (wps t y φ ψ) ψ
  wy_norm_eq : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ψ,
    wy_norm t y φ ψ = Real.sqrt (1 - y ^ 2) * wy t y φ ψ
  wty_norm_eq : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ψ,
    wty_norm t y φ ψ = Real.sqrt (1 - y ^ 2) * wty t y φ ψ
  wp_norm_eq : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ψ,
    wp t y φ ψ = Real.sqrt (1 - y ^ 2) * wp_norm t y φ ψ
  ang_div_eq : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ψ,
    ang_div t y φ ψ =
      (-2 * y * C.ayy t y + (1 - y ^ 2) * C.ayy_y t y) * wy t y φ ψ +
      (1 - y ^ 2) * C.ayy t y * wyy t y φ ψ +
      (-2 * y * C.ayp t y + (1 - y ^ 2) * C.ayp_y t y) * wp t y φ ψ +
      2 * (1 - y ^ 2) * C.ayp t y * wyp t y φ ψ +
      (C.wp t y / (1 - y ^ 2)) * wpp t y φ ψ
  per_p : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ ψ,
    w t y (2 * Real.pi) ψ = w t y 0 ψ ∧
    wt t y (2 * Real.pi) ψ = wt t y 0 ψ ∧
    wy t y (2 * Real.pi) ψ = wy t y 0 ψ ∧
    wp t y (2 * Real.pi) ψ = wp t y 0 ψ ∧
    ws t y (2 * Real.pi) ψ = ws t y 0 ψ
  per_s : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ,
    w t y φ (2 * Real.pi) = w t y φ 0 ∧
    wt t y φ (2 * Real.pi) = wt t y φ 0 ∧
    wy t y φ (2 * Real.pi) = wy t y φ 0 ∧
    wp t y φ (2 * Real.pi) = wp t y φ 0 ∧
    ws t y φ (2 * Real.pi) = ws t y φ 0
  zero_mean_s : ∀ t ≤ b, ∀ y ∈ Icc (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
    (∫ ψ in (0 : ℝ)..(2 * Real.pi), w t y φ ψ) = 0

/-- Physical un-conjugated radial-rotational-meridian derivative
`D_t w = w_t + β_var(t, y) w_ψ + √(1 - y²) c_ty(t, y) wy_norm`. -/
def uncutoffVarWaveDt4D {b : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    (W : UncutoffVarCoeffSpherePhaseWaveProfile4D b C) (t y φ ψ : ℝ) : ℝ :=
  W.wt t y φ ψ + varAxialDrift C t y * W.ws t y φ ψ +
    Real.sqrt (1 - y ^ 2) * C.cty t y * W.wy_norm t y φ ψ

/-- Physical un-conjugated 4D variable-coefficient principal wave operator
`L_var w = w_tt + 2 β_var(t, y) w_tψ + 2 √(1 - y²) c_ty(t, y) wty_norm + ang_div`. -/
def physicalVarSpherePhaseWaveOp4D {b : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    (W : UncutoffVarCoeffSpherePhaseWaveProfile4D b C) (t y φ ψ : ℝ) : ℝ :=
  W.wtt t y φ ψ + 2 * varAxialDrift C t y * W.wts t y φ ψ +
    2 * Real.sqrt (1 - y ^ 2) * C.cty t y * W.wty_norm t y φ ψ +
    W.ang_div t y φ ψ

/-- Pointwise physical 1-jet energy density of a single 4D wave component `W`. -/
def uncutoffVarWaveModeJet4D {b : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    (W : UncutoffVarCoeffSpherePhaseWaveProfile4D b C) (t y φ ψ : ℝ) : ℝ :=
  (W.w t y φ ψ) ^ 2 +
  (uncutoffVarWaveDt4D W t y φ ψ) ^ 2 +
  C.Ω_rot ^ 2 * Real.exp (-2 * t) * (W.ws t y φ ψ) ^ 2 +
  (W.wy_norm t y φ ψ) ^ 2 +
  (W.wp_norm t y φ ψ) ^ 2

/-- Total physical 1-jet energy density for a coupled 4D variable-coefficient wave–transport
system `(W, U)`. -/
def uncutoffVarSystemJetDensity4D {b : ℝ} {C : VarCoeffSphereWaveCoeffs b} {NW NU : ℕ}
    (W : Fin NW → UncutoffVarCoeffSpherePhaseWaveProfile4D b C)
    (U : Fin NU → UncutoffTransportProfile4D) (t y φ ψ : ℝ) : ℝ :=
  (∑ j : Fin NU, ((U j).u t y φ ψ) ^ 2) +
  (∑ i : Fin NW, uncutoffVarWaveModeJet4D (W i) t y φ ψ)
lemma continuous_uncutoffVarWaveDt4D {b : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    (W : UncutoffVarCoeffSpherePhaseWaveProfile4D b C) :
    Continuous fun p : ℝ × ℝ × ℝ × ℝ => uncutoffVarWaveDt4D W p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have c_ty : Continuous fun p : ℝ × ℝ × ℝ × ℝ => (p.1, p.2.1) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have c_y : Continuous fun p : ℝ × ℝ × ℝ × ℝ => p.2.1 := continuous_fst.comp continuous_snd
  have c_s : Continuous fun p : ℝ × ℝ × ℝ × ℝ => Real.sqrt (1 - p.2.1 ^ 2) :=
    Real.continuous_sqrt.comp (continuous_const.sub (c_y.pow 2))
  unfold uncutoffVarWaveDt4D
  exact (W.cont_wt.add (((continuous_varAxialDrift C).comp c_ty).mul W.cont_ws)).add
    ((c_s.mul (C.cont_cty.comp c_ty)).mul W.cont_wy_norm)

lemma continuous_physicalVarSpherePhaseWaveOp4D {b : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    (W : UncutoffVarCoeffSpherePhaseWaveProfile4D b C) :
    Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
      physicalVarSpherePhaseWaveOp4D W p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have c_ty : Continuous fun p : ℝ × ℝ × ℝ × ℝ => (p.1, p.2.1) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have c_y : Continuous fun p : ℝ × ℝ × ℝ × ℝ => p.2.1 := continuous_fst.comp continuous_snd
  have c_s : Continuous fun p : ℝ × ℝ × ℝ × ℝ => Real.sqrt (1 - p.2.1 ^ 2) :=
    Real.continuous_sqrt.comp (continuous_const.sub (c_y.pow 2))
  unfold physicalVarSpherePhaseWaveOp4D
  exact ((W.cont_wtt.add
    ((continuous_const.mul ((continuous_varAxialDrift C).comp c_ty)).mul W.cont_wts)).add
    (((continuous_const.mul c_s).mul (C.cont_cty.comp c_ty)).mul W.cont_wty_norm)).add
    W.cont_ang_div

lemma continuous_uncutoffVarWaveModeJet4D {b : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    (W : UncutoffVarCoeffSpherePhaseWaveProfile4D b C) :
    Continuous fun p : ℝ × ℝ × ℝ × ℝ => uncutoffVarWaveModeJet4D W p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have hexp_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ => Real.exp (-2 * p.1) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_fst)
  unfold uncutoffVarWaveModeJet4D
  exact ((((W.cont_w.pow 2).add ((continuous_uncutoffVarWaveDt4D W).pow 2)).add
    ((continuous_const.mul hexp_c).mul (W.cont_ws.pow 2))).add
    (W.cont_wy_norm.pow 2)).add (W.cont_wp_norm.pow 2)

lemma uncutoffVarWaveModeJet4D_nonneg {b : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    (W : UncutoffVarCoeffSpherePhaseWaveProfile4D b C) (t y φ ψ : ℝ) :
    0 ≤ uncutoffVarWaveModeJet4D W t y φ ψ := by
  unfold uncutoffVarWaveModeJet4D
  positivity

lemma continuous_uncutoffVarSystemJetDensity4D {b : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    {NW NU : ℕ}
    (W : Fin NW → UncutoffVarCoeffSpherePhaseWaveProfile4D b C)
    (U : Fin NU → UncutoffTransportProfile4D) :
    Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
      uncutoffVarSystemJetDensity4D W U p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  unfold uncutoffVarSystemJetDensity4D
  exact (continuous_finsetSum univ fun j _ => (U j).cont_u.pow 2).add
    (continuous_finsetSum univ fun i _ => continuous_uncutoffVarWaveModeJet4D (W i))

lemma uncutoffVarSystemJetDensity4D_nonneg {b : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    {NW NU : ℕ}
    (W : Fin NW → UncutoffVarCoeffSpherePhaseWaveProfile4D b C)
    (U : Fin NU → UncutoffTransportProfile4D) (t y φ ψ : ℝ) :
    0 ≤ uncutoffVarSystemJetDensity4D W U t y φ ψ := by
  unfold uncutoffVarSystemJetDensity4D
  exact add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun i _ => uncutoffVarWaveModeJet4D_nonneg (W i) t y φ ψ)

/-- Constructs a compactly cut-off Carleman-weighted 4D transport profile
`u_cut(t, y, φ, ψ) = e^{-τ ψ_carl(t)} χ_{a, t₂, b}(t) u(t, y, φ, ψ)`. -/
def mkWeightedCutoffTransportProfile4D (U : UncutoffTransportProfile4D)
    (a : ℝ) {t₂ b : ℝ} (htb : t₂ < b) (τ : ℝ) : C1TransportProfile4D a b :=
  let E : ℝ → ℝ := fun t => Real.exp (-τ * carlemanWeightPsi t)
  let χ : ℝ → ℝ := twoSidedRadialCutoffC2 a t₂ b
  let χ' : ℝ → ℝ := twoSidedRadialCutoffC2Deriv a t₂ b
  let q : ℝ → ℝ := carlemanWeightQ
  let A : ℝ → ℝ := fun t => E t * χ t
  let A' : ℝ → ℝ := fun t => E t * (-τ * q t * χ t + χ' t)
  have hE_d : ∀ t : ℝ, HasDerivAt E (E t * (-τ * q t)) t := fun t => by
    have hp := (hasDerivAt_carlemanWeightPsi t).const_mul (-τ)
    simpa [E, q, mul_assoc] using hp.exp
  have hA_d : ∀ t : ℝ, HasDerivAt A (A' t) t := fun t => by
    convert (hE_d t).fun_mul (hasDerivAt_twoSidedRadialCutoffC2 htb t) using 1
    dsimp [A', E, χ, χ', q]; ring
  have hE_c : Continuous E :=
    Real.continuous_exp.comp (continuous_const.mul
      (continuous_iff_continuousAt.mpr fun t => (hasDerivAt_carlemanWeightPsi t).continuousAt))
  have hQ_c : Continuous q :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_carlemanWeightQ t).continuousAt
  have hχ_c := continuous_twoSidedRadialCutoffC2 a t₂ b
  have hχ'_c := continuous_twoSidedRadialCutoffC2Deriv a t₂ b
  have hA_c : Continuous A := hE_c.mul hχ_c
  have hA'_c : Continuous A' := hE_c.mul (((continuous_const.mul hQ_c).mul hχ_c).add hχ'_c)
  have hprops := twoSidedRadialCutoffC2_properties (a := a) htb
  have hAa0 : A a = 0 := by dsimp [A, χ]; rw [hprops.1, mul_zero]
  have hAb0 : A b = 0 := by dsimp [A, χ]; rw [hprops.2.2.1, mul_zero]
  { u := fun t y φ ψ => A t * U.u t y φ ψ
    ut := fun t y φ ψ => A' t * U.u t y φ ψ + A t * U.ut t y φ ψ
    cont_u := (hA_c.comp continuous_fst).mul U.cont_u
    cont_ut := ((hA'_c.comp continuous_fst).mul U.cont_u).add
      ((hA_c.comp continuous_fst).mul U.cont_ut)
    deriv_u_t := fun t y φ ψ => (hA_d t).fun_mul (U.deriv_u_t t y φ ψ)
    bdry_a := fun y φ ψ => by simp [hAa0]
    bdry_b := fun y φ ψ => by simp [hAb0] }

lemma mkWeightedCutoffTransportProfile4D_u (U : UncutoffTransportProfile4D)
    (a : ℝ) {t₂ b : ℝ} (htb : t₂ < b) (τ t y φ ψ : ℝ) :
    (mkWeightedCutoffTransportProfile4D U a htb τ).u t y φ ψ =
      Real.exp (-τ * carlemanWeightPsi t) * twoSidedRadialCutoffC2 a t₂ b t * U.u t y φ ψ := rfl

lemma mkWeightedCutoffTransportProfile4D_conj_eq (U : UncutoffTransportProfile4D)
    (a : ℝ) {t₂ b : ℝ} (htb : t₂ < b) (τ t y φ ψ : ℝ) :
    (mkWeightedCutoffTransportProfile4D U a htb τ).ut t y φ ψ +
      τ * carlemanWeightQ t * (mkWeightedCutoffTransportProfile4D U a htb τ).u t y φ ψ =
    Real.exp (-τ * carlemanWeightPsi t) *
      (twoSidedRadialCutoffC2 a t₂ b t * U.ut t y φ ψ +
       twoSidedRadialCutoffC2Deriv a t₂ b t * U.u t y φ ψ) := by
  dsimp [mkWeightedCutoffTransportProfile4D]; ring

/-- Constructs a compactly cut-off Carleman-weighted 4D variable-coefficient sphere-phase wave
profile `v_cut(t, y, φ, ψ) = e^{-τ ψ_carl(t)} χ_{a, t₂, b}(t) w(t, y, φ, ψ)`. -/
def mkWeightedCutoffVarWaveProfile4D {b : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    (W : UncutoffVarCoeffSpherePhaseWaveProfile4D b C)
    (a : ℝ) {t₂ : ℝ} (htb : t₂ < b) (τ : ℝ) :
    C2VarCoeffSpherePhaseWaveProfile4D a b C :=
  let E : ℝ → ℝ := fun t => Real.exp (-τ * carlemanWeightPsi t)
  let χ : ℝ → ℝ := twoSidedRadialCutoffC2 a t₂ b
  let χ' : ℝ → ℝ := twoSidedRadialCutoffC2Deriv a t₂ b
  let χ'' : ℝ → ℝ := twoSidedRadialCutoffC2Deriv2 a t₂ b
  let q : ℝ → ℝ := carlemanWeightQ
  let qp : ℝ → ℝ := carlemanWeightQp
  let A : ℝ → ℝ := fun t => E t * χ t
  let A' : ℝ → ℝ := fun t => E t * (-τ * q t * χ t + χ' t)
  let A'' : ℝ → ℝ := fun t =>
    E t * ((τ ^ 2 * (q t) ^ 2 - τ * qp t) * χ t - 2 * τ * q t * χ' t + χ'' t)
  have hE_d : ∀ t : ℝ, HasDerivAt E (E t * (-τ * q t)) t := fun t => by
    have hp := (hasDerivAt_carlemanWeightPsi t).const_mul (-τ)
    simpa [E, q, mul_assoc] using hp.exp
  have hA_d : ∀ t : ℝ, HasDerivAt A (A' t) t := fun t => by
    convert (hE_d t).fun_mul (hasDerivAt_twoSidedRadialCutoffC2 htb t) using 1
    dsimp [A', E, χ, χ', q]; ring
  have hA'_d : ∀ t : ℝ, HasDerivAt A' (A'' t) t := fun t => by
    have hinner : HasDerivAt (fun z => -τ * q z * χ z + χ' z)
        ((-τ * qp t * χ t + (-τ * q t) * χ' t) + χ'' t) t :=
      (((hasDerivAt_carlemanWeightQ t).const_mul (-τ)).fun_mul
        (hasDerivAt_twoSidedRadialCutoffC2 htb t)).fun_add
        (hasDerivAt_twoSidedRadialCutoffC2Deriv htb t)
    convert (hE_d t).fun_mul hinner using 1
    dsimp [A'', E, χ, χ', χ'', q, qp]; ring
  have hE_c : Continuous E :=
    Real.continuous_exp.comp (continuous_const.mul
      (continuous_iff_continuousAt.mpr fun t => (hasDerivAt_carlemanWeightPsi t).continuousAt))
  have hQ_c : Continuous q :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_carlemanWeightQ t).continuousAt
  have hQp_c : Continuous qp :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_carlemanWeightQp t).continuousAt
  have hχ_c := continuous_twoSidedRadialCutoffC2 a t₂ b
  have hχ'_c := continuous_twoSidedRadialCutoffC2Deriv a t₂ b
  have hχ''_c := continuous_twoSidedRadialCutoffC2Deriv2 a t₂ b
  have hA_c : Continuous A := hE_c.mul hχ_c
  have hA'_c : Continuous A' := hE_c.mul (((continuous_const.mul hQ_c).mul hχ_c).add hχ'_c)
  have hA''_c : Continuous A'' := hE_c.mul
    (((((continuous_const.mul (hQ_c.pow 2)).sub (continuous_const.mul hQp_c)).mul hχ_c).sub
      ((continuous_const.mul hQ_c).mul hχ'_c)).add hχ''_c)
  have hprops := twoSidedRadialCutoffC2_properties (a := a) htb
  have hAa0 : A a = 0 := by dsimp [A, χ]; rw [hprops.1, mul_zero]
  have hA'a0 : A' a = 0 := by dsimp [A', χ, χ']; rw [hprops.1, hprops.2.1]; ring
  have hAb0 : A b = 0 := by dsimp [A, χ]; rw [hprops.2.2.1, mul_zero]
  have hA'b0 : A' b = 0 := by dsimp [A', χ, χ']; rw [hprops.2.2.1, hprops.2.2.2.1]; ring
  have hA_on : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ => A p.1) {p | p.2.1 ∈ Ioo (-1 : ℝ) 1} :=
    (hA_c.comp continuous_fst).continuousOn
  have hA'_on : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ => A' p.1) {p | p.2.1 ∈ Ioo (-1 : ℝ) 1} :=
    (hA'_c.comp continuous_fst).continuousOn
  { v := fun t y φ ψ => A t * W.w t y φ ψ
    vt := fun t y φ ψ => A' t * W.w t y φ ψ + A t * W.wt t y φ ψ
    vtt := fun t y φ ψ => A'' t * W.w t y φ ψ + 2 * A' t * W.wt t y φ ψ + A t * W.wtt t y φ ψ
    vs := fun t y φ ψ => A t * W.ws t y φ ψ
    vts := fun t y φ ψ => A' t * W.ws t y φ ψ + A t * W.wts t y φ ψ
    vss := fun t y φ ψ => A t * W.wss t y φ ψ
    vy_norm := fun t y φ ψ => A t * W.wy_norm t y φ ψ
    vty_norm := fun t y φ ψ => A' t * W.wy_norm t y φ ψ + A t * W.wty_norm t y φ ψ
    vp_norm := fun t y φ ψ => A t * W.wp_norm t y φ ψ
    ang_div := fun t y φ ψ => A t * W.ang_div t y φ ψ
    vy := fun t y φ ψ => A t * W.wy t y φ ψ
    vty := fun t y φ ψ => A' t * W.wy t y φ ψ + A t * W.wty t y φ ψ
    vyy := fun t y φ ψ => A t * W.wyy t y φ ψ
    vyp := fun t y φ ψ => A t * W.wyp t y φ ψ
    vys := fun t y φ ψ => A t * W.wys t y φ ψ
    vp := fun t y φ ψ => A t * W.wp t y φ ψ
    vtp := fun t y φ ψ => A' t * W.wp t y φ ψ + A t * W.wtp t y φ ψ
    vpp := fun t y φ ψ => A t * W.wpp t y φ ψ
    vps := fun t y φ ψ => A t * W.wps t y φ ψ
    cont_v := (hA_c.comp continuous_fst).mul W.cont_w
    cont_vt := ((hA'_c.comp continuous_fst).mul W.cont_w).add
      ((hA_c.comp continuous_fst).mul W.cont_wt)
    cont_vtt := (((hA''_c.comp continuous_fst).mul W.cont_w).add
      ((continuous_const.mul (hA'_c.comp continuous_fst)).mul W.cont_wt)).add
      ((hA_c.comp continuous_fst).mul W.cont_wtt)
    cont_vs := (hA_c.comp continuous_fst).mul W.cont_ws
    cont_vts := ((hA'_c.comp continuous_fst).mul W.cont_ws).add
      ((hA_c.comp continuous_fst).mul W.cont_wts)
    cont_vss := (hA_c.comp continuous_fst).mul W.cont_wss
    cont_vy_norm := (hA_c.comp continuous_fst).mul W.cont_wy_norm
    cont_vty_norm := ((hA'_c.comp continuous_fst).mul W.cont_wy_norm).add
      ((hA_c.comp continuous_fst).mul W.cont_wty_norm)
    cont_vp_norm := (hA_c.comp continuous_fst).mul W.cont_wp_norm
    cont_ang_div := (hA_c.comp continuous_fst).mul W.cont_ang_div
    contOn_vy := hA_on.mul W.contOn_wy
    contOn_vty := (hA'_on.mul W.contOn_wy).add (hA_on.mul W.contOn_wty)
    contOn_vyy := hA_on.mul W.contOn_wyy
    contOn_vyp := hA_on.mul W.contOn_wyp
    contOn_vys := hA_on.mul W.contOn_wys
    contOn_vp := hA_on.mul W.contOn_wp
    contOn_vtp := (hA'_on.mul W.contOn_wp).add (hA_on.mul W.contOn_wtp)
    contOn_vpp := hA_on.mul W.contOn_wpp
    contOn_vps := hA_on.mul W.contOn_wps
    deriv_v_t := fun t y φ ψ => (hA_d t).fun_mul (W.deriv_w_t t y φ ψ)
    deriv_vt_t := fun t y φ ψ => by
      convert ((hA'_d t).fun_mul (W.deriv_w_t t y φ ψ)).fun_add
        ((hA_d t).fun_mul (W.deriv_wt_t t y φ ψ)) using 1
      ring
    deriv_vs_t := fun t y φ ψ => (hA_d t).fun_mul (W.deriv_ws_t t y φ ψ)
    deriv_vy_t := fun t y hy φ ψ => (hA_d t).fun_mul (W.deriv_wy_t t y hy φ ψ)
    deriv_vp_t := fun t y hy φ ψ => (hA_d t).fun_mul (W.deriv_wp_t t y hy φ ψ)
    deriv_v_y := fun t y hy φ ψ => (W.deriv_w_y t y hy φ ψ).const_mul (A t)
    deriv_vt_y := fun t y hy φ ψ =>
      ((W.deriv_w_y t y hy φ ψ).const_mul (A' t)).fun_add
        ((W.deriv_wt_y t y hy φ ψ).const_mul (A t))
    deriv_vy_y := fun t y hy φ ψ => (W.deriv_wy_y t y hy φ ψ).const_mul (A t)
    deriv_vp_y := fun t y hy φ ψ => (W.deriv_wp_y t y hy φ ψ).const_mul (A t)
    deriv_vs_y := fun t y hy φ ψ => (W.deriv_ws_y t y hy φ ψ).const_mul (A t)
    deriv_v_p := fun t y hy φ ψ => (W.deriv_w_p t y hy φ ψ).const_mul (A t)
    deriv_vt_p := fun t y hy φ ψ =>
      ((W.deriv_w_p t y hy φ ψ).const_mul (A' t)).fun_add
        ((W.deriv_wt_p t y hy φ ψ).const_mul (A t))
    deriv_vy_p := fun t y hy φ ψ => (W.deriv_wy_p t y hy φ ψ).const_mul (A t)
    deriv_vp_p := fun t y hy φ ψ => (W.deriv_wp_p t y hy φ ψ).const_mul (A t)
    deriv_vs_p := fun t y hy φ ψ => (W.deriv_ws_p t y hy φ ψ).const_mul (A t)
    deriv_v_s := fun t y φ ψ => (W.deriv_w_s t y φ ψ).const_mul (A t)
    deriv_vt_s := fun t y φ ψ =>
      ((W.deriv_w_s t y φ ψ).const_mul (A' t)).fun_add
        ((W.deriv_wt_s t y φ ψ).const_mul (A t))
    deriv_vs_s := fun t y φ ψ => (W.deriv_ws_s t y φ ψ).const_mul (A t)
    deriv_vy_s := fun t y hy φ ψ => (W.deriv_wy_s t y hy φ ψ).const_mul (A t)
    deriv_vp_s := fun t y hy φ ψ => (W.deriv_wp_s t y hy φ ψ).const_mul (A t)
    vy_norm_eq := fun t y hy φ ψ => by rw [W.wy_norm_eq t y hy φ ψ]; ring
    vty_norm_eq := fun t y hy φ ψ => by
      rw [W.wy_norm_eq t y hy φ ψ, W.wty_norm_eq t y hy φ ψ]; ring
    vp_norm_eq := fun t y hy φ ψ => by rw [W.wp_norm_eq t y hy φ ψ]; ring
    ang_div_eq := fun t y hy φ ψ => by rw [W.ang_div_eq t y hy φ ψ]; ring
    bdry_a := fun y φ ψ => by simp [hAa0, hA'a0]
    bdry_b := fun y φ ψ => by simp [hAb0, hA'b0]
    per_p := fun t y hy ψ => by
      rcases W.per_p t y hy ψ with ⟨h1, h2, h3, h4, h5⟩
      exact ⟨by rw [h1], by rw [h1, h2], by rw [h3], by rw [h4], by rw [h5]⟩
    per_s := fun t y hy φ => by
      rcases W.per_s t y hy φ with ⟨h1, h2, h3, h4, h5⟩
      exact ⟨by rw [h1], by rw [h1, h2], by rw [h3], by rw [h4], by rw [h5]⟩
    zero_mean_s := fun t ht y hy φ hφ => by
      rw [intervalIntegral.integral_const_mul, W.zero_mean_s t ht.2 y hy φ hφ, mul_zero] }
lemma mkWeightedCutoffVarWaveProfile4D_v {b : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    (W : UncutoffVarCoeffSpherePhaseWaveProfile4D b C)
    (a : ℝ) {t₂ : ℝ} (htb : t₂ < b) (τ t y φ ψ : ℝ) :
    (mkWeightedCutoffVarWaveProfile4D W a htb τ).v t y φ ψ =
      Real.exp (-τ * carlemanWeightPsi t) * twoSidedRadialCutoffC2 a t₂ b t * W.w t y φ ψ := rfl

lemma mkWeightedCutoffVarWaveProfile4D_vs {b : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    (W : UncutoffVarCoeffSpherePhaseWaveProfile4D b C)
    (a : ℝ) {t₂ : ℝ} (htb : t₂ < b) (τ t y φ ψ : ℝ) :
    (mkWeightedCutoffVarWaveProfile4D W a htb τ).vs t y φ ψ =
      Real.exp (-τ * carlemanWeightPsi t) * twoSidedRadialCutoffC2 a t₂ b t * W.ws t y φ ψ := rfl

lemma mkWeightedCutoffVarWaveProfile4D_vy_norm {b : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    (W : UncutoffVarCoeffSpherePhaseWaveProfile4D b C)
    (a : ℝ) {t₂ : ℝ} (htb : t₂ < b) (τ t y φ ψ : ℝ) :
    (mkWeightedCutoffVarWaveProfile4D W a htb τ).vy_norm t y φ ψ =
      Real.exp (-τ * carlemanWeightPsi t) * twoSidedRadialCutoffC2 a t₂ b t *
        W.wy_norm t y φ ψ := rfl

lemma mkWeightedCutoffVarWaveProfile4D_vp_norm {b : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    (W : UncutoffVarCoeffSpherePhaseWaveProfile4D b C)
    (a : ℝ) {t₂ : ℝ} (htb : t₂ < b) (τ t y φ ψ : ℝ) :
    (mkWeightedCutoffVarWaveProfile4D W a htb τ).vp_norm t y φ ψ =
      Real.exp (-τ * carlemanWeightPsi t) * twoSidedRadialCutoffC2 a t₂ b t *
        W.wp_norm t y φ ψ := rfl

/-- **Exact `τ`-Free Carleman Conjugation Identities for `mkWeightedCutoffVarWaveProfile4D`**:
Both `collarVarWaveDt4D + τ q v` and `conjugatedVarSpherePhaseWaveOp4D` commute cleanly with
`e^{-τ ψ_carl(t)}`, leaving `τ`-independent radial cutoff commutators supported strictly on
`[a, a + 1] ∪ [t₂, b]`. -/
theorem mkWeightedCutoffVarWaveProfile4D_conj_eq {b : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    (W : UncutoffVarCoeffSpherePhaseWaveProfile4D b C)
    (a : ℝ) {t₂ : ℝ} (htb : t₂ < b) (τ t y φ ψ : ℝ) :
    (collarVarWaveDt4D (mkWeightedCutoffVarWaveProfile4D W a htb τ) t y φ ψ +
       τ * carlemanWeightQ t *
         (mkWeightedCutoffVarWaveProfile4D W a htb τ).v t y φ ψ =
     Real.exp (-τ * carlemanWeightPsi t) *
       (twoSidedRadialCutoffC2 a t₂ b t * uncutoffVarWaveDt4D W t y φ ψ +
        twoSidedRadialCutoffC2Deriv a t₂ b t * W.w t y φ ψ)) ∧
    (conjugatedVarSpherePhaseWaveOp4D (mkWeightedCutoffVarWaveProfile4D W a htb τ) τ t y φ ψ =
     Real.exp (-τ * carlemanWeightPsi t) *
       (twoSidedRadialCutoffC2 a t₂ b t * physicalVarSpherePhaseWaveOp4D W t y φ ψ +
        2 * twoSidedRadialCutoffC2Deriv a t₂ b t * uncutoffVarWaveDt4D W t y φ ψ +
        twoSidedRadialCutoffC2Deriv2 a t₂ b t * W.w t y φ ψ)) := by
  refine ⟨?_, ?_⟩
  · unfold collarVarWaveDt4D uncutoffVarWaveDt4D
    dsimp [mkWeightedCutoffVarWaveProfile4D]; ring
  · unfold conjugatedVarSpherePhaseWaveOp4D physicalVarSpherePhaseWaveOp4D uncutoffVarWaveDt4D
    dsimp [mkWeightedCutoffVarWaveProfile4D]; ring

lemma continuous_conjugatedVarSpherePhaseWaveOp4D {a b : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    (S : C2VarCoeffSpherePhaseWaveProfile4D a b C) (τ : ℝ) :
    Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
      conjugatedVarSpherePhaseWaveOp4D S τ p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have hq_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ => carlemanWeightQ p.1 :=
    (by unfold carlemanWeightQ; fun_prop : Continuous carlemanWeightQ).comp continuous_fst
  have hqp_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ => carlemanWeightQp p.1 :=
    (by unfold carlemanWeightQp; fun_prop : Continuous carlemanWeightQp).comp continuous_fst
  have c_ty : Continuous fun p : ℝ × ℝ × ℝ × ℝ => (p.1, p.2.1) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have c_y : Continuous fun p : ℝ × ℝ × ℝ × ℝ => p.2.1 := continuous_fst.comp continuous_snd
  have c_s : Continuous fun p : ℝ × ℝ × ℝ × ℝ => Real.sqrt (1 - p.2.1 ^ 2) :=
    Real.continuous_sqrt.comp (continuous_const.sub (c_y.pow 2))
  unfold conjugatedVarSpherePhaseWaveOp4D
  exact (((((S.cont_vtt.add (((continuous_const.mul hq_c)).mul S.cont_vt)).add
    (((continuous_const.mul (hq_c.pow 2)).add (continuous_const.mul hqp_c)).mul S.cont_v)).add
    ((continuous_const.mul ((continuous_varAxialDrift C).comp c_ty)).mul
      (S.cont_vts.add ((continuous_const.mul hq_c).mul S.cont_vs)))).add
    (((continuous_const.mul c_s).mul (C.cont_cty.comp c_ty)).mul
      (S.cont_vty_norm.add ((continuous_const.mul hq_c).mul S.cont_vy_norm)))).add
    S.cont_ang_div)

/-- Double `(φ, ψ)`-integral at `(t, y)` over `[0, 2π] × [0, 2π]`. -/
def intPhiPsi4D (F : ℝ → ℝ → ℝ → ℝ → ℝ) (t y : ℝ) : ℝ :=
  ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ ψ in (0 : ℝ)..(2 * Real.pi), F t y φ ψ

/-- Triple `(y, φ, ψ)`-integral at `t` over `[-1, 1] × [0, 2π] × [0, 2π]`. -/
def intSpherePhase4D (F : ℝ → ℝ → ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ y in (-1 : ℝ)..1, intPhiPsi4D F t y

lemma continuous_intPhiPsi4D {F : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hF : Continuous fun p : ℝ × ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2.1 p.2.2.2) :
    Continuous (Function.uncurry (intPhiPsi4D F)) := by
  have h1 : Continuous (Function.uncurry fun q : ℝ × ℝ × ℝ => fun ψ => F q.1 q.2.1 q.2.2 ψ) :=
    hF.comp (continuous_fst.fst.prodMk
      ((continuous_fst.comp continuous_fst.snd).prodMk
        ((continuous_snd.comp continuous_fst.snd).prodMk continuous_snd)))
  have h2 : Continuous fun q : ℝ × ℝ × ℝ =>
      ∫ ψ in (0 : ℝ)..(2 * Real.pi), F q.1 q.2.1 q.2.2 ψ :=
    continuous_parametric_intervalIntegral_of_continuous' h1 0 (2 * Real.pi)
  have h3 : Continuous (Function.uncurry fun p : ℝ × ℝ => fun φ =>
      ∫ ψ in (0 : ℝ)..(2 * Real.pi), F p.1 p.2 φ ψ) :=
    h2.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
  exact continuous_parametric_intervalIntegral_of_continuous' h3 0 (2 * Real.pi)

lemma continuous_intSpherePhase4D {F : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hF : Continuous fun p : ℝ × ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2.1 p.2.2.2) :
    Continuous (intSpherePhase4D F) :=
  continuous_parametric_intervalIntegral_of_continuous' (continuous_intPhiPsi4D hF) (-1) 1

lemma intPhiPsi4D_nonneg {F : ℝ → ℝ → ℝ → ℝ → ℝ} {t y : ℝ}
    (hnn : ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ ψ ∈ Icc (0 : ℝ) (2 * Real.pi), 0 ≤ F t y φ ψ) :
    0 ≤ intPhiPsi4D F t y := by
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  unfold intPhiPsi4D
  exact intervalIntegral.integral_nonneg hpi fun φ hφ =>
    intervalIntegral.integral_nonneg hpi fun ψ hψ => hnn φ hφ ψ hψ

lemma intSpherePhase4D_nonneg {F : ℝ → ℝ → ℝ → ℝ → ℝ} {t : ℝ}
    (hnn : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
      ∀ ψ ∈ Icc (0 : ℝ) (2 * Real.pi), 0 ≤ F t y φ ψ) :
    0 ≤ intSpherePhase4D F t :=
  intervalIntegral.integral_nonneg (by norm_num) fun y hy =>
    intPhiPsi4D_nonneg (hnn y hy)

lemma intPhiPsi4D_const_mul (c : ℝ) (F : ℝ → ℝ → ℝ → ℝ → ℝ) (t y : ℝ) :
    intPhiPsi4D (fun t y φ ψ => c * F t y φ ψ) t y = c * intPhiPsi4D F t y := by
  unfold intPhiPsi4D
  simp_rw [intervalIntegral.integral_const_mul]

lemma intSpherePhase4D_const_mul (c : ℝ) (F : ℝ → ℝ → ℝ → ℝ → ℝ) (t : ℝ) :
    intSpherePhase4D (fun t y φ ψ => c * F t y φ ψ) t = c * intSpherePhase4D F t := by
  unfold intSpherePhase4D
  simp_rw [intPhiPsi4D_const_mul]
  exact intervalIntegral.integral_const_mul c _

lemma intSpherePhase4D_mul_t (f : ℝ → ℝ) (F : ℝ → ℝ → ℝ → ℝ → ℝ) (t : ℝ) :
    intSpherePhase4D (fun t y φ ψ => f t * F t y φ ψ) t = f t * intSpherePhase4D F t :=
  intSpherePhase4D_const_mul (f t) F t

lemma intPhiPsi4D_add {F G : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hF : Continuous fun p : ℝ × ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2.1 p.2.2.2)
    (hG : Continuous fun p : ℝ × ℝ × ℝ × ℝ => G p.1 p.2.1 p.2.2.1 p.2.2.2) (t y : ℝ) :
    intPhiPsi4D (fun t y φ ψ => F t y φ ψ + G t y φ ψ) t y =
      intPhiPsi4D F t y + intPhiPsi4D G t y := by
  unfold intPhiPsi4D
  have hF_psi : ∀ φ, IntervalIntegrable (fun ψ => F t y φ ψ) volume 0 (2 * Real.pi) := fun φ =>
    (hF.comp (continuous_const.prodMk (continuous_const.prodMk
      (continuous_const.prodMk continuous_id)))).intervalIntegrable _ _
  have hG_psi : ∀ φ, IntervalIntegrable (fun ψ => G t y φ ψ) volume 0 (2 * Real.pi) := fun φ =>
    (hG.comp (continuous_const.prodMk (continuous_const.prodMk
      (continuous_const.prodMk continuous_id)))).intervalIntegrable _ _
  simp_rw [fun φ => intervalIntegral.integral_add (hF_psi φ) (hG_psi φ)]
  have h1 : Continuous (Function.uncurry fun φ ψ => F t y φ ψ) :=
    hF.comp (continuous_const.prodMk (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)))
  have h2 : Continuous (Function.uncurry fun φ ψ => G t y φ ψ) :=
    hG.comp (continuous_const.prodMk (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)))
  exact intervalIntegral.integral_add
    ((continuous_parametric_intervalIntegral_of_continuous' h1 0 (2 * Real.pi)).intervalIntegrable _ _)
    ((continuous_parametric_intervalIntegral_of_continuous' h2 0 (2 * Real.pi)).intervalIntegrable _ _)

lemma intSpherePhase4D_add {F G : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hF : Continuous fun p : ℝ × ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2.1 p.2.2.2)
    (hG : Continuous fun p : ℝ × ℝ × ℝ × ℝ => G p.1 p.2.1 p.2.2.1 p.2.2.2) (t : ℝ) :
    intSpherePhase4D (fun t y φ ψ => F t y φ ψ + G t y φ ψ) t =
      intSpherePhase4D F t + intSpherePhase4D G t := by
  unfold intSpherePhase4D
  simp_rw [intPhiPsi4D_add hF hG t]
  exact intervalIntegral.integral_add
    (((continuous_intPhiPsi4D hF).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
    (((continuous_intPhiPsi4D hG).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)

lemma intPhiPsi4D_finsetSum {n : ℕ} {F : Fin n → ℝ → ℝ → ℝ → ℝ → ℝ}
    (hF : ∀ i, Continuous fun p : ℝ × ℝ × ℝ × ℝ => F i p.1 p.2.1 p.2.2.1 p.2.2.2) (t y : ℝ) :
    intPhiPsi4D (fun t y φ ψ => ∑ i : Fin n, F i t y φ ψ) t y =
      ∑ i : Fin n, intPhiPsi4D (F i) t y := by
  induction n with
  | zero => simp [intPhiPsi4D]
  | succ m ih =>
      have hsplit : ∀ t' y' φ ψ : ℝ,
          (∑ i : Fin (m + 1), F i t' y' φ ψ) =
            (∑ i : Fin m, F i.castSucc t' y' φ ψ) + F (Fin.last m) t' y' φ ψ :=
        fun t' y' φ ψ => Fin.sum_univ_castSucc (fun i => F i t' y' φ ψ)
      simp_rw [hsplit]
      have hsum_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
          ∑ i : Fin m, F i.castSucc p.1 p.2.1 p.2.2.1 p.2.2.2 :=
        continuous_finsetSum univ fun i _ => hF i.castSucc
      rw [intPhiPsi4D_add hsum_c (hF (Fin.last m)),
          ih (fun i => hF i.castSucc),
          Fin.sum_univ_castSucc]

lemma intSpherePhase4D_finsetSum {n : ℕ} {F : Fin n → ℝ → ℝ → ℝ → ℝ → ℝ}
    (hF : ∀ i, Continuous fun p : ℝ × ℝ × ℝ × ℝ => F i p.1 p.2.1 p.2.2.1 p.2.2.2) (t : ℝ) :
    intSpherePhase4D (fun t y φ ψ => ∑ i : Fin n, F i t y φ ψ) t =
      ∑ i : Fin n, intSpherePhase4D (F i) t := by
  induction n with
  | zero => simp [intSpherePhase4D, intPhiPsi4D]
  | succ m ih =>
      have hsplit : ∀ t' y' φ ψ : ℝ,
          (∑ i : Fin (m + 1), F i t' y' φ ψ) =
            (∑ i : Fin m, F i.castSucc t' y' φ ψ) + F (Fin.last m) t' y' φ ψ :=
        fun t' y' φ ψ => Fin.sum_univ_castSucc (fun i => F i t' y' φ ψ)
      simp_rw [hsplit]
      have hsum_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
          ∑ i : Fin m, F i.castSucc p.1 p.2.1 p.2.2.1 p.2.2.2 :=
        continuous_finsetSum univ fun i _ => hF i.castSucc
      rw [intSpherePhase4D_add hsum_c (hF (Fin.last m)),
          ih (fun i => hF i.castSucc),
          Fin.sum_univ_castSucc]

lemma intPhiPsi4D_mono {F G : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hF : Continuous fun p : ℝ × ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2.1 p.2.2.2)
    (hG : Continuous fun p : ℝ × ℝ × ℝ × ℝ => G p.1 p.2.1 p.2.2.1 p.2.2.2)
    {t y : ℝ}
    (hle : ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ ψ ∈ Icc (0 : ℝ) (2 * Real.pi),
      F t y φ ψ ≤ G t y φ ψ) :
    intPhiPsi4D F t y ≤ intPhiPsi4D G t y := by
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  unfold intPhiPsi4D
  have h1 : Continuous (Function.uncurry fun φ ψ => F t y φ ψ) :=
    hF.comp (continuous_const.prodMk (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)))
  have h2 : Continuous (Function.uncurry fun φ ψ => G t y φ ψ) :=
    hG.comp (continuous_const.prodMk (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)))
  refine integral_mono_on hpi
    ((continuous_parametric_intervalIntegral_of_continuous' h1 0 (2 * Real.pi)).intervalIntegrable _ _)
    ((continuous_parametric_intervalIntegral_of_continuous' h2 0 (2 * Real.pi)).intervalIntegrable _ _)
    fun φ hφ => ?_
  exact integral_mono_on hpi
    ((h1.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
    ((h2.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
    fun ψ hψ => hle φ hφ ψ hψ

lemma intSpherePhase4D_mono {F G : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hF : Continuous fun p : ℝ × ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2.1 p.2.2.2)
    (hG : Continuous fun p : ℝ × ℝ × ℝ × ℝ => G p.1 p.2.1 p.2.2.1 p.2.2.2)
    {t : ℝ}
    (hle : ∀ y ∈ Icc (-1 : ℝ) 1, intPhiPsi4D F t y ≤ intPhiPsi4D G t y) :
    intSpherePhase4D F t ≤ intSpherePhase4D G t :=
  integral_mono_on (by norm_num)
    (((continuous_intPhiPsi4D hF).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
    (((continuous_intPhiPsi4D hG).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
    hle

/-- **4D radial transport ODE Carleman inequality**: for any
`U : C1TransportProfile4D a b` (`a ≤ b ≤ 0`) and `τ > 0`,
`(τ² / 4) ∫_a^b intSpherePhase4D (u²) ≤ ∫_a^b intSpherePhase4D ((ut + τ q(t) u)²)`. -/
theorem weighted_radial_ode_carleman_4d {a b τ : ℝ}
    (U : C1TransportProfile4D a b)
    (hab : a ≤ b) (hb0 : b ≤ 0) (hτ : 0 < τ) :
    (τ ^ 2 / 4) *
      (∫ t in a..b, intSpherePhase4D (fun t y φ ψ => (U.u t y φ ψ) ^ 2) t) ≤
      ∫ t in a..b, intSpherePhase4D
        (fun t y φ ψ => (U.ut t y φ ψ + τ * carlemanWeightQ t * U.u t y φ ψ) ^ 2) t := by
  have hq_c : Continuous carlemanWeightQ := by unfold carlemanWeightQ; fun_prop
  have hqp_c : Continuous carlemanWeightQp := by unfold carlemanWeightQp; fun_prop
  let Ft4 : ℝ → ℝ → ℝ → ℝ → ℝ := fun t y φ ψ => τ * carlemanWeightQ t * (U.u t y φ ψ) ^ 2
  let dFt4 : ℝ → ℝ → ℝ → ℝ → ℝ := fun t y φ ψ =>
    τ * carlemanWeightQp t * (U.u t y φ ψ) ^ 2 +
      2 * τ * carlemanWeightQ t * U.u t y φ ψ * U.ut t y φ ψ
  have hFt4_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ => Ft4 p.1 p.2.1 p.2.2.1 p.2.2.2 :=
    (continuous_const.mul (hq_c.comp continuous_fst)).mul (U.cont_u.pow 2)
  have hdFt4_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ => dFt4 p.1 p.2.1 p.2.2.1 p.2.2.2 :=
    ((continuous_const.mul (hqp_c.comp continuous_fst)).mul (U.cont_u.pow 2)).add
      (((continuous_const.mul (hq_c.comp continuous_fst)).mul U.cont_u).mul U.cont_ut)
  let Ft3 : ℝ → ℝ → ℝ → ℝ := fun t y φ => ∫ ψ in (0 : ℝ)..(2 * Real.pi), Ft4 t y φ ψ
  let dFt3 : ℝ → ℝ → ℝ → ℝ := fun t y φ => ∫ ψ in (0 : ℝ)..(2 * Real.pi), dFt4 t y φ ψ
  let Z3 : ℝ → ℝ → ℝ → ℝ := fun _ _ _ => 0
  have hFt3_c : Continuous fun p : ℝ × ℝ × ℝ => Ft3 p.1 p.2.1 p.2.2 := by
    have h1 : Continuous (Function.uncurry fun q : ℝ × ℝ × ℝ => fun ψ => Ft4 q.1 q.2.1 q.2.2 ψ) :=
      hFt4_c.comp (continuous_fst.fst.prodMk
        ((continuous_fst.comp continuous_fst.snd).prodMk
          ((continuous_snd.comp continuous_fst.snd).prodMk continuous_snd)))
    exact continuous_parametric_intervalIntegral_of_continuous' h1 0 (2 * Real.pi)
  have hdFt3_c : Continuous fun p : ℝ × ℝ × ℝ => dFt3 p.1 p.2.1 p.2.2 := by
    have h1 : Continuous (Function.uncurry fun q : ℝ × ℝ × ℝ => fun ψ => dFt4 q.1 q.2.1 q.2.2 ψ) :=
      hdFt4_c.comp (continuous_fst.fst.prodMk
        ((continuous_fst.comp continuous_fst.snd).prodMk
          ((continuous_snd.comp continuous_fst.snd).prodMk continuous_snd)))
    exact continuous_parametric_intervalIntegral_of_continuous' h1 0 (2 * Real.pi)
  have hdiv0 :
      (∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (dFt3 t y φ + Z3 t y φ + Z3 t y φ)) = 0 :=
    triple_integral_divergence_eq_zero hFt3_c continuous_const hdFt3_c continuous_const
      continuous_const
      (fun t y φ => by
        have hc1 : Continuous (Function.uncurry fun z ψ => Ft4 z y φ ψ) :=
          hFt4_c.comp (continuous_fst.prodMk (continuous_const.prodMk
            (continuous_const.prodMk continuous_snd)))
        have hc2 : Continuous (Function.uncurry fun z ψ => dFt4 z y φ ψ) :=
          hdFt4_c.comp (continuous_fst.prodMk (continuous_const.prodMk
            (continuous_const.prodMk continuous_snd)))
        exact hasDerivAt_parametric_int_of_continuous hc1 hc2
          (fun z ψ => by
            have hq := hasDerivAt_carlemanWeightQ z
            have hu := U.deriv_u_t z y φ ψ
            have hu2 : HasDerivAt (fun s => (U.u s y φ ψ) ^ 2)
                (2 * U.u z y φ ψ * U.ut z y φ ψ) z := by
              have hfn : (fun s => (U.u s y φ ψ) ^ 2) = fun s => U.u s y φ ψ * U.u s y φ ψ := by
                ext s; ring
              rw [hfn]; convert hu.mul hu using 1; ring
            dsimp [Ft4, dFt4]
            convert (hq.const_mul τ).mul hu2 using 1; ring)
          0 (2 * Real.pi) t)
      (fun _ y _ => hasDerivAt_const y 0)
      (fun _ _ φ => hasDerivAt_const φ 0)
      (fun y φ => by simp [Ft3, Ft4, U.bdry_a y φ, U.bdry_b y φ])
      (fun _ _ => ⟨rfl, rfl⟩)
      (fun _ _ => rfl)
  have hdFt0 : (∫ t in a..b, intSpherePhase4D dFt4 t) = 0 := by
    have heq : (∫ t in a..b, intSpherePhase4D dFt4 t) =
        ∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), dFt3 t y φ := rfl
    rw [heq]; simpa [Z3] using hdiv0
  have hu2_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ => (U.u p.1 p.2.1 p.2.2.1 p.2.2.2) ^ 2 :=
    U.cont_u.pow 2
  have hRHS4_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
      (U.ut p.1 p.2.1 p.2.2.1 p.2.2.2 +
        τ * carlemanWeightQ p.1 * U.u p.1 p.2.1 p.2.2.1 p.2.2.2) ^ 2 :=
    (U.cont_ut.add ((continuous_const.mul (hq_c.comp continuous_fst)).mul U.cont_u)).pow 2
  have hsub_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
      (U.ut p.1 p.2.1 p.2.2.1 p.2.2.2 +
        τ * carlemanWeightQ p.1 * U.u p.1 p.2.1 p.2.2.1 p.2.2.2) ^ 2 -
      dFt4 p.1 p.2.1 p.2.2.1 p.2.2.2 :=
    hRHS4_c.sub hdFt4_c
  have hmono :
      (∫ t in a..b, (τ ^ 2 / 4) * intSpherePhase4D (fun t y φ ψ => (U.u t y φ ψ) ^ 2) t) ≤
      ∫ t in a..b, intSpherePhase4D (fun t y φ ψ =>
        (U.ut t y φ ψ + τ * carlemanWeightQ t * U.u t y φ ψ) ^ 2 - dFt4 t y φ ψ) t := by
    apply integral_mono_on hab
      ((continuous_const.mul (continuous_intSpherePhase4D hu2_c)).intervalIntegrable _ _)
      ((continuous_intSpherePhase4D hsub_c).intervalIntegrable _ _)
    intro t ht
    change (τ ^ 2 / 4) * intSpherePhase4D (fun t y φ ψ => (U.u t y φ ψ) ^ 2) t ≤ _
    rw [← intSpherePhase4D_const_mul]
    refine intSpherePhase4D_mono (continuous_const.mul hu2_c) hsub_c fun y _ => ?_
    refine intPhiPsi4D_mono (continuous_const.mul hu2_c) hsub_c fun φ _ ψ _ => ?_
    exact (pointwise_radial_ode_carleman_scalar hτ (le_trans ht.2 hb0) (U.deriv_u_t t y φ ψ)).2
  rw [intervalIntegral.integral_const_mul] at hmono
  have hsub_eq : ∀ t : ℝ,
      intSpherePhase4D (fun t y φ ψ =>
        (U.ut t y φ ψ + τ * carlemanWeightQ t * U.u t y φ ψ) ^ 2 - dFt4 t y φ ψ) t =
      intSpherePhase4D (fun t y φ ψ =>
        (U.ut t y φ ψ + τ * carlemanWeightQ t * U.u t y φ ψ) ^ 2) t -
      intSpherePhase4D dFt4 t := fun t => by
    have hrew : (fun t' y φ ψ =>
        (U.ut t' y φ ψ + τ * carlemanWeightQ t' * U.u t' y φ ψ) ^ 2 - dFt4 t' y φ ψ) =
        fun t' y φ ψ =>
          (U.ut t' y φ ψ + τ * carlemanWeightQ t' * U.u t' y φ ψ) ^ 2 + (-1 : ℝ) * dFt4 t' y φ ψ := by
      ext; ring
    rw [hrew, intSpherePhase4D_add hRHS4_c (continuous_const.mul hdFt4_c),
        intSpherePhase4D_const_mul]
    ring
  simp_rw [hsub_eq] at hmono
  rw [intervalIntegral.integral_sub
        ((continuous_intSpherePhase4D hRHS4_c).intervalIntegrable _ _)
        ((continuous_intSpherePhase4D hdFt4_c).intervalIntegrable _ _),
      hdFt0, sub_zero] at hmono
  exact hmono
private lemma rpow_13_div_5_threshold_4d {A c τ : ℝ}
    (hc : 0 < c) (hτ1 : 1 ≤ τ) (hτ5 : (A / c) ^ 5 ≤ τ) :
    A * τ ^ 2 ≤ c * τ ^ (13 / 5 : ℝ) := by
  have hτ_pos : 0 < τ := lt_of_lt_of_le zero_lt_one hτ1
  have hrhs_nn : 0 ≤ c * τ ^ (13 / 5 : ℝ) :=
    mul_nonneg hc.le (Real.rpow_nonneg hτ_pos.le _)
  have hrpow5 : (τ ^ (13 / 5 : ℝ)) ^ 5 = τ ^ 13 := by
    rw [← Real.rpow_natCast (τ ^ (13 / 5 : ℝ)) 5, ← Real.rpow_mul hτ_pos.le]
    norm_num
  have hτ_le_τ3 : τ ≤ τ ^ 3 := by nlinarith [sq_nonneg (τ - 1)]
  have hAc5 : A ^ 5 ≤ c ^ 5 * τ ^ 3 := by
    have hdiv : A ^ 5 / c ^ 5 ≤ τ ^ 3 := by
      rw [← div_pow]
      exact le_trans hτ5 hτ_le_τ3
    have hm := (div_le_iff₀ (pow_pos hc 5)).mp hdiv
    linarith
  have h5_le : (A * τ ^ 2) ^ 5 ≤ (c * τ ^ (13 / 5 : ℝ)) ^ 5 := by
    calc (A * τ ^ 2) ^ 5
        = A ^ 5 * τ ^ 10 := by ring
      _ ≤ (c ^ 5 * τ ^ 3) * τ ^ 10 :=
          mul_le_mul_of_nonneg_right hAc5 (pow_nonneg hτ_pos.le 10)
      _ = c ^ 5 * τ ^ 13 := by ring
      _ = c ^ 5 * (τ ^ (13 / 5 : ℝ)) ^ 5 := by rw [hrpow5]
      _ = (c * τ ^ (13 / 5 : ℝ)) ^ 5 := by ring
  by_contra hlt
  exact not_lt_of_ge h5_le (pow_lt_pow_left₀ (lt_of_not_ge hlt) hrhs_nn (by decide : 5 ≠ 0))

private lemma eq_zero_on_Icc_of_int_zero_4d {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_nn : ∀ x ∈ Icc a b, 0 ≤ f x)
    (hint : ∫ x in a..b, f x = 0) :
    ∀ x ∈ Icc a b, f x = 0 := by
  intro x₀ hx₀
  by_contra hne
  have hpos : 0 < f x₀ := lt_of_le_of_ne (hf_nn x₀ hx₀) (Ne.symm hne)
  rcases Metric.continuous_iff.mp hf_cont x₀ (f x₀ / 2) (by linarith) with ⟨δ, hδ_pos, hball⟩
  let c : ℝ := max a (x₀ - δ / 2)
  let d : ℝ := min b (x₀ + δ / 2)
  have hac : a ≤ c := le_max_left _ _
  have hdb : d ≤ b := min_le_left _ _
  have hcd : c < d := by
    dsimp [c, d]
    rw [lt_min_iff, max_lt_iff, max_lt_iff]
    exact ⟨⟨hab, by linarith [hx₀.2]⟩, ⟨by linarith [hx₀.1], by linarith⟩⟩
  have hint_f : ∀ u v : ℝ, IntervalIntegrable f volume u v :=
    fun u v => hf_cont.intervalIntegrable u v
  have hsplit :
      (∫ x in a..b, f x) =
        (∫ x in a..c, f x) + (∫ x in c..d, f x) + (∫ x in d..b, f x) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint_f a d) (hint_f d b),
        ← intervalIntegral.integral_add_adjacent_intervals (hint_f a c) (hint_f c d)]
  have h1 : 0 ≤ ∫ x in a..c, f x :=
    intervalIntegral.integral_nonneg hac fun x hx =>
      hf_nn x ⟨hx.1, le_trans hx.2 (le_trans hcd.le hdb)⟩
  have h3 : 0 ≤ ∫ x in d..b, f x :=
    intervalIntegral.integral_nonneg hdb fun x hx =>
      hf_nn x ⟨le_trans hac (le_trans hcd.le hx.1), hx.2⟩
  have h2 : (d - c) * (f x₀ / 2) ≤ ∫ x in c..d, f x := by
    have hconst : (d - c) * (f x₀ / 2) = ∫ _x in c..d, (f x₀ / 2) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [hconst]
    apply integral_mono_on hcd.le intervalIntegrable_const (hint_f c d)
    intro x hx
    have hdist : dist x x₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      have hc1 : x₀ - δ / 2 ≤ c := le_max_right _ _
      have hd1 : d ≤ x₀ + δ / 2 := min_le_right _ _
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hfd := hball x hdist
    rw [Real.dist_eq, abs_lt] at hfd
    linarith [hfd.1]
  have h2_pos : 0 < (d - c) * (f x₀ / 2) := mul_pos (by linarith) (by linarith)
  linarith

private lemma eq_zero_on_box_of_triple_int_sq_zero_4d {g : ℝ → ℝ → ℝ → ℝ}
    (hg_cont : Continuous fun p : ℝ × ℝ × ℝ => g p.1 p.2.1 p.2.2)
    (hint0 : (∫ y in (-1 : ℝ)..1,
      ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ ψ in (0 : ℝ)..(2 * Real.pi), (g y φ ψ) ^ 2) = 0) :
    ∀ y ∈ Icc (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
      ∀ ψ ∈ Icc (0 : ℝ) (2 * Real.pi), g y φ ψ = 0 := by
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hg2_c : Continuous fun p : ℝ × ℝ × ℝ => (g p.1 p.2.1 p.2.2) ^ 2 := hg_cont.pow 2
  have h1 : Continuous (Function.uncurry fun q : ℝ × ℝ => fun ψ => (g q.1 q.2 ψ) ^ 2) :=
    hg2_c.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
  let Fyp : ℝ → ℝ → ℝ := fun y φ => ∫ ψ in (0 : ℝ)..(2 * Real.pi), (g y φ ψ) ^ 2
  have hFyp_c : Continuous (Function.uncurry Fyp) :=
    continuous_parametric_intervalIntegral_of_continuous' h1 0 (2 * Real.pi)
  let Fy : ℝ → ℝ := fun y => ∫ φ in (0 : ℝ)..(2 * Real.pi), Fyp y φ
  have hFy_c : Continuous Fy :=
    continuous_parametric_intervalIntegral_of_continuous' hFyp_c 0 (2 * Real.pi)
  have hFyp_nn : ∀ y φ, 0 ≤ Fyp y φ := fun y φ =>
    intervalIntegral.integral_nonneg h2pi_pos.le fun _ _ => sq_nonneg _
  have hFy_nn : ∀ y ∈ Icc (-1 : ℝ) 1, 0 ≤ Fy y := fun y _ =>
    intervalIntegral.integral_nonneg h2pi_pos.le fun φ _ => hFyp_nn y φ
  have hFy0 := eq_zero_on_Icc_of_int_zero_4d (by norm_num : (-1 : ℝ) < 1) hFy_c hFy_nn hint0
  intro y hy φ hφ ψ hψ
  have hFyp_y_c : Continuous (fun z => Fyp y z) :=
    hFyp_c.comp (continuous_const.prodMk continuous_id)
  have hFyp0 := eq_zero_on_Icc_of_int_zero_4d h2pi_pos hFyp_y_c
    (fun z _ => hFyp_nn y z) (hFy0 y hy) φ hφ
  have hgs_c : Continuous (fun z => (g y φ z) ^ 2) :=
    hg2_c.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have hsq0 := eq_zero_on_Icc_of_int_zero_4d h2pi_pos hgs_c
    (fun _ _ => sq_nonneg _) hFyp0 ψ hψ
  exact sq_eq_zero_iff.mp hsq0

private lemma subinterval_int_le_full_of_nonneg {a c d b : ℝ} {f : ℝ → ℝ}
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    (hf_cont : Continuous f) (hf_nn : ∀ t ∈ Icc a b, 0 ≤ f t) :
    (∫ t in c..d, f t) ≤ ∫ t in a..b, f t := by
  have hi : ∀ u v : ℝ, IntervalIntegrable f volume u v := fun u v => hf_cont.intervalIntegrable u v
  have hsp :
      (∫ t in a..b, f t) =
        (∫ t in a..c, f t) + (∫ t in c..d, f t) + (∫ t in d..b, f t) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi a d) (hi d b),
        ← intervalIntegral.integral_add_adjacent_intervals (hi a c) (hi c d)]
  have h1 : 0 ≤ ∫ t in a..c, f t :=
    intervalIntegral.integral_nonneg hac fun t ht =>
      hf_nn t ⟨ht.1, le_trans ht.2 (le_trans hcd hdb)⟩
  have h3 : 0 ≤ ∫ t in d..b, f t :=
    intervalIntegral.integral_nonneg hdb fun t ht =>
      hf_nn t ⟨le_trans hac (le_trans hcd ht.1), ht.2⟩
  linarith only [hsp, h1, h3]

private lemma uncutoffVarSystemJetDensity4D_int_pieces {b : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    {NW NU : ℕ}
    (W : Fin NW → UncutoffVarCoeffSpherePhaseWaveProfile4D b C)
    (U : Fin NU → UncutoffTransportProfile4D) (t : ℝ) :
    let D_int := intSpherePhase4D (uncutoffVarSystemJetDensity4D W U) t
    0 ≤ D_int ∧
    (∑ j : Fin NU, intSpherePhase4D (fun t y φ ψ => ((U j).u t y φ ψ) ^ 2) t) +
      (∑ i : Fin NW, intSpherePhase4D (uncutoffVarWaveModeJet4D (W i)) t) = D_int ∧
    (∀ i : Fin NW,
      intSpherePhase4D (fun t y φ ψ => ((W i).w t y φ ψ) ^ 2) t ≤ D_int ∧
      intSpherePhase4D (fun t y φ ψ => (uncutoffVarWaveDt4D (W i) t y φ ψ) ^ 2) t ≤ D_int ∧
      intSpherePhase4D (uncutoffVarWaveModeJet4D (W i)) t ≤ D_int) ∧
    (∀ j : Fin NU,
      intSpherePhase4D (fun t y φ ψ => ((U j).u t y φ ψ) ^ 2) t ≤ D_int) := by
  intro D_int
  have hD_nn : 0 ≤ D_int :=
    intSpherePhase4D_nonneg fun _ _ _ _ _ _ => uncutoffVarSystemJetDensity4D_nonneg W U _ _ _ _
  have hU_c : ∀ j : Fin NU, Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
      ((U j).u p.1 p.2.1 p.2.2.1 p.2.2.2) ^ 2 := fun j => (U j).cont_u.pow 2
  have hW_c : ∀ i : Fin NW, Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
      uncutoffVarWaveModeJet4D (W i) p.1 p.2.1 p.2.2.1 p.2.2.2 :=
    fun i => continuous_uncutoffVarWaveModeJet4D (W i)
  have hsplit :
      (∑ j : Fin NU, intSpherePhase4D (fun t y φ ψ => ((U j).u t y φ ψ) ^ 2) t) +
        (∑ i : Fin NW, intSpherePhase4D (uncutoffVarWaveModeJet4D (W i)) t) = D_int := by
    dsimp [D_int]
    unfold uncutoffVarSystemJetDensity4D
    rw [intSpherePhase4D_add
          (continuous_finsetSum univ fun j _ => hU_c j)
          (continuous_finsetSum univ fun i _ => hW_c i),
        intSpherePhase4D_finsetSum hU_c,
        intSpherePhase4D_finsetSum hW_c]
  have hEU_nn : ∀ j : Fin NU,
      0 ≤ intSpherePhase4D (fun t y φ ψ => ((U j).u t y φ ψ) ^ 2) t := fun _ =>
    intSpherePhase4D_nonneg fun _ _ _ _ _ _ => sq_nonneg _
  have hDW_nn : ∀ i : Fin NW,
      0 ≤ intSpherePhase4D (uncutoffVarWaveModeJet4D (W i)) t := fun i =>
    intSpherePhase4D_nonneg fun _ _ _ _ _ _ => uncutoffVarWaveModeJet4D_nonneg (W i) _ _ _ _
  have hsumU_nn : 0 ≤ ∑ j : Fin NU, intSpherePhase4D (fun t y φ ψ => ((U j).u t y φ ψ) ^ 2) t :=
    Finset.sum_nonneg fun j _ => hEU_nn j
  have hsumW_nn : 0 ≤ ∑ i : Fin NW, intSpherePhase4D (uncutoffVarWaveModeJet4D (W i)) t :=
    Finset.sum_nonneg fun i _ => hDW_nn i
  refine ⟨hD_nn, hsplit, fun i => ?_, fun j => ?_⟩
  · have hi_le : intSpherePhase4D (uncutoffVarWaveModeJet4D (W i)) t ≤ D_int := by
      have hs := Finset.single_le_sum (fun k _ => hDW_nn k) (mem_univ i)
      linarith only [hs, hsumU_nn, hsplit]
    have hw_le : intSpherePhase4D (fun t y φ ψ => ((W i).w t y φ ψ) ^ 2) t ≤
        intSpherePhase4D (uncutoffVarWaveModeJet4D (W i)) t := by
      refine intSpherePhase4D_mono ((W i).cont_w.pow 2) (hW_c i) fun y _ => ?_
      refine intPhiPsi4D_mono ((W i).cont_w.pow 2) (hW_c i) fun φ _ ψ _ => ?_
      unfold uncutoffVarWaveModeJet4D
      have h1 : 0 ≤ (uncutoffVarWaveDt4D (W i) t y φ ψ) ^ 2 +
          C.Ω_rot ^ 2 * Real.exp (-2 * t) * ((W i).ws t y φ ψ) ^ 2 +
          ((W i).wy_norm t y φ ψ) ^ 2 + ((W i).wp_norm t y φ ψ) ^ 2 := by positivity
      linarith
    have hDt_le : intSpherePhase4D (fun t y φ ψ => (uncutoffVarWaveDt4D (W i) t y φ ψ) ^ 2) t ≤
        intSpherePhase4D (uncutoffVarWaveModeJet4D (W i)) t := by
      refine intSpherePhase4D_mono ((continuous_uncutoffVarWaveDt4D (W i)).pow 2) (hW_c i)
        fun y _ => ?_
      refine intPhiPsi4D_mono ((continuous_uncutoffVarWaveDt4D (W i)).pow 2) (hW_c i)
        fun φ _ ψ _ => ?_
      unfold uncutoffVarWaveModeJet4D
      have h1 : 0 ≤ ((W i).w t y φ ψ) ^ 2 +
          C.Ω_rot ^ 2 * Real.exp (-2 * t) * ((W i).ws t y φ ψ) ^ 2 +
          ((W i).wy_norm t y φ ψ) ^ 2 + ((W i).wp_norm t y φ ψ) ^ 2 := by positivity
      linarith
    exact ⟨le_trans hw_le hi_le, le_trans hDt_le hi_le, hi_le⟩
  · have hs := Finset.single_le_sum (fun l _ => hEU_nn l) (mem_univ j)
    linarith only [hs, hsumW_nn, hsplit]

private lemma single_varcoeff_wave_carleman_1d_4d {a b C_p τ : ℝ}
    {C : VarCoeffSphereWaveCoeffs b}
    (S : C2VarCoeffSpherePhaseWaveProfile4D a b C)
    (hab : a ≤ b) (hb0 : b ≤ 0) (hCp : 0 ≤ C_p)
    (hb_kv : Real.exp (b / 2) ≤ 1 / (1024 * C.K_var ^ 3))
    (hb_om : Real.exp (b / 2) ≤ |C.Ω_rot| / (1024 * (1 + |C.Ω_rot|) * (C.K₀ + C.K_var ^ 2)))
    (hτ_lin : 64 * (64 * (C_p + 1)) + 256 ≤ τ)
    (hτ_rot :
      ((2 * (64 * (C_p + 1)) + 16 * C_p + 4) +
       ((64 * (C_p + 1)) ^ 2 + 16 * C_p + 16)) * τ ^ 2 ≤
      (1 / 4 : ℝ) * singularWaveCarlemanRotConst C.Ω_rot * τ ^ (13 / 5 : ℝ)) :
    ((1 / 4 : ℝ) * singularWaveCarlemanRotConst C.Ω_rot * τ ^ (13 / 5 : ℝ)) *
        (∫ t in a..b, intSpherePhase4D (fun t y φ ψ => (S.v t y φ ψ) ^ 2) t) +
      (τ ^ 2 / 4) *
        (∫ t in a..b, intSpherePhase4D (fun t y φ ψ => (collarVarWaveDt4D S t y φ ψ) ^ 2) t) +
      (τ / 4) *
        (∫ t in a..b, intSpherePhase4D
          (fun t y φ ψ => C.Ω_rot ^ 2 * Real.exp (-2 * t) * (S.vs t y φ ψ) ^ 2) t) +
      (C_p + 1) *
        (∫ t in a..b, intSpherePhase4D
          (fun t y φ ψ => (S.vy_norm t y φ ψ) ^ 2 + (S.vp_norm t y φ ψ) ^ 2) t) ≤
    4 * ∫ t in a..b, intSpherePhase4D
      (fun t y φ ψ => (conjugatedVarSpherePhaseWaveOp4D S τ t y φ ψ) ^ 2) t := by
  have hW4 := weighted_two_sided_varcoeff_sphere_phase_carleman_4d S
    (L_op := conjugatedVarSpherePhaseWaveOp4D S τ)
    (R_1 := fun _ _ _ _ => 0)
    (C_pert := C_p) (τ := τ)
    hab hb0 hCp (continuous_conjugatedVarSpherePhaseWaveOp4D S τ)
    hb_kv hb_om hτ_lin hτ_rot
    (fun _ _ _ _ _ _ _ _ => by simp)
    (fun _ _ _ _ _ _ _ _ => by rw [zero_pow (by decide)]; exact mul_nonneg hCp (by positivity))
  have hrhs_fold :
      (∫ t in a..b, ∫ y in (-1 : ℝ)..1,
        ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ ψ in (0 : ℝ)..(2 * Real.pi),
          (conjugatedVarSpherePhaseWaveOp4D S τ t y φ ψ) ^ 2) =
      ∫ t in a..b, intSpherePhase4D
        (fun t y φ ψ => (conjugatedVarSpherePhaseWaveOp4D S τ t y φ ψ) ^ 2) t :=
    intervalIntegral.integral_congr fun _ _ => rfl
  let c_r : ℝ := (1 / 4 : ℝ) * singularWaveCarlemanRotConst C.Ω_rot * τ ^ (13 / 5 : ℝ)
  let G4 : ℝ → ℝ → ℝ → ℝ → ℝ := fun t y φ ψ =>
    c_r * (S.v t y φ ψ) ^ 2 +
    (τ ^ 2 / 4) * (collarVarWaveDt4D S t y φ ψ) ^ 2 +
    (τ / 4) * C.Ω_rot ^ 2 * Real.exp (-2 * t) * (S.vs t y φ ψ) ^ 2 +
    (C_p + 1) * (S.vy_norm t y φ ψ) ^ 2 +
    (C_p + 1) * (S.vp_norm t y φ ψ) ^ 2
  have hlhs_fold :
      (∫ t in a..b, ∫ y in (-1 : ℝ)..1,
        ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ ψ in (0 : ℝ)..(2 * Real.pi),
          ((1 / 4 : ℝ) * singularWaveCarlemanRotConst C.Ω_rot * τ ^ (13 / 5 : ℝ) *
            (S.v t y φ ψ) ^ 2 +
           (τ ^ 2 / 4) * (collarVarWaveDt4D S t y φ ψ) ^ 2 +
           (τ / 4) * C.Ω_rot ^ 2 * Real.exp (-2 * t) * (S.vs t y φ ψ) ^ 2 +
           (C_p + 1) * (S.vy_norm t y φ ψ) ^ 2 +
           (C_p + 1) * (S.vp_norm t y φ ψ) ^ 2)) =
      ∫ t in a..b, intSpherePhase4D G4 t :=
    intervalIntegral.integral_congr fun _ _ => rfl
  rw [hlhs_fold, hrhs_fold] at hW4
  have hexp_m2_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ => Real.exp (-2 * p.1) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_fst)
  have fv_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ => (S.v p.1 p.2.1 p.2.2.1 p.2.2.2) ^ 2 :=
    S.cont_v.pow 2
  have fDt_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
      (collarVarWaveDt4D S p.1 p.2.1 p.2.2.1 p.2.2.2) ^ 2 :=
    (continuous_collarVarWaveDt4D S).pow 2
  have frot_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
      C.Ω_rot ^ 2 * Real.exp (-2 * p.1) * (S.vs p.1 p.2.1 p.2.2.1 p.2.2.2) ^ 2 :=
    (continuous_const.mul hexp_m2_c).mul (S.cont_vs.pow 2)
  have fang_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
      (S.vy_norm p.1 p.2.1 p.2.2.1 p.2.2.2) ^ 2 + (S.vp_norm p.1 p.2.1 p.2.2.1 p.2.2.2) ^ 2 :=
    (S.cont_vy_norm.pow 2).add (S.cont_vp_norm.pow 2)
  have c1 : Continuous fun p : ℝ × ℝ × ℝ × ℝ => c_r * (S.v p.1 p.2.1 p.2.2.1 p.2.2.2) ^ 2 :=
    continuous_const.mul fv_c
  have c2 : Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
      (τ ^ 2 / 4) * (collarVarWaveDt4D S p.1 p.2.1 p.2.2.1 p.2.2.2) ^ 2 :=
    continuous_const.mul fDt_c
  have c3 : Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
      (τ / 4) * (C.Ω_rot ^ 2 * Real.exp (-2 * p.1) * (S.vs p.1 p.2.1 p.2.2.1 p.2.2.2) ^ 2) :=
    continuous_const.mul frot_c
  have c4 : Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
      (C_p + 1) * ((S.vy_norm p.1 p.2.1 p.2.2.1 p.2.2.2) ^ 2 +
        (S.vp_norm p.1 p.2.1 p.2.2.1 p.2.2.2) ^ 2) :=
    continuous_const.mul fang_c
  have hG4_t : ∀ t : ℝ,
      intSpherePhase4D G4 t =
        c_r * intSpherePhase4D (fun t y φ ψ => (S.v t y φ ψ) ^ 2) t +
        (τ ^ 2 / 4) * intSpherePhase4D (fun t y φ ψ => (collarVarWaveDt4D S t y φ ψ) ^ 2) t +
        (τ / 4) * intSpherePhase4D
          (fun t y φ ψ => C.Ω_rot ^ 2 * Real.exp (-2 * t) * (S.vs t y φ ψ) ^ 2) t +
        (C_p + 1) * intSpherePhase4D
          (fun t y φ ψ => (S.vy_norm t y φ ψ) ^ 2 + (S.vp_norm t y φ ψ) ^ 2) t := fun t => by
    have hrew : G4 = fun t' y φ ψ =>
        ((c_r * (S.v t' y φ ψ) ^ 2 + (τ ^ 2 / 4) * (collarVarWaveDt4D S t' y φ ψ) ^ 2) +
         (τ / 4) * (C.Ω_rot ^ 2 * Real.exp (-2 * t') * (S.vs t' y φ ψ) ^ 2)) +
        (C_p + 1) * ((S.vy_norm t' y φ ψ) ^ 2 + (S.vp_norm t' y φ ψ) ^ 2) := by
      ext; dsimp [G4]; ring
    rw [hrew,
        intSpherePhase4D_add ((c1.add c2).add c3) c4,
        intSpherePhase4D_add (c1.add c2) c3,
        intSpherePhase4D_add c1 c2,
        intSpherePhase4D_const_mul, intSpherePhase4D_const_mul,
        intSpherePhase4D_const_mul, intSpherePhase4D_const_mul]
  simp_rw [hG4_t] at hW4
  have i1 : IntervalIntegrable
      (fun t => c_r * intSpherePhase4D (fun t y φ ψ => (S.v t y φ ψ) ^ 2) t) volume a b :=
    (continuous_const.mul (continuous_intSpherePhase4D fv_c)).intervalIntegrable a b
  have i2 : IntervalIntegrable
      (fun t => (τ ^ 2 / 4) * intSpherePhase4D
        (fun t y φ ψ => (collarVarWaveDt4D S t y φ ψ) ^ 2) t) volume a b :=
    (continuous_const.mul (continuous_intSpherePhase4D fDt_c)).intervalIntegrable a b
  have i3 : IntervalIntegrable
      (fun t => (τ / 4) * intSpherePhase4D
        (fun t y φ ψ => C.Ω_rot ^ 2 * Real.exp (-2 * t) * (S.vs t y φ ψ) ^ 2) t) volume a b :=
    (continuous_const.mul (continuous_intSpherePhase4D frot_c)).intervalIntegrable a b
  have i4 : IntervalIntegrable
      (fun t => (C_p + 1) * intSpherePhase4D
        (fun t y φ ψ => (S.vy_norm t y φ ψ) ^ 2 + (S.vp_norm t y φ ψ) ^ 2) t) volume a b :=
    (continuous_const.mul (continuous_intSpherePhase4D fang_c)).intervalIntegrable a b
  rw [intervalIntegral.integral_add ((i1.add i2).add i3) i4,
      intervalIntegral.integral_add (i1.add i2) i3,
      intervalIntegral.integral_add i1 i2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hW4
  exact hW4

private lemma wave_jet_interior_alg_pure
    {e2 w dt rot wy wp v v_root dt_c vs vy vp q τ : ℝ}
    (hq2 : q ^ 2 ≤ 1)
    (hv : v = e2 * w)
    (hdt_eq : e2 * dt = (dt_c + τ * q * v_root) ^ 2)
    (hv_sq : v = v_root ^ 2)
    (hrot : vs = e2 * rot)
    (hvy : vy = e2 * wy)
    (hvp : vp = e2 * wp) :
    e2 * (w + dt + rot + wy + wp) ≤
      (((1 + 2 * τ ^ 2) * v + 2 * dt_c ^ 2) + vs) + (vy + vp) := by
  have h1 : (dt_c + τ * q * v_root) ^ 2 ≤ 2 * dt_c ^ 2 + 2 * (τ * q * v_root) ^ 2 := by
    nlinarith [sq_nonneg (dt_c - τ * q * v_root)]
  have h2 : (τ * q * v_root) ^ 2 ≤ τ ^ 2 * v := by
    rw [hv_sq]
    have hm := mul_le_mul_of_nonneg_left hq2 (by positivity : 0 ≤ τ ^ 2 * v_root ^ 2)
    linarith [show (τ * q * v_root) ^ 2 = q ^ 2 * (τ ^ 2 * v_root ^ 2) by ring]
  linarith [h1, h2, hv, hdt_eq, hrot, hvy, hvp,
    show e2 * (w + dt + rot + wy + wp) =
      e2 * w + e2 * dt + e2 * rot + e2 * wy + e2 * wp by ring]

private lemma cutoff_varcoeff_wave_jet_interior_le_4d
    {a t₂ b τ t : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    (W : UncutoffVarCoeffSpherePhaseWaveProfile4D b C)
    (ht2_b : t₂ < b) (hb0 : b ≤ 0) (ht : t ∈ Icc (a + 1) t₂) :
    let S := mkWeightedCutoffVarWaveProfile4D W a ht2_b τ
    Real.exp (-2 * τ * carlemanWeightPsi t) *
        intSpherePhase4D (uncutoffVarWaveModeJet4D W) t ≤
      (1 + 2 * τ ^ 2) * intSpherePhase4D (fun t y φ ψ => (S.v t y φ ψ) ^ 2) t +
      2 * intSpherePhase4D (fun t y φ ψ => (collarVarWaveDt4D S t y φ ψ) ^ 2) t +
      intSpherePhase4D
        (fun t y φ ψ => C.Ω_rot ^ 2 * Real.exp (-2 * t) * (S.vs t y φ ψ) ^ 2) t +
      intSpherePhase4D
        (fun t y φ ψ => (S.vy_norm t y φ ψ) ^ 2 + (S.vp_norm t y φ ψ) ^ 2) t := by
  intro S
  have hpχ := twoSidedRadialCutoffC2_properties (a := a) ht2_b
  rcases hpχ.2.2.2.2.2.1 t ht with ⟨hχ1, hχ'0, _⟩
  have ht0 : t ≤ 0 := le_trans ht.2 (le_trans ht2_b.le hb0)
  have hq2_le : (carlemanWeightQ t) ^ 2 ≤ 1 := by
    nlinarith [carlemanWeightQ_ge_half ht0, carlemanWeightQ_le_one t]
  have hexp_sq : (Real.exp (-τ * carlemanWeightPsi t)) ^ 2 =
      Real.exp (-2 * τ * carlemanWeightPsi t) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hPsi_c : Continuous carlemanWeightPsi := by unfold carlemanWeightPsi; fun_prop
  have hexp_m2_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ => Real.exp (-2 * p.1) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_fst)
  have c1 : Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
      (1 + 2 * τ ^ 2) * (S.v p.1 p.2.1 p.2.2.1 p.2.2.2) ^ 2 :=
    continuous_const.mul (S.cont_v.pow 2)
  have c2 : Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
      2 * (collarVarWaveDt4D S p.1 p.2.1 p.2.2.1 p.2.2.2) ^ 2 :=
    continuous_const.mul ((continuous_collarVarWaveDt4D S).pow 2)
  have c3 : Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
      C.Ω_rot ^ 2 * Real.exp (-2 * p.1) * (S.vs p.1 p.2.1 p.2.2.1 p.2.2.2) ^ 2 :=
    (continuous_const.mul hexp_m2_c).mul (S.cont_vs.pow 2)
  have c4 : Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
      (S.vy_norm p.1 p.2.1 p.2.2.1 p.2.2.2) ^ 2 + (S.vp_norm p.1 p.2.1 p.2.2.1 p.2.2.2) ^ 2 :=
    (S.cont_vy_norm.pow 2).add (S.cont_vp_norm.pow 2)
  let RHS4 : ℝ → ℝ → ℝ → ℝ → ℝ := fun t' y φ ψ =>
    (((1 + 2 * τ ^ 2) * (S.v t' y φ ψ) ^ 2 +
      2 * (collarVarWaveDt4D S t' y φ ψ) ^ 2) +
     (C.Ω_rot ^ 2 * Real.exp (-2 * t') * (S.vs t' y φ ψ) ^ 2)) +
    ((S.vy_norm t' y φ ψ) ^ 2 + (S.vp_norm t' y φ ψ) ^ 2)
  have hRHS4_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ => RHS4 p.1 p.2.1 p.2.2.1 p.2.2.2 :=
    ((c1.add c2).add c3).add c4
  have hLHS4_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
      Real.exp (-2 * τ * carlemanWeightPsi p.1) *
        uncutoffVarWaveModeJet4D W p.1 p.2.1 p.2.2.1 p.2.2.2 :=
    ((Real.continuous_exp.comp (continuous_const.mul hPsi_c)).comp continuous_fst).mul
      (continuous_uncutoffVarWaveModeJet4D W)
  have hm : intSpherePhase4D (fun t' y φ ψ =>
      Real.exp (-2 * τ * carlemanWeightPsi t') * uncutoffVarWaveModeJet4D W t' y φ ψ) t ≤
      intSpherePhase4D RHS4 t := by
    refine intSpherePhase4D_mono hLHS4_c hRHS4_c fun y _ => ?_
    refine intPhiPsi4D_mono hLHS4_c hRHS4_c fun φ _ ψ _ => ?_
    have hv_eq : (S.v t y φ ψ) ^ 2 =
        Real.exp (-2 * τ * carlemanWeightPsi t) * (W.w t y φ ψ) ^ 2 := by
      dsimp [S]; rw [mkWeightedCutoffVarWaveProfile4D_v, hχ1, mul_one, mul_pow, hexp_sq]
    have hrot_eq : C.Ω_rot ^ 2 * Real.exp (-2 * t) * (S.vs t y φ ψ) ^ 2 =
        Real.exp (-2 * τ * carlemanWeightPsi t) *
          (C.Ω_rot ^ 2 * Real.exp (-2 * t) * (W.ws t y φ ψ) ^ 2) := by
      dsimp [S]; rw [mkWeightedCutoffVarWaveProfile4D_vs, hχ1, mul_one, mul_pow, hexp_sq]; ring
    have hvy_eq : (S.vy_norm t y φ ψ) ^ 2 =
        Real.exp (-2 * τ * carlemanWeightPsi t) * (W.wy_norm t y φ ψ) ^ 2 := by
      dsimp [S]; rw [mkWeightedCutoffVarWaveProfile4D_vy_norm, hχ1, mul_one, mul_pow, hexp_sq]
    have hvp_eq : (S.vp_norm t y φ ψ) ^ 2 =
        Real.exp (-2 * τ * carlemanWeightPsi t) * (W.wp_norm t y φ ψ) ^ 2 := by
      dsimp [S]; rw [mkWeightedCutoffVarWaveProfile4D_vp_norm, hχ1, mul_one, mul_pow, hexp_sq]
    have hdt_eq : Real.exp (-2 * τ * carlemanWeightPsi t) * (uncutoffVarWaveDt4D W t y φ ψ) ^ 2 =
        (collarVarWaveDt4D S t y φ ψ + τ * carlemanWeightQ t * S.v t y φ ψ) ^ 2 := by
      dsimp [S]
      rw [(mkWeightedCutoffVarWaveProfile4D_conj_eq W a ht2_b τ t y φ ψ).1,
          hχ1, hχ'0, one_mul, zero_mul, add_zero, mul_pow, hexp_sq]
    exact wave_jet_interior_alg_pure (v_root := S.v t y φ ψ)
      hq2_le hv_eq hdt_eq rfl hrot_eq hvy_eq hvp_eq
  rw [intSpherePhase4D_mul_t] at hm
  have hrhs_eq : intSpherePhase4D RHS4 t =
      (1 + 2 * τ ^ 2) * intSpherePhase4D (fun t y φ ψ => (S.v t y φ ψ) ^ 2) t +
      2 * intSpherePhase4D (fun t y φ ψ => (collarVarWaveDt4D S t y φ ψ) ^ 2) t +
      intSpherePhase4D
        (fun t y φ ψ => C.Ω_rot ^ 2 * Real.exp (-2 * t) * (S.vs t y φ ψ) ^ 2) t +
      intSpherePhase4D
        (fun t y φ ψ => (S.vy_norm t y φ ψ) ^ 2 + (S.vp_norm t y φ ψ) ^ 2) t := by
    dsimp [RHS4]
    rw [intSpherePhase4D_add ((c1.add c2).add c3) c4,
        intSpherePhase4D_add (c1.add c2) c3,
        intSpherePhase4D_add c1 c2,
        intSpherePhase4D_const_mul, intSpherePhase4D_const_mul]
  rwa [hrhs_eq] at hm

private lemma cutoff_varcoeff_wave_v_interior_eq_4d
    {a t₂ b τ t : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    (W : UncutoffVarCoeffSpherePhaseWaveProfile4D b C)
    (ht2_b : t₂ < b) (ht : t ∈ Icc (a + 1) t₂) :
    intSpherePhase4D
      (fun t y φ ψ => ((mkWeightedCutoffVarWaveProfile4D W a ht2_b τ).v t y φ ψ) ^ 2) t =
    Real.exp (-2 * τ * carlemanWeightPsi t) *
      intSpherePhase4D (fun t y φ ψ => (W.w t y φ ψ) ^ 2) t := by
  rcases (twoSidedRadialCutoffC2_properties (a := a) ht2_b).2.2.2.2.2.1 t ht with ⟨hχ1, _, _⟩
  have hexp_sq : (Real.exp (-τ * carlemanWeightPsi t)) ^ 2 =
      Real.exp (-2 * τ * carlemanWeightPsi t) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [← intSpherePhase4D_const_mul]
  unfold intSpherePhase4D intPhiPsi4D
  refine intervalIntegral.integral_congr fun y _ =>
    intervalIntegral.integral_congr fun φ _ =>
      intervalIntegral.integral_congr fun ψ _ => ?_
  dsimp only
  rw [mkWeightedCutoffVarWaveProfile4D_v, hχ1, mul_one, mul_pow, hexp_sq]

private lemma cutoff_varcoeff_wave_op_interior_eq_4d
    {a t₂ b τ t : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    (W : UncutoffVarCoeffSpherePhaseWaveProfile4D b C)
    (ht2_b : t₂ < b) (ht : t ∈ Icc (a + 1) t₂) :
    intSpherePhase4D
      (fun t y φ ψ =>
        (conjugatedVarSpherePhaseWaveOp4D
          (mkWeightedCutoffVarWaveProfile4D W a ht2_b τ) τ t y φ ψ) ^ 2) t =
    Real.exp (-2 * τ * carlemanWeightPsi t) *
      intSpherePhase4D (fun t y φ ψ => (physicalVarSpherePhaseWaveOp4D W t y φ ψ) ^ 2) t := by
  rcases (twoSidedRadialCutoffC2_properties (a := a) ht2_b).2.2.2.2.2.1 t ht with
    ⟨hχ1, hχ'0, hχ''0⟩
  have hexp_sq : (Real.exp (-τ * carlemanWeightPsi t)) ^ 2 =
      Real.exp (-2 * τ * carlemanWeightPsi t) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [← intSpherePhase4D_const_mul]
  unfold intSpherePhase4D intPhiPsi4D
  refine intervalIntegral.integral_congr fun y _ =>
    intervalIntegral.integral_congr fun φ _ =>
      intervalIntegral.integral_congr fun ψ _ => ?_
  dsimp only
  rw [(mkWeightedCutoffVarWaveProfile4D_conj_eq W a ht2_b τ t y φ ψ).2,
      hχ1, hχ'0, hχ''0]
  rw [← hexp_sq, ← mul_pow]; congr 1; ring

private lemma cutoff_transport_u_interior_eq_4d
    {a t₂ b τ t : ℝ} (U : UncutoffTransportProfile4D)
    (ht2_b : t₂ < b) (ht : t ∈ Icc (a + 1) t₂) :
    intSpherePhase4D
      (fun t y φ ψ => ((mkWeightedCutoffTransportProfile4D U a ht2_b τ).u t y φ ψ) ^ 2) t =
    Real.exp (-2 * τ * carlemanWeightPsi t) *
      intSpherePhase4D (fun t y φ ψ => (U.u t y φ ψ) ^ 2) t := by
  rcases (twoSidedRadialCutoffC2_properties (a := a) ht2_b).2.2.2.2.2.1 t ht with ⟨hχ1, _, _⟩
  have hexp_sq : (Real.exp (-τ * carlemanWeightPsi t)) ^ 2 =
      Real.exp (-2 * τ * carlemanWeightPsi t) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [← intSpherePhase4D_const_mul]
  unfold intSpherePhase4D intPhiPsi4D
  refine intervalIntegral.integral_congr fun y _ =>
    intervalIntegral.integral_congr fun φ _ =>
      intervalIntegral.integral_congr fun ψ _ => ?_
  dsimp only
  rw [mkWeightedCutoffTransportProfile4D_u, hχ1, mul_one, mul_pow, hexp_sq]

private lemma cutoff_transport_op_interior_eq_4d
    {a t₂ b τ t : ℝ} (U : UncutoffTransportProfile4D)
    (ht2_b : t₂ < b) (ht : t ∈ Icc (a + 1) t₂) :
    intSpherePhase4D
      (fun t y φ ψ =>
        ((mkWeightedCutoffTransportProfile4D U a ht2_b τ).ut t y φ ψ +
          τ * carlemanWeightQ t *
            (mkWeightedCutoffTransportProfile4D U a ht2_b τ).u t y φ ψ) ^ 2) t =
    Real.exp (-2 * τ * carlemanWeightPsi t) *
      intSpherePhase4D (fun t y φ ψ => (U.ut t y φ ψ) ^ 2) t := by
  rcases (twoSidedRadialCutoffC2_properties (a := a) ht2_b).2.2.2.2.2.1 t ht with ⟨hχ1, hχ'0, _⟩
  have hexp_sq : (Real.exp (-τ * carlemanWeightPsi t)) ^ 2 =
      Real.exp (-2 * τ * carlemanWeightPsi t) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [← intSpherePhase4D_const_mul]
  unfold intSpherePhase4D intPhiPsi4D
  refine intervalIntegral.integral_congr fun y _ =>
    intervalIntegral.integral_congr fun φ _ =>
      intervalIntegral.integral_congr fun ψ _ => ?_
  dsimp only
  rw [mkWeightedCutoffTransportProfile4D_conj_eq U a ht2_b τ t y φ ψ, hχ1, hχ'0]
  rw [one_mul, zero_mul, add_zero, mul_pow, hexp_sq]

private lemma cutoff_varcoeff_wave_op_global_le_4d
    {a t₂ b τ t : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    (W : UncutoffVarCoeffSpherePhaseWaveProfile4D b C)
    (ht2_b : t₂ < b) :
    let M_B1 : ℝ := (2 + 2 / (b - t₂)) ^ 2
    let M_B2 : ℝ := (16 + 8 / (b - t₂) + 16 / (b - t₂) ^ 2) ^ 2
    intSpherePhase4D
      (fun t y φ ψ =>
        (conjugatedVarSpherePhaseWaveOp4D
          (mkWeightedCutoffVarWaveProfile4D W a ht2_b τ) τ t y φ ψ) ^ 2) t ≤
    Real.exp (-2 * τ * carlemanWeightPsi t) *
      (3 * intSpherePhase4D
          (fun t y φ ψ => (physicalVarSpherePhaseWaveOp4D W t y φ ψ) ^ 2) t +
       (12 * M_B1) * intSpherePhase4D
          (fun t y φ ψ => (uncutoffVarWaveDt4D W t y φ ψ) ^ 2) t +
       (3 * M_B2) * intSpherePhase4D (fun t y φ ψ => (W.w t y φ ψ) ^ 2) t) := by
  intro M_B1 M_B2
  have hpχ := twoSidedRadialCutoffC2_properties (a := a) ht2_b
  have hbχ := hpχ.2.2.2.2.1 t
  have hdχ := hpχ.2.2.2.2.2.2 t
  have hχ2 : (twoSidedRadialCutoffC2 a t₂ b t) ^ 2 ≤ 1 := by nlinarith [hbχ.1, hbχ.2]
  have hχ'2 : (twoSidedRadialCutoffC2Deriv a t₂ b t) ^ 2 ≤ M_B1 := by
    dsimp [M_B1]; rw [← sq_abs (twoSidedRadialCutoffC2Deriv a t₂ b t)]
    exact pow_le_pow_left₀ (abs_nonneg _) hdχ.1 2
  have hχ''2 : (twoSidedRadialCutoffC2Deriv2 a t₂ b t) ^ 2 ≤ M_B2 := by
    dsimp [M_B2]; rw [← sq_abs (twoSidedRadialCutoffC2Deriv2 a t₂ b t)]
    exact pow_le_pow_left₀ (abs_nonneg _) hdχ.2 2
  have hexp_sq : (Real.exp (-τ * carlemanWeightPsi t)) ^ 2 =
      Real.exp (-2 * τ * carlemanWeightPsi t) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hPsi_c : Continuous carlemanWeightPsi := by unfold carlemanWeightPsi; fun_prop
  have cP : Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
      3 * (physicalVarSpherePhaseWaveOp4D W p.1 p.2.1 p.2.2.1 p.2.2.2) ^ 2 :=
    continuous_const.mul ((continuous_physicalVarSpherePhaseWaveOp4D W).pow 2)
  have cDt : Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
      (12 * M_B1) * (uncutoffVarWaveDt4D W p.1 p.2.1 p.2.2.1 p.2.2.2) ^ 2 :=
    continuous_const.mul ((continuous_uncutoffVarWaveDt4D W).pow 2)
  have cw : Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
      (3 * M_B2) * (W.w p.1 p.2.1 p.2.2.1 p.2.2.2) ^ 2 :=
    continuous_const.mul (W.cont_w.pow 2)
  let Q4 : ℝ → ℝ → ℝ → ℝ → ℝ := fun t' y φ ψ =>
    Real.exp (-2 * τ * carlemanWeightPsi t') *
      ((3 * (physicalVarSpherePhaseWaveOp4D W t' y φ ψ) ^ 2 +
        (12 * M_B1) * (uncutoffVarWaveDt4D W t' y φ ψ) ^ 2) +
       (3 * M_B2) * (W.w t' y φ ψ) ^ 2)
  have hQ4_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ => Q4 p.1 p.2.1 p.2.2.1 p.2.2.2 :=
    ((Real.continuous_exp.comp (continuous_const.mul hPsi_c)).comp continuous_fst).mul
      ((cP.add cDt).add cw)
  have hm : intSpherePhase4D
      (fun t y φ ψ =>
        (conjugatedVarSpherePhaseWaveOp4D
          (mkWeightedCutoffVarWaveProfile4D W a ht2_b τ) τ t y φ ψ) ^ 2) t ≤
      intSpherePhase4D Q4 t := by
    refine intSpherePhase4D_mono
      ((continuous_conjugatedVarSpherePhaseWaveOp4D
        (mkWeightedCutoffVarWaveProfile4D W a ht2_b τ) τ).pow 2)
      hQ4_c fun y _ => ?_
    refine intPhiPsi4D_mono
      ((continuous_conjugatedVarSpherePhaseWaveOp4D
        (mkWeightedCutoffVarWaveProfile4D W a ht2_b τ) τ).pow 2)
      hQ4_c fun φ _ ψ _ => ?_
    dsimp [Q4]
    rw [(mkWeightedCutoffVarWaveProfile4D_conj_eq W a ht2_b τ t y φ ψ).2, mul_pow, hexp_sq]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    set P0 := physicalVarSpherePhaseWaveOp4D W t y φ ψ
    set D0 := uncutoffVarWaveDt4D W t y φ ψ
    set w0 := W.w t y φ ψ
    set c0 := twoSidedRadialCutoffC2 a t₂ b t
    set c1 := twoSidedRadialCutoffC2Deriv a t₂ b t
    set c2 := twoSidedRadialCutoffC2Deriv2 a t₂ b t
    have h3sq : (c0 * P0 + 2 * c1 * D0 + c2 * w0) ^ 2 ≤
        3 * (c0 ^ 2 * P0 ^ 2) + 12 * (c1 ^ 2 * D0 ^ 2) + 3 * (c2 ^ 2 * w0 ^ 2) := by
      nlinarith [sq_nonneg (c0 * P0 - 2 * c1 * D0),
                 sq_nonneg (c0 * P0 - c2 * w0),
                 sq_nonneg (2 * c1 * D0 - c2 * w0)]
    have b1 : 3 * (c0 ^ 2 * P0 ^ 2) ≤ 3 * P0 ^ 2 := by nlinarith [hχ2, sq_nonneg P0]
    have b2 : 12 * (c1 ^ 2 * D0 ^ 2) ≤ (12 * M_B1) * D0 ^ 2 := by nlinarith [hχ'2, sq_nonneg D0]
    have b3 : 3 * (c2 ^ 2 * w0 ^ 2) ≤ (3 * M_B2) * w0 ^ 2 := by nlinarith [hχ''2, sq_nonneg w0]
    linarith only [h3sq, b1, b2, b3]
  have hQ4_eq : intSpherePhase4D Q4 t =
      Real.exp (-2 * τ * carlemanWeightPsi t) *
        (3 * intSpherePhase4D
            (fun t y φ ψ => (physicalVarSpherePhaseWaveOp4D W t y φ ψ) ^ 2) t +
         (12 * M_B1) * intSpherePhase4D
            (fun t y φ ψ => (uncutoffVarWaveDt4D W t y φ ψ) ^ 2) t +
         (3 * M_B2) * intSpherePhase4D (fun t y φ ψ => (W.w t y φ ψ) ^ 2) t) := by
    dsimp [Q4]
    rw [intSpherePhase4D_mul_t,
        intSpherePhase4D_add (cP.add cDt) cw,
        intSpherePhase4D_add cP cDt,
        intSpherePhase4D_const_mul, intSpherePhase4D_const_mul, intSpherePhase4D_const_mul]
  rwa [hQ4_eq] at hm

private lemma cutoff_transport_op_global_le_4d
    {a t₂ b τ t : ℝ} (U : UncutoffTransportProfile4D)
    (ht2_b : t₂ < b) :
    let M_B1 : ℝ := (2 + 2 / (b - t₂)) ^ 2
    intSpherePhase4D
      (fun t y φ ψ =>
        ((mkWeightedCutoffTransportProfile4D U a ht2_b τ).ut t y φ ψ +
          τ * carlemanWeightQ t *
            (mkWeightedCutoffTransportProfile4D U a ht2_b τ).u t y φ ψ) ^ 2) t ≤
    Real.exp (-2 * τ * carlemanWeightPsi t) *
      (2 * intSpherePhase4D (fun t y φ ψ => (U.ut t y φ ψ) ^ 2) t +
       (2 * M_B1) * intSpherePhase4D (fun t y φ ψ => (U.u t y φ ψ) ^ 2) t) := by
  intro M_B1
  have hpχ := twoSidedRadialCutoffC2_properties (a := a) ht2_b
  have hbχ := hpχ.2.2.2.2.1 t
  have hdχ := hpχ.2.2.2.2.2.2 t
  have hχ2 : (twoSidedRadialCutoffC2 a t₂ b t) ^ 2 ≤ 1 := by nlinarith [hbχ.1, hbχ.2]
  have hχ'2 : (twoSidedRadialCutoffC2Deriv a t₂ b t) ^ 2 ≤ M_B1 := by
    dsimp [M_B1]; rw [← sq_abs (twoSidedRadialCutoffC2Deriv a t₂ b t)]
    exact pow_le_pow_left₀ (abs_nonneg _) hdχ.1 2
  have hexp_sq : (Real.exp (-τ * carlemanWeightPsi t)) ^ 2 =
      Real.exp (-2 * τ * carlemanWeightPsi t) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hPsi_c : Continuous carlemanWeightPsi := by unfold carlemanWeightPsi; fun_prop
  have hq_c : Continuous carlemanWeightQ := by unfold carlemanWeightQ; fun_prop
  have cut_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ => 2 * (U.ut p.1 p.2.1 p.2.2.1 p.2.2.2) ^ 2 :=
    continuous_const.mul (U.cont_ut.pow 2)
  have cu_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
      (2 * M_B1) * (U.u p.1 p.2.1 p.2.2.1 p.2.2.2) ^ 2 :=
    continuous_const.mul (U.cont_u.pow 2)
  let Q4U : ℝ → ℝ → ℝ → ℝ → ℝ := fun t' y φ ψ =>
    Real.exp (-2 * τ * carlemanWeightPsi t') *
      (2 * (U.ut t' y φ ψ) ^ 2 + (2 * M_B1) * (U.u t' y φ ψ) ^ 2)
  have hQ4U_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ => Q4U p.1 p.2.1 p.2.2.1 p.2.2.2 :=
    ((Real.continuous_exp.comp (continuous_const.mul hPsi_c)).comp continuous_fst).mul
      (cut_c.add cu_c)
  let PU := mkWeightedCutoffTransportProfile4D U a ht2_b τ
  have hm : intSpherePhase4D
      (fun t y φ ψ => (PU.ut t y φ ψ + τ * carlemanWeightQ t * PU.u t y φ ψ) ^ 2) t ≤
      intSpherePhase4D Q4U t := by
    refine intSpherePhase4D_mono
      ((PU.cont_ut.add ((continuous_const.mul (hq_c.comp continuous_fst)).mul PU.cont_u)).pow 2)
      hQ4U_c fun y _ => ?_
    refine intPhiPsi4D_mono
      ((PU.cont_ut.add ((continuous_const.mul (hq_c.comp continuous_fst)).mul PU.cont_u)).pow 2)
      hQ4U_c fun φ _ ψ _ => ?_
    dsimp [PU, Q4U]
    rw [mkWeightedCutoffTransportProfile4D_conj_eq U a ht2_b τ t y φ ψ, mul_pow, hexp_sq]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    set ut0 := U.ut t y φ ψ
    set u0 := U.u t y φ ψ
    set c0 := twoSidedRadialCutoffC2 a t₂ b t
    set c1 := twoSidedRadialCutoffC2Deriv a t₂ b t
    have h2sq : (c0 * ut0 + c1 * u0) ^ 2 ≤ 2 * (c0 ^ 2 * ut0 ^ 2) + 2 * (c1 ^ 2 * u0 ^ 2) := by
      nlinarith [sq_nonneg (c0 * ut0 - c1 * u0)]
    have b1 : 2 * (c0 ^ 2 * ut0 ^ 2) ≤ 2 * ut0 ^ 2 := by nlinarith [hχ2, sq_nonneg ut0]
    have b2 : 2 * (c1 ^ 2 * u0 ^ 2) ≤ (2 * M_B1) * u0 ^ 2 := by nlinarith [hχ'2, sq_nonneg u0]
    linarith only [h2sq, b1, b2]
  have hQ4U_eq : intSpherePhase4D Q4U t =
      Real.exp (-2 * τ * carlemanWeightPsi t) *
        (2 * intSpherePhase4D (fun t y φ ψ => (U.ut t y φ ψ) ^ 2) t +
         (2 * M_B1) * intSpherePhase4D (fun t y φ ψ => (U.u t y φ ψ) ^ 2) t) := by
    dsimp [Q4U]
    rw [intSpherePhase4D_mul_t, intSpherePhase4D_add cut_c cu_c,
        intSpherePhase4D_const_mul, intSpherePhase4D_const_mul]
  rwa [hQ4U_eq] at hm

private lemma coupled_varcoeff_wave_transport_cutoff_step_4d
    {a t₀ t_star t₂ b : ℝ} {NW NU : ℕ}
    {C : VarCoeffSphereWaveCoeffs b}
    (W : Fin NW → UncutoffVarCoeffSpherePhaseWaveProfile4D b C)
    (U : Fin NU → UncutoffTransportProfile4D)
    {C_WW C_WU C_UW τ C_tot : ℝ}
    (ha_t0 : a + 1 ≤ t₀) (ht0_ts : t₀ < t_star) (hts_t2 : t_star < t₂)
    (ht2_b : t₂ < b) (hb0 : b ≤ 0)
    (hCWW : 0 ≤ C_WW) (hCWU : 0 ≤ C_WU) (hCUW : 0 ≤ C_UW)
    (hb_kv : Real.exp (b / 2) ≤ 1 / (1024 * C.K_var ^ 3))
    (hb_om : Real.exp (b / 2) ≤ |C.Ω_rot| / (1024 * (1 + |C.Ω_rot|) * (C.K₀ + C.K_var ^ 2)))
    (hτ_lin : 64 * (64 * (16 * (NW : ℝ) * C_WW + 1)) + 256 ≤ τ)
    (hτ_rot2 :
      (2 * ((2 * (64 * (16 * (NW : ℝ) * C_WW + 1)) + 16 * (16 * (NW : ℝ) * C_WW) + 4) +
            ((64 * (16 * (NW : ℝ) * C_WW + 1)) ^ 2 + 16 * (16 * (NW : ℝ) * C_WW) + 16))) *
        τ ^ 2 ≤
      ((1 / 4 : ℝ) * singularWaveCarlemanRotConst C.Ω_rot) * τ ^ (13 / 5 : ℝ))
    (hτ_coup : 8 * (8 * ((NU : ℝ) + 1) * (C_UW + 1)) * (4 * (NW : ℝ) * C_WU + 1) ≤ τ)
    (h_wave_int_le : ∀ i : Fin NW, ∀ t ≤ b, ∀ y ∈ Ioo (-1 : ℝ) 1,
      intPhiPsi4D (fun t y φ ψ => (physicalVarSpherePhaseWaveOp4D (W i) t y φ ψ) ^ 2) t y ≤
        C_WU * (∑ j : Fin NU, intPhiPsi4D (fun t y φ ψ => ((U j).u t y φ ψ) ^ 2) t y) +
        C_WW * (∑ k : Fin NW, intPhiPsi4D (uncutoffVarWaveModeJet4D (W k)) t y))
    (h_trans_int_le : ∀ j : Fin NU, ∀ t ≤ b, ∀ y ∈ Ioo (-1 : ℝ) 1,
      intPhiPsi4D (fun t y φ ψ => ((U j).ut t y φ ψ) ^ 2) t y ≤
        C_UW * intPhiPsi4D (uncutoffVarSystemJetDensity4D W U) t y)
    (hC_tot :
      let M_scale : ℝ := 8 * ((NU : ℝ) + 1) * (C_UW + 1)
      let c_rot : ℝ := (1 / 4 : ℝ) * singularWaveCarlemanRotConst C.Ω_rot
      let c₀ : ℝ := min (c_rot / 2) (1 / (8 * M_scale))
      let M_B1 : ℝ := (2 + 2 / (b - t₂)) ^ 2
      let M_B2 : ℝ := (16 + 8 / (b - t₂) + 16 / (b - t₂) ^ 2) ^ 2
      let K_W_cut : ℝ := 3 * (C_WU + C_WW + 1) + 12 * M_B1 + 3 * M_B2
      let K_U_cut : ℝ := 2 * (C_UW + 1) + 2 * M_B1
      C_tot = (4 * (NW : ℝ) * K_W_cut + ((NU : ℝ) / M_scale) * K_U_cut) / c₀) :
    (∫ t in t₀..t_star,
      Real.exp (-2 * τ * carlemanWeightPsi t) *
        ((∑ i : Fin NW, intSpherePhase4D (fun t y φ ψ => ((W i).w t y φ ψ) ^ 2) t) +
         (∑ j : Fin NU, intSpherePhase4D (fun t y φ ψ => ((U j).u t y φ ψ) ^ 2) t))) ≤
      (1 + τ ^ 2) *
        (C_tot * ∫ t in t₂..b, intSpherePhase4D (uncutoffVarSystemJetDensity4D W U) t) *
        Real.exp (-2 * τ * carlemanWeightPsi t₂) +
      Real.exp (-2 * τ * carlemanWeightPsi a) *
        (C_tot * ∫ t in a..(a + 1), intSpherePhase4D (uncutoffVarSystemJetDensity4D W U) t) := by
  let M_scale : ℝ := 8 * ((NU : ℝ) + 1) * (C_UW + 1)
  let c_rot : ℝ := (1 / 4 : ℝ) * singularWaveCarlemanRotConst C.Ω_rot
  let c₀ : ℝ := min (c_rot / 2) (1 / (8 * M_scale))
  let M_B1 : ℝ := (2 + 2 / (b - t₂)) ^ 2
  let M_B2 : ℝ := (16 + 8 / (b - t₂) + 16 / (b - t₂) ^ 2) ^ 2
  let K_W_cut : ℝ := 3 * (C_WU + C_WW + 1) + 12 * M_B1 + 3 * M_B2
  let K_U_cut : ℝ := 2 * (C_UW + 1) + 2 * M_B1
  let D_int : ℝ → ℝ := intSpherePhase4D (uncutoffVarSystemJetDensity4D W U)
  let EW : Fin NW → ℝ → ℝ :=
    fun i => intSpherePhase4D (fun t y φ ψ => ((W i).w t y φ ψ) ^ 2)
  let EU : Fin NU → ℝ → ℝ :=
    fun j => intSpherePhase4D (fun t y φ ψ => ((U j).u t y φ ψ) ^ 2)
  let DW : Fin NW → ℝ → ℝ :=
    fun i => intSpherePhase4D (uncutoffVarWaveModeJet4D (W i))
  let E : ℝ → ℝ := fun t => (∑ i : Fin NW, EW i t) + (∑ j : Fin NU, EU j t)
  have hC_tot_eq : C_tot = (4 * (NW : ℝ) * K_W_cut + ((NU : ℝ) / M_scale) * K_U_cut) / c₀ := hC_tot
  let C_p : ℝ := 16 * (NW : ℝ) * C_WW
  have hCp : 0 ≤ C_p := by dsimp [C_p]; positivity
  have ha_b : a ≤ b := by linarith
  have ha1_t2 : a + 1 ≤ t₂ := by linarith
  have hτ_ge8 : 8 ≤ τ := by
    have hnn : 0 ≤ 64 * (64 * C_p) := by positivity
    dsimp [C_p] at hnn; linarith only [hτ_lin, hnn]
  have hτ_ge1 : 1 ≤ τ := by linarith only [hτ_ge8]
  have hτ_pos : 0 < τ := by linarith only [hτ_ge8]
  have hM_pos : 0 < M_scale := by dsimp [M_scale]; positivity
  have hc_rot_pos : 0 < c_rot := by
    dsimp [c_rot]; exact mul_pos (by norm_num) (singularWaveCarlemanRotConst_pos C.hΩ)
  have hc₀_pos : 0 < c₀ := lt_min (by positivity) (by positivity)
  have hKW_nn : 0 ≤ K_W_cut := by dsimp [K_W_cut, M_B1, M_B2]; positivity
  have hKU_nn : 0 ≤ K_U_cut := by dsimp [K_U_cut, M_B1]; positivity
  have hCtot_nn : 0 ≤ C_tot := by rw [hC_tot_eq]; positivity
  let gv : Fin NW → ℝ → ℝ := fun i =>
    intSpherePhase4D
      (fun t y φ ψ => ((mkWeightedCutoffVarWaveProfile4D (W i) a ht2_b τ).v t y φ ψ) ^ 2)
  let gDt : Fin NW → ℝ → ℝ := fun i =>
    intSpherePhase4D
      (fun t y φ ψ =>
        (collarVarWaveDt4D (mkWeightedCutoffVarWaveProfile4D (W i) a ht2_b τ) t y φ ψ) ^ 2)
  let grot : Fin NW → ℝ → ℝ := fun i =>
    intSpherePhase4D
      (fun t y φ ψ =>
        C.Ω_rot ^ 2 * Real.exp (-2 * t) *
          ((mkWeightedCutoffVarWaveProfile4D (W i) a ht2_b τ).vs t y φ ψ) ^ 2)
  let gang : Fin NW → ℝ → ℝ := fun i =>
    intSpherePhase4D
      (fun t y φ ψ =>
        ((mkWeightedCutoffVarWaveProfile4D (W i) a ht2_b τ).vy_norm t y φ ψ) ^ 2 +
        ((mkWeightedCutoffVarWaveProfile4D (W i) a ht2_b τ).vp_norm t y φ ψ) ^ 2)
  let gLop : Fin NW → ℝ → ℝ := fun i =>
    intSpherePhase4D
      (fun t y φ ψ =>
        (conjugatedVarSpherePhaseWaveOp4D
          (mkWeightedCutoffVarWaveProfile4D (W i) a ht2_b τ) τ t y φ ψ) ^ 2)
  let gu : Fin NU → ℝ → ℝ := fun j =>
    intSpherePhase4D
      (fun t y φ ψ => ((mkWeightedCutoffTransportProfile4D (U j) a ht2_b τ).u t y φ ψ) ^ 2)
  let gLut : Fin NU → ℝ → ℝ := fun j =>
    intSpherePhase4D
      (fun t y φ ψ =>
        ((mkWeightedCutoffTransportProfile4D (U j) a ht2_b τ).ut t y φ ψ +
          τ * carlemanWeightQ t *
            (mkWeightedCutoffTransportProfile4D (U j) a ht2_b τ).u t y φ ψ) ^ 2)
  have hEW_c : ∀ i, Continuous (EW i) :=
    fun i => continuous_intSpherePhase4D ((W i).cont_w.pow 2)
  have hEU_c : ∀ j, Continuous (EU j) :=
    fun j => continuous_intSpherePhase4D ((U j).cont_u.pow 2)
  have hDint_c : Continuous D_int :=
    continuous_intSpherePhase4D (continuous_uncutoffVarSystemJetDensity4D W U)
  have hexp_m2_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ => Real.exp (-2 * p.1) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_fst)
  have hq_c : Continuous carlemanWeightQ := by unfold carlemanWeightQ; fun_prop
  have hgv_c : ∀ i, Continuous (gv i) := fun i =>
    continuous_intSpherePhase4D
      ((mkWeightedCutoffVarWaveProfile4D (W i) a ht2_b τ).cont_v.pow 2)
  have hgDt_c : ∀ i, Continuous (gDt i) := fun i =>
    continuous_intSpherePhase4D
      ((continuous_collarVarWaveDt4D (mkWeightedCutoffVarWaveProfile4D (W i) a ht2_b τ)).pow 2)
  have hgrot_c : ∀ i, Continuous (grot i) := fun i =>
    continuous_intSpherePhase4D
      ((continuous_const.mul hexp_m2_c).mul
        ((mkWeightedCutoffVarWaveProfile4D (W i) a ht2_b τ).cont_vs.pow 2))
  have hgang_c : ∀ i, Continuous (gang i) := fun i =>
    continuous_intSpherePhase4D
      (((mkWeightedCutoffVarWaveProfile4D (W i) a ht2_b τ).cont_vy_norm.pow 2).add
        ((mkWeightedCutoffVarWaveProfile4D (W i) a ht2_b τ).cont_vp_norm.pow 2))
  have hgLop_c : ∀ i, Continuous (gLop i) := fun i =>
    continuous_intSpherePhase4D
      ((continuous_conjugatedVarSpherePhaseWaveOp4D
        (mkWeightedCutoffVarWaveProfile4D (W i) a ht2_b τ) τ).pow 2)
  have hgu_c : ∀ j, Continuous (gu j) := fun j =>
    continuous_intSpherePhase4D
      ((mkWeightedCutoffTransportProfile4D (U j) a ht2_b τ).cont_u.pow 2)
  have hgLut_c : ∀ j, Continuous (gLut j) := fun j =>
    continuous_intSpherePhase4D
      (((mkWeightedCutoffTransportProfile4D (U j) a ht2_b τ).cont_ut.add
        ((continuous_const.mul (hq_c.comp continuous_fst)).mul
          (mkWeightedCutoffTransportProfile4D (U j) a ht2_b τ).cont_u)).pow 2)
  have hgv_nn : ∀ i t, 0 ≤ gv i t :=
    fun _ _ => intSpherePhase4D_nonneg fun _ _ _ _ _ _ => sq_nonneg _
  have hgDt_nn : ∀ i t, 0 ≤ gDt i t :=
    fun _ _ => intSpherePhase4D_nonneg fun _ _ _ _ _ _ => sq_nonneg _
  have hgrot_nn : ∀ i t, 0 ≤ grot i t :=
    fun _ _ => intSpherePhase4D_nonneg fun _ _ _ _ _ _ => by positivity
  have hgang_nn : ∀ i t, 0 ≤ gang i t :=
    fun _ _ => intSpherePhase4D_nonneg fun _ _ _ _ _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hgu_nn : ∀ j t, 0 ≤ gu j t :=
    fun _ _ => intSpherePhase4D_nonneg fun _ _ _ _ _ _ => sq_nonneg _
  have hEU_nn : ∀ j t, 0 ≤ EU j t :=
    fun _ _ => intSpherePhase4D_nonneg fun _ _ _ _ _ _ => sq_nonneg _
  have hDint_nn : ∀ t, 0 ≤ D_int t := fun t =>
    (uncutoffVarSystemJetDensity4D_int_pieces W U t).1
  let Iv : Fin NW → ℝ := fun i => ∫ t in a..b, gv i t
  let IDt : Fin NW → ℝ := fun i => ∫ t in a..b, gDt i t
  let Irot : Fin NW → ℝ := fun i => ∫ t in a..b, grot i t
  let Iang : Fin NW → ℝ := fun i => ∫ t in a..b, gang i t
  let ILop : Fin NW → ℝ := fun i => ∫ t in a..b, gLop i t
  let Iu : Fin NU → ℝ := fun j => ∫ t in a..b, gu j t
  let ILut : Fin NU → ℝ := fun j => ∫ t in a..b, gLut j t
  have hIv_nn : 0 ≤ ∑ i, Iv i :=
    Finset.sum_nonneg fun i _ => intervalIntegral.integral_nonneg ha_b fun t _ => hgv_nn i t
  have hIDt_nn : 0 ≤ ∑ i, IDt i :=
    Finset.sum_nonneg fun i _ => intervalIntegral.integral_nonneg ha_b fun t _ => hgDt_nn i t
  have hIrot_nn : 0 ≤ ∑ i, Irot i :=
    Finset.sum_nonneg fun i _ => intervalIntegral.integral_nonneg ha_b fun t _ => hgrot_nn i t
  have hIang_nn : 0 ≤ ∑ i, Iang i :=
    Finset.sum_nonneg fun i _ => intervalIntegral.integral_nonneg ha_b fun t _ => hgang_nn i t
  have hIu_nn : 0 ≤ ∑ j, Iu j :=
    Finset.sum_nonneg fun j _ => intervalIntegral.integral_nonneg ha_b fun t _ => hgu_nn j t
  -- 1. Summed wave and transport Carleman inequalities
  have hτ_rot1 :
      ((2 * (64 * (C_p + 1)) + 16 * C_p + 4) +
       ((64 * (C_p + 1)) ^ 2 + 16 * C_p + 16)) * τ ^ 2 ≤
      (1 / 4 : ℝ) * singularWaveCarlemanRotConst C.Ω_rot * τ ^ (13 / 5 : ℝ) := by
    have hnn : 0 ≤ ((2 * (64 * (C_p + 1)) + 16 * C_p + 4) +
        ((64 * (C_p + 1)) ^ 2 + 16 * C_p + 16)) * τ ^ 2 := by positivity
    dsimp [C_p] at hnn ⊢
    linarith only [hτ_rot2, hnn]
  have hWave_sum :
      c_rot * τ ^ (13 / 5 : ℝ) * (∑ i, Iv i) +
        (τ ^ 2 / 4) * (∑ i, IDt i) +
        (τ / 4) * (∑ i, Irot i) +
        (C_p + 1) * (∑ i, Iang i) ≤
      4 * (∑ i, ILop i) := by
    have hs := Finset.sum_le_sum (s := (univ : Finset (Fin NW))) fun i _ =>
      single_varcoeff_wave_carleman_1d_4d
        (mkWeightedCutoffVarWaveProfile4D (W i) a ht2_b τ)
        ha_b hb0 hCp hb_kv hb_om hτ_lin hτ_rot1
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
    exact hs
  have hTrans_sum : (τ ^ 2 / 4) * (∑ j, Iu j) ≤ ∑ j, ILut j := by
    have hs := Finset.sum_le_sum (s := (univ : Finset (Fin NU))) fun j _ =>
      weighted_radial_ode_carleman_4d
        (mkWeightedCutoffTransportProfile4D (U j) a ht2_b τ) ha_b hb0 hτ_pos
    rwa [← Finset.mul_sum] at hs
  -- 2. Physical PDE bounds integrated over y ∈ [-1, 1] for all t ≤ b
  have cont_y_intPhiPsi : ∀ {F : ℝ → ℝ → ℝ → ℝ → ℝ},
      (Continuous fun p : ℝ × ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2.1 p.2.2.2) →
      ∀ t : ℝ, Continuous fun y : ℝ => intPhiPsi4D F t y := fun hF t =>
    (continuous_intPhiPsi4D hF).comp (continuous_const.prodMk continuous_id)
  have hP_wave_t : ∀ i : Fin NW, ∀ t ≤ b,
      intSpherePhase4D (fun t y φ ψ => (physicalVarSpherePhaseWaveOp4D (W i) t y φ ψ) ^ 2) t ≤
        C_WU * (∑ j, EU j t) + C_WW * (∑ k, DW k t) := by
    intro i t ht
    have hPop2_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
        (physicalVarSpherePhaseWaveOp4D (W i) p.1 p.2.1 p.2.2.1 p.2.2.2) ^ 2 :=
      (continuous_physicalVarSpherePhaseWaveOp4D (W i)).pow 2
    have hU2_c : ∀ j : Fin NU, Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
        ((U j).u p.1 p.2.1 p.2.2.1 p.2.2.2) ^ 2 := fun j => (U j).cont_u.pow 2
    have hL_y := cont_y_intPhiPsi
      (F := fun t y φ ψ => (physicalVarSpherePhaseWaveOp4D (W i) t y φ ψ) ^ 2) hPop2_c t
    have hR_y : Continuous fun y =>
        C_WU * (∑ j : Fin NU, intPhiPsi4D (fun t y φ ψ => ((U j).u t y φ ψ) ^ 2) t y) +
        C_WW * (∑ k : Fin NW, intPhiPsi4D (uncutoffVarWaveModeJet4D (W k)) t y) :=
      (continuous_const.mul (continuous_finsetSum univ fun j _ =>
        cont_y_intPhiPsi (F := fun t y φ ψ => ((U j).u t y φ ψ) ^ 2) (hU2_c j) t)).add
      (continuous_const.mul (continuous_finsetSum univ fun k _ =>
        cont_y_intPhiPsi (continuous_uncutoffVarWaveModeJet4D (W k)) t))
    have hle_icc := le_on_Icc_of_le_on_Ioo_continuous hL_y hR_y (h_wave_int_le i t ht)
    have hm := integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
      (hL_y.intervalIntegrable (μ := volume) _ _) (hR_y.intervalIntegrable (μ := volume) _ _) hle_icc
    have hrhs_eq :
        (∫ y in (-1 : ℝ)..1,
          (C_WU * (∑ j : Fin NU, intPhiPsi4D (fun t y φ ψ => ((U j).u t y φ ψ) ^ 2) t y) +
           C_WW * (∑ k : Fin NW, intPhiPsi4D (uncutoffVarWaveModeJet4D (W k)) t y))) =
        C_WU * (∑ j, EU j t) + C_WW * (∑ k, DW k t) := by
      have cU_y : ∀ j : Fin NU, Continuous fun y =>
          intPhiPsi4D (fun t y φ ψ => ((U j).u t y φ ψ) ^ 2) t y := fun j =>
        cont_y_intPhiPsi (F := fun t y φ ψ => ((U j).u t y φ ψ) ^ 2) (hU2_c j) t
      have cW_y : ∀ k : Fin NW, Continuous fun y =>
          intPhiPsi4D (uncutoffVarWaveModeJet4D (W k)) t y := fun k =>
        cont_y_intPhiPsi (continuous_uncutoffVarWaveModeJet4D (W k)) t
      have iU_y : IntervalIntegrable
          (fun y => C_WU * (∑ j : Fin NU,
            intPhiPsi4D (fun t y φ ψ => ((U j).u t y φ ψ) ^ 2) t y)) volume (-1) 1 :=
        (continuous_const.mul (continuous_finsetSum univ fun j _ => cU_y j)).intervalIntegrable
          (-1) 1
      have iW_y : IntervalIntegrable
          (fun y => C_WW * (∑ k : Fin NW,
            intPhiPsi4D (uncutoffVarWaveModeJet4D (W k)) t y)) volume (-1) 1 :=
        (continuous_const.mul (continuous_finsetSum univ fun k _ => cW_y k)).intervalIntegrable
          (-1) 1
      rw [intervalIntegral.integral_add iU_y iW_y,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_finsetSum (fun j _ => (cU_y j).intervalIntegrable (-1) 1),
          intervalIntegral.integral_finsetSum (fun k _ => (cW_y k).intervalIntegrable (-1) 1)]
      rfl
    rwa [hrhs_eq] at hm
  have hP_trans_t : ∀ j : Fin NU, ∀ t ≤ b,
      intSpherePhase4D (fun t y φ ψ => ((U j).ut t y φ ψ) ^ 2) t ≤ C_UW * D_int t := by
    intro j t ht
    have hUt2_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
        ((U j).ut p.1 p.2.1 p.2.2.1 p.2.2.2) ^ 2 := (U j).cont_ut.pow 2
    have hL_y := cont_y_intPhiPsi
      (F := fun t y φ ψ => ((U j).ut t y φ ψ) ^ 2) hUt2_c t
    have hR_y : Continuous fun y =>
        C_UW * intPhiPsi4D (uncutoffVarSystemJetDensity4D W U) t y :=
      continuous_const.mul (cont_y_intPhiPsi (continuous_uncutoffVarSystemJetDensity4D W U) t)
    have hle_icc := le_on_Icc_of_le_on_Ioo_continuous hL_y hR_y (h_trans_int_le j t ht)
    have hm := integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
      (hL_y.intervalIntegrable (μ := volume) _ _) (hR_y.intervalIntegrable (μ := volume) _ _) hle_icc
    rwa [intervalIntegral.integral_const_mul] at hm
  -- 3. Cutoff and interior bounds in 1D t
  let E_exp2 : ℝ → ℝ := fun t => Real.exp (-2 * τ * carlemanWeightPsi t)
  have hPsi_c : Continuous carlemanWeightPsi := by unfold carlemanWeightPsi; fun_prop
  have hEexp2_c : Continuous E_exp2 := Real.continuous_exp.comp (continuous_const.mul hPsi_c)
  have hgLop_cut_le : ∀ i : Fin NW, ∀ t ≤ b,
      gLop i t ≤ K_W_cut * (E_exp2 t * D_int t) := by
    intro i t ht
    have hm := cutoff_varcoeff_wave_op_global_le_4d (a := a) (τ := τ) (t := t) (W i) ht2_b
    rcases uncutoffVarSystemJetDensity4D_int_pieces W U t with ⟨hD_nn, hD_split, hW_pc, _⟩
    have hP_ub :
        intSpherePhase4D
          (fun t' y φ ψ => (physicalVarSpherePhaseWaveOp4D (W i) t' y φ ψ) ^ 2) t ≤
        (C_WU + C_WW + 1) * D_int t := by
      have hp := hP_wave_t i t ht
      have hsumU_nn : 0 ≤ ∑ j, EU j t := Finset.sum_nonneg fun j _ => hEU_nn j t
      have hsumW_nn : 0 ≤ ∑ k, DW k t := Finset.sum_nonneg fun k _ =>
        intSpherePhase4D_nonneg fun _ _ _ _ _ _ => uncutoffVarWaveModeJet4D_nonneg (W k) _ _ _ _
      have hmU := mul_le_mul_of_nonneg_left (by linarith only [hD_split, hsumW_nn] :
        ∑ j, EU j t ≤ D_int t) hCWU
      have hmW := mul_le_mul_of_nonneg_left (by linarith only [hD_split, hsumU_nn] :
        ∑ k, DW k t ≤ D_int t) hCWW
      linarith only [hp, hmU, hmW, hD_nn]
    have hB1_nn : 0 ≤ 12 * M_B1 := by dsimp [M_B1]; positivity
    have hB2_nn : 0 ≤ 3 * M_B2 := by dsimp [M_B2]; positivity
    have m1 := mul_le_mul_of_nonneg_left hP_ub (by norm_num : (0 : ℝ) ≤ 3)
    have m2 := mul_le_mul_of_nonneg_left (hW_pc i).2.1 hB1_nn
    have m3 := mul_le_mul_of_nonneg_left (hW_pc i).1 hB2_nn
    have hinner :
        3 * intSpherePhase4D
            (fun t' y φ ψ => (physicalVarSpherePhaseWaveOp4D (W i) t' y φ ψ) ^ 2) t +
          (12 * M_B1) * intSpherePhase4D
            (fun t' y φ ψ => (uncutoffVarWaveDt4D (W i) t' y φ ψ) ^ 2) t +
          (3 * M_B2) * EW i t ≤
        K_W_cut * D_int t := by
      dsimp [K_W_cut, EW]; linarith only [m1, m2, m3]
    have hm_exp := mul_le_mul_of_nonneg_left hinner (Real.exp_pos (-2 * τ * carlemanWeightPsi t)).le
    dsimp [gLop, E_exp2, M_B1, M_B2] at hm hm_exp ⊢
    linarith only [hm, hm_exp,
      show Real.exp (-2 * τ * carlemanWeightPsi t) * (K_W_cut * D_int t) =
        K_W_cut * (Real.exp (-2 * τ * carlemanWeightPsi t) * D_int t) by ring]
  have hgLut_cut_le : ∀ j : Fin NU, ∀ t ≤ b,
      gLut j t ≤ K_U_cut * (E_exp2 t * D_int t) := by
    intro j t ht
    have hm := cutoff_transport_op_global_le_4d (a := a) (τ := τ) (t := t) (U j) ht2_b
    rcases uncutoffVarSystemJetDensity4D_int_pieces W U t with ⟨hD_nn, _, _, hU_pc⟩
    have hB1_nn : 0 ≤ 2 * M_B1 := by dsimp [M_B1]; positivity
    have m1 := mul_le_mul_of_nonneg_left (hP_trans_t j t ht) (by norm_num : (0 : ℝ) ≤ 2)
    have m2 := mul_le_mul_of_nonneg_left (hU_pc j) hB1_nn
    have hinner :
        2 * intSpherePhase4D (fun t' y φ ψ => ((U j).ut t' y φ ψ) ^ 2) t +
          (2 * M_B1) * EU j t ≤ K_U_cut * D_int t := by
      dsimp [K_U_cut, EU]; linarith only [m1, m2, hD_nn]
    have hm_exp := mul_le_mul_of_nonneg_left hinner (Real.exp_pos (-2 * τ * carlemanWeightPsi t)).le
    dsimp [gLut, E_exp2, M_B1] at hm hm_exp ⊢
    linarith only [hm, hm_exp,
      show Real.exp (-2 * τ * carlemanWeightPsi t) * (K_U_cut * D_int t) =
        K_U_cut * (Real.exp (-2 * τ * carlemanWeightPsi t) * D_int t) by ring]
  let gW_mode : Fin NW → ℝ → ℝ := fun k t =>
    (1 + 2 * τ ^ 2) * gv k t + 2 * gDt k t + grot k t + gang k t
  have hgW_mode_c : ∀ k, Continuous (gW_mode k) := fun k =>
    (((continuous_const.mul (hgv_c k)).add (continuous_const.mul (hgDt_c k))).add
      (hgrot_c k)).add (hgang_c k)
  have hgW_mode_nn : ∀ k t, 0 ≤ gW_mode k t := fun k t => by
    dsimp [gW_mode]
    have h1 := hgv_nn k t; have h2 := hgDt_nn k t
    have h3 := hgrot_nn k t; have h4 := hgang_nn k t
    positivity
  have hgW_mode_int_ab : ∀ k : Fin NW,
      (∫ t in a..b, gW_mode k t) =
        (1 + 2 * τ ^ 2) * Iv k + 2 * IDt k + Irot k + Iang k := fun k => by
    dsimp [gW_mode]
    have i1 : IntervalIntegrable (fun t => (1 + 2 * τ ^ 2) * gv k t) volume a b :=
      (continuous_const.mul (hgv_c k)).intervalIntegrable a b
    have i2 : IntervalIntegrable (fun t => 2 * gDt k t) volume a b :=
      (continuous_const.mul (hgDt_c k)).intervalIntegrable a b
    have i3 : IntervalIntegrable (grot k) volume a b := (hgrot_c k).intervalIntegrable a b
    have i4 : IntervalIntegrable (gang k) volume a b := (hgang_c k).intervalIntegrable a b
    rw [intervalIntegral.integral_add ((i1.add i2).add i3) i4,
        intervalIntegral.integral_add (i1.add i2) i3,
        intervalIntegral.integral_add i1 i2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hILop_int : ∀ i : Fin NW,
      (∫ t in (a + 1)..t₂, gLop i t) ≤
        C_WU * (∑ j, Iu j) +
        C_WW * ((1 + 2 * τ ^ 2) * (∑ k, Iv k) + 2 * (∑ k, IDt k) +
          (∑ k, Irot k) + (∑ k, Iang k)) := by
    intro i
    let rhs_t : ℝ → ℝ := fun t => C_WU * (∑ j, gu j t) + C_WW * (∑ k, gW_mode k t)
    have hrhs_c : Continuous rhs_t :=
      (continuous_const.mul (continuous_finsetSum univ fun j _ => hgu_c j)).add
        (continuous_const.mul (continuous_finsetSum univ fun k _ => hgW_mode_c k))
    have hrhs_nn : ∀ t, 0 ≤ rhs_t t := fun t =>
      add_nonneg (mul_nonneg hCWU (Finset.sum_nonneg fun j _ => hgu_nn j t))
        (mul_nonneg hCWW (Finset.sum_nonneg fun k _ => hgW_mode_nn k t))
    have hpt : ∀ t ∈ Icc (a + 1) t₂, gLop i t ≤ rhs_t t := by
      intro t ht
      have hLop_eq : gLop i t =
          E_exp2 t * intSpherePhase4D
            (fun t' y φ ψ => (physicalVarSpherePhaseWaveOp4D (W i) t' y φ ψ) ^ 2) t :=
        cutoff_varcoeff_wave_op_interior_eq_4d (W i) ht2_b ht
      rw [hLop_eq]
      have hE_nn_pt : 0 ≤ E_exp2 t := (Real.exp_pos (-2 * τ * carlemanWeightPsi t)).le
      have hp := mul_le_mul_of_nonneg_left (hP_wave_t i t (le_trans ht.2 ht2_b.le)) hE_nn_pt
      have hU_eq : E_exp2 t * (∑ j, EU j t) = ∑ j, gu j t := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ =>
          (cutoff_transport_u_interior_eq_4d (U j) ht2_b ht).symm
      have hW_le : E_exp2 t * (∑ k, DW k t) ≤ ∑ k, gW_mode k t := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun k _ =>
          cutoff_varcoeff_wave_jet_interior_le_4d (W k) ht2_b hb0 ht
      calc E_exp2 t * intSpherePhase4D
              (fun t' y φ ψ => (physicalVarSpherePhaseWaveOp4D (W i) t' y φ ψ) ^ 2) t
          ≤ E_exp2 t * (C_WU * (∑ j, EU j t) + C_WW * (∑ k, DW k t)) := hp
        _ = C_WU * (E_exp2 t * (∑ j, EU j t)) + C_WW * (E_exp2 t * (∑ k, DW k t)) := by ring
        _ = C_WU * (∑ j, gu j t) + C_WW * (E_exp2 t * (∑ k, DW k t)) := by rw [hU_eq]
        _ ≤ C_WU * (∑ j, gu j t) + C_WW * (∑ k, gW_mode k t) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left hW_le hCWW)
    have h1 := integral_mono_on ha1_t2 ((hgLop_c i).intervalIntegrable (μ := volume) _ _)
      (hrhs_c.intervalIntegrable (μ := volume) _ _) hpt
    have h2 := subinterval_int_le_full_of_nonneg (by linarith : a ≤ a + 1) ha1_t2 ht2_b.le
      hrhs_c (fun t _ => hrhs_nn t)
    have h3 : (∫ t in a..b, rhs_t t) =
        C_WU * (∑ j, Iu j) +
        C_WW * ((1 + 2 * τ ^ 2) * (∑ k, Iv k) + 2 * (∑ k, IDt k) +
          (∑ k, Irot k) + (∑ k, Iang k)) := by
      dsimp [rhs_t]
      have igu_sum : IntervalIntegrable (fun t => C_WU * (∑ j, gu j t)) volume a b :=
        (continuous_const.mul (continuous_finsetSum univ fun j _ => hgu_c j)).intervalIntegrable a b
      have igW_sum : IntervalIntegrable (fun t => C_WW * (∑ k, gW_mode k t)) volume a b :=
        (continuous_const.mul (continuous_finsetSum univ fun k _ => hgW_mode_c k)).intervalIntegrable a b
      rw [intervalIntegral.integral_add igu_sum igW_sum,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_finsetSum (fun j _ => (hgu_c j).intervalIntegrable a b),
          intervalIntegral.integral_finsetSum (fun k _ => (hgW_mode_c k).intervalIntegrable a b)]
      simp_rw [hgW_mode_int_ab, Finset.sum_add_distrib, ← Finset.mul_sum]
      rfl
    exact (h1.trans h2).trans_eq h3
  have hILut_int : ∀ j : Fin NU,
      (∫ t in (a + 1)..t₂, gLut j t) ≤
        C_UW * ((∑ l, Iu l) + (1 + 2 * τ ^ 2) * (∑ k, Iv k) + 2 * (∑ k, IDt k) +
          (∑ k, Irot k) + (∑ k, Iang k)) := by
    intro j
    let rhs_t : ℝ → ℝ := fun t => C_UW * ((∑ l, gu l t) + (∑ k, gW_mode k t))
    have hrhs_c : Continuous rhs_t :=
      continuous_const.mul ((continuous_finsetSum univ fun l _ => hgu_c l).add
        (continuous_finsetSum univ fun k _ => hgW_mode_c k))
    have hrhs_nn : ∀ t, 0 ≤ rhs_t t := fun t =>
      mul_nonneg hCUW (add_nonneg (Finset.sum_nonneg fun l _ => hgu_nn l t)
        (Finset.sum_nonneg fun k _ => hgW_mode_nn k t))
    have hpt : ∀ t ∈ Icc (a + 1) t₂, gLut j t ≤ rhs_t t := by
      intro t ht
      have hLut_eq : gLut j t =
          E_exp2 t * intSpherePhase4D (fun t' y φ ψ => ((U j).ut t' y φ ψ) ^ 2) t :=
        cutoff_transport_op_interior_eq_4d (U j) ht2_b ht
      rw [hLut_eq]
      have hE_nn_pt : 0 ≤ E_exp2 t := (Real.exp_pos (-2 * τ * carlemanWeightPsi t)).le
      have hp := mul_le_mul_of_nonneg_left (hP_trans_t j t (le_trans ht.2 ht2_b.le)) hE_nn_pt
      have hD_split : (∑ l, EU l t) + (∑ k, DW k t) = D_int t :=
        (uncutoffVarSystemJetDensity4D_int_pieces W U t).2.1
      have hU_eq : E_exp2 t * (∑ l, EU l t) = ∑ l, gu l t := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ =>
          (cutoff_transport_u_interior_eq_4d (U l) ht2_b ht).symm
      have hW_le : E_exp2 t * (∑ k, DW k t) ≤ ∑ k, gW_mode k t := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun k _ =>
          cutoff_varcoeff_wave_jet_interior_le_4d (W k) ht2_b hb0 ht
      have hD_le : E_exp2 t * D_int t ≤ (∑ l, gu l t) + (∑ k, gW_mode k t) := by
        rw [← hD_split, mul_add, hU_eq]
        exact add_le_add le_rfl hW_le
      calc E_exp2 t * intSpherePhase4D (fun t' y φ ψ => ((U j).ut t' y φ ψ) ^ 2) t
          ≤ E_exp2 t * (C_UW * D_int t) := hp
        _ = C_UW * (E_exp2 t * D_int t) := by ring
        _ ≤ C_UW * ((∑ l, gu l t) + (∑ k, gW_mode k t)) :=
              mul_le_mul_of_nonneg_left hD_le hCUW
    have h1 := integral_mono_on ha1_t2 ((hgLut_c j).intervalIntegrable (μ := volume) _ _)
      (hrhs_c.intervalIntegrable (μ := volume) _ _) hpt
    have h2 := subinterval_int_le_full_of_nonneg (by linarith : a ≤ a + 1) ha1_t2 ht2_b.le
      hrhs_c (fun t _ => hrhs_nn t)
    have h3 : (∫ t in a..b, rhs_t t) =
        C_UW * ((∑ l, Iu l) + (1 + 2 * τ ^ 2) * (∑ k, Iv k) + 2 * (∑ k, IDt k) +
          (∑ k, Irot k) + (∑ k, Iang k)) := by
      dsimp [rhs_t]
      have igu_sum : IntervalIntegrable (fun t => ∑ l, gu l t) volume a b :=
        (continuous_finsetSum univ fun l _ => hgu_c l).intervalIntegrable a b
      have igW_sum : IntervalIntegrable (fun t => ∑ k, gW_mode k t) volume a b :=
        (continuous_finsetSum univ fun k _ => hgW_mode_c k).intervalIntegrable a b
      rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add igu_sum igW_sum,
          intervalIntegral.integral_finsetSum (fun l _ => (hgu_c l).intervalIntegrable a b),
          intervalIntegral.integral_finsetSum (fun k _ => (hgW_mode_c k).intervalIntegrable a b)]
      simp_rw [hgW_mode_int_ab, Finset.sum_add_distrib, ← Finset.mul_sum]
      dsimp only [Iu]; ring
    exact (h1.trans h2).trans_eq h3
  -- 4. Split [a, b] into [a, a + 1] + [a + 1, t₂] + [t₂, b] and combine
  let g_ed : ℝ → ℝ := fun t => E_exp2 t * D_int t
  have hged_c : Continuous g_ed := hEexp2_c.mul hDint_c
  let J_cut : ℝ := (∫ t in a..(a + 1), g_ed t) + (∫ t in t₂..b, g_ed t)
  have hJcut_nn : 0 ≤ J_cut :=
    add_nonneg
      (intervalIntegral.integral_nonneg (by linarith) fun t _ =>
        mul_nonneg (Real.exp_pos _).le (hDint_nn t))
      (intervalIntegral.integral_nonneg ht2_b.le fun t _ =>
        mul_nonneg (Real.exp_pos _).le (hDint_nn t))
  have hILop_tot : ∀ i : Fin NW,
      ILop i ≤
        C_WU * (∑ j, Iu j) +
        C_WW * ((1 + 2 * τ ^ 2) * (∑ k, Iv k) + 2 * (∑ k, IDt k) +
          (∑ k, Irot k) + (∑ k, Iang k)) +
        K_W_cut * J_cut := by
    intro i
    have hi : ∀ u v, IntervalIntegrable (gLop i) volume u v :=
      fun u v => (hgLop_c i).intervalIntegrable u v
    have hsp : ILop i =
        (∫ t in a..(a + 1), gLop i t) + (∫ t in (a + 1)..t₂, gLop i t) +
        (∫ t in t₂..b, gLop i t) := by
      dsimp [ILop]
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi a t₂) (hi t₂ b),
          ← intervalIntegral.integral_add_adjacent_intervals (hi a (a + 1)) (hi (a + 1) t₂)]
    have hb_in : (∫ t in a..(a + 1), gLop i t) ≤ K_W_cut * (∫ t in a..(a + 1), g_ed t) := by
      rw [← intervalIntegral.integral_const_mul]
      exact integral_mono_on (by linarith) (hi a (a + 1))
        ((continuous_const.mul hged_c).intervalIntegrable (μ := volume) _ _) fun t ht =>
        hgLop_cut_le i t (le_trans ht.2 (le_trans ha1_t2 ht2_b.le))
    have hb_out : (∫ t in t₂..b, gLop i t) ≤ K_W_cut * (∫ t in t₂..b, g_ed t) := by
      rw [← intervalIntegral.integral_const_mul]
      exact integral_mono_on ht2_b.le (hi t₂ b)
        ((continuous_const.mul hged_c).intervalIntegrable (μ := volume) _ _) fun t ht =>
        hgLop_cut_le i t ht.2
    have hm := hILop_int i
    dsimp [J_cut]; linarith only [hsp, hb_in, hb_out, hm]
  have hILut_tot : ∀ j : Fin NU,
      ILut j ≤
        C_UW * ((∑ l, Iu l) + (1 + 2 * τ ^ 2) * (∑ k, Iv k) + 2 * (∑ k, IDt k) +
          (∑ k, Irot k) + (∑ k, Iang k)) +
        K_U_cut * J_cut := by
    intro j
    have hi : ∀ u v, IntervalIntegrable (gLut j) volume u v :=
      fun u v => (hgLut_c j).intervalIntegrable u v
    have hsp : ILut j =
        (∫ t in a..(a + 1), gLut j t) + (∫ t in (a + 1)..t₂, gLut j t) +
        (∫ t in t₂..b, gLut j t) := by
      dsimp [ILut]
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi a t₂) (hi t₂ b),
          ← intervalIntegral.integral_add_adjacent_intervals (hi a (a + 1)) (hi (a + 1) t₂)]
    have hb_in : (∫ t in a..(a + 1), gLut j t) ≤ K_U_cut * (∫ t in a..(a + 1), g_ed t) := by
      rw [← intervalIntegral.integral_const_mul]
      exact integral_mono_on (by linarith) (hi a (a + 1))
        ((continuous_const.mul hged_c).intervalIntegrable (μ := volume) _ _) fun t ht =>
        hgLut_cut_le j t (le_trans ht.2 (le_trans ha1_t2 ht2_b.le))
    have hb_out : (∫ t in t₂..b, gLut j t) ≤ K_U_cut * (∫ t in t₂..b, g_ed t) := by
      rw [← intervalIntegral.integral_const_mul]
      exact integral_mono_on ht2_b.le (hi t₂ b)
        ((continuous_const.mul hged_c).intervalIntegrable (μ := volume) _ _) fun t ht =>
        hgLut_cut_le j t ht.2
    have hm := hILut_int j
    dsimp [J_cut]; linarith only [hsp, hb_in, hb_out, hm]
  have hWave_rhs :
      4 * (∑ i, ILop i) ≤
        (4 * (NW : ℝ) * C_WU) * (∑ j, Iu j) +
        ((1 / 4 : ℝ) * C_p * (1 + 2 * τ ^ 2)) * (∑ k, Iv k) +
        ((1 / 2 : ℝ) * C_p) * (∑ k, IDt k) +
        ((1 / 4 : ℝ) * C_p) * (∑ k, Irot k) +
        ((1 / 4 : ℝ) * C_p) * (∑ k, Iang k) +
        (4 * (NW : ℝ) * K_W_cut) * J_cut := by
    have hs := Finset.sum_le_sum (s := (univ : Finset (Fin NW))) fun i _ => hILop_tot i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    have hm := mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 4)
    dsimp [C_p]
    linarith only [hm]
  have hMτ_pos : 0 < M_scale * τ := mul_pos hM_pos hτ_pos
  have hTrans_rhs :
      (τ / (4 * M_scale)) * (∑ j, Iu j) ≤
        (1 / (8 * τ)) * (∑ j, Iu j) +
        ((1 + 2 * τ ^ 2) / (8 * τ)) * (∑ k, Iv k) +
        (1 / (4 * τ)) * (∑ k, IDt k) +
        (1 / (8 * τ)) * (∑ k, Irot k) +
        (1 / (8 * τ)) * (∑ k, Iang k) +
        (((NU : ℝ) / M_scale) * K_U_cut) * J_cut := by
    have hs := Finset.sum_le_sum (s := (univ : Finset (Fin NU))) fun j _ => hILut_tot j
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    have hcomb := le_trans hTrans_sum hs
    have hsc := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ 1 / (M_scale * τ))
    have hLHS_eq : (1 / (M_scale * τ)) * ((τ ^ 2 / 4) * (∑ j, Iu j)) =
        (τ / (4 * M_scale)) * (∑ j, Iu j) := by
      field_simp [hM_pos.ne', hτ_pos.ne']
    rw [hLHS_eq] at hsc
    have hrat : (1 / (M_scale * τ)) * ((NU : ℝ) * C_UW) ≤ 1 / (8 * τ) := by
      rw [show (1 / (M_scale * τ)) * ((NU : ℝ) * C_UW) = ((NU : ℝ) * C_UW) / (M_scale * τ) by ring]
      rw [div_le_div_iff₀ hMτ_pos (by positivity : 0 < 8 * τ)]
      dsimp [M_scale]
      have hc : (NU : ℝ) * C_UW * 8 ≤ 8 * ((NU : ℝ) + 1) * (C_UW + 1) := by
        have hp : 0 ≤ (NU : ℝ) * 8 + 8 * C_UW + 8 := by positivity
        linarith
      have hm := mul_le_mul_of_nonneg_right hc hτ_pos.le
      linarith only [hm, show ((NU : ℝ) * C_UW * 8) * τ = (NU : ℝ) * C_UW * (8 * τ) by ring]
    have hbig_nn : 0 ≤ (∑ l, Iu l) + (1 + 2 * τ ^ 2) * (∑ k, Iv k) + 2 * (∑ k, IDt k) +
        (∑ k, Irot k) + (∑ k, Iang k) := by positivity
    have hm1 := mul_le_mul_of_nonneg_right hrat hbig_nn
    have h1_tau : 1 / (M_scale * τ) ≤ 1 / M_scale := by
      rw [one_div_le_one_div hMτ_pos hM_pos]
      exact le_mul_of_one_le_right hM_pos.le hτ_ge1
    have hm2 := mul_le_mul_of_nonneg_right h1_tau
      (mul_nonneg (Nat.cast_nonneg NU : 0 ≤ (NU : ℝ)) (mul_nonneg hKU_nn hJcut_nn))
    calc (τ / (4 * M_scale)) * (∑ j, Iu j)
        ≤ (1 / (M_scale * τ)) *
            ((NU : ℝ) * (C_UW * ((∑ l, Iu l) + (1 + 2 * τ ^ 2) * (∑ k, Iv k) +
              2 * (∑ k, IDt k) + (∑ k, Irot k) + (∑ k, Iang k)) + K_U_cut * J_cut)) := hsc
      _ = ((1 / (M_scale * τ)) * ((NU : ℝ) * C_UW)) *
            ((∑ l, Iu l) + (1 + 2 * τ ^ 2) * (∑ k, Iv k) + 2 * (∑ k, IDt k) +
              (∑ k, Irot k) + (∑ k, Iang k)) +
          (1 / (M_scale * τ)) * ((NU : ℝ) * (K_U_cut * J_cut)) := by ring
      _ ≤ (1 / (8 * τ)) *
            ((∑ l, Iu l) + (1 + 2 * τ ^ 2) * (∑ k, Iv k) + 2 * (∑ k, IDt k) +
              (∑ k, Irot k) + (∑ k, Iang k)) +
          (1 / M_scale) * ((NU : ℝ) * (K_U_cut * J_cut)) := add_le_add hm1 hm2
      _ = (1 / (8 * τ)) * (∑ j, Iu j) +
          ((1 + 2 * τ ^ 2) / (8 * τ)) * (∑ k, Iv k) +
          (1 / (4 * τ)) * (∑ k, IDt k) +
          (1 / (8 * τ)) * (∑ k, Irot k) +
          (1 / (8 * τ)) * (∑ k, Iang k) +
          (((NU : ℝ) / M_scale) * K_U_cut) * J_cut := by ring
  have h1_8tau_half : 1 / (8 * τ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity : 0 < 8 * τ) (by norm_num : (0 : ℝ) < 2)]
    linarith only [hτ_ge8]
  have h1_8tau : 1 / (8 * τ) ≤ 1 := by linarith only [h1_8tau_half]
  have hCp_tau : 4 * C_p + 8 ≤ τ := by
    dsimp [C_p] at hCp ⊢; linarith only [hτ_lin, hCp]
  have hu_abs :
      (4 * (NW : ℝ) * C_WU) * (∑ j, Iu j) + (1 / (8 * τ)) * (∑ j, Iu j) ≤
        (τ / (8 * M_scale)) * (∑ j, Iu j) := by
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ hIu_nn
    have h2 : 4 * (NW : ℝ) * C_WU + 1 ≤ τ / (8 * M_scale) := by
      rw [le_div_iff₀ (by positivity : 0 < 8 * M_scale)]
      dsimp [M_scale] at hτ_coup ⊢
      linarith only [hτ_coup]
    linarith only [h1_8tau, h2]
  have hv_abs :
      ((1 / 4 : ℝ) * C_p * (1 + 2 * τ ^ 2)) * (∑ k, Iv k) +
        ((1 + 2 * τ ^ 2) / (8 * τ)) * (∑ k, Iv k) ≤
        (c_rot / 2) * τ ^ (13 / 5 : ℝ) * (∑ k, Iv k) := by
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ hIv_nn
    have hb1 : (1 / 4 : ℝ) * C_p * (1 + 2 * τ ^ 2) ≤ C_p * τ ^ 2 := by
      have h1 : 1 + 2 * τ ^ 2 ≤ 4 * τ ^ 2 := by
        have hsq : 0 ≤ (τ - 1) * (τ + 1) :=
          mul_nonneg (by linarith only [hτ_ge1]) (by linarith only [hτ_ge1])
        linarith only [hsq, show (τ - 1) * (τ + 1) = τ ^ 2 - 1 by ring]
      have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (1 / 4 : ℝ) * C_p)
      linarith only [hm, show (1 / 4 : ℝ) * C_p * (4 * τ ^ 2) = C_p * τ ^ 2 by ring]
    have hb2 : (1 + 2 * τ ^ 2) / (8 * τ) ≤ τ ^ 2 := by
      rw [div_le_iff₀ (by positivity : 0 < 8 * τ)]
      have hcu : 0 ≤ 8 * (τ - 1) * τ ^ 2 :=
        mul_nonneg (by linarith only [hτ_ge1]) (sq_nonneg τ)
      have hsq1 : 1 ≤ τ ^ 2 := by
        have hp := mul_nonneg (by linarith only [hτ_ge1] : 0 ≤ τ - 1)
          (by linarith only [hτ_ge1] : 0 ≤ τ + 1)
        linarith only [hp, show (τ - 1) * (τ + 1) = τ ^ 2 - 1 by ring]
      linarith only [hcu, hsq1,
        show τ ^ 2 * (8 * τ) - (1 + 2 * τ ^ 2) = 8 * (τ - 1) * τ ^ 2 + (6 * τ ^ 2 - 1) by ring]
    have hb3 : (C_p + 1) * τ ^ 2 ≤ (c_rot / 2) * τ ^ (13 / 5 : ℝ) := by
      have hA_ge : 2 * (C_p + 1) ≤
          2 * ((2 * (64 * (C_p + 1)) + 16 * C_p + 4) +
               ((64 * (C_p + 1)) ^ 2 + 16 * C_p + 16)) := by
        have hnn2 : 0 ≤ (64 * (C_p + 1)) ^ 2 := sq_nonneg _
        linarith only [hCp, hnn2]
      have hm := mul_le_mul_of_nonneg_right hA_ge (sq_nonneg τ)
      dsimp [C_p, c_rot] at hm ⊢
      linarith only [hm, hτ_rot2]
    linarith only [hb1, hb2, hb3]
  have hDt_abs :
      ((1 / 2 : ℝ) * C_p) * (∑ k, IDt k) + (1 / (4 * τ)) * (∑ k, IDt k) ≤
        (τ ^ 2 / 4) * (∑ k, IDt k) := by
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ hIDt_nn
    have h1 : 1 / (4 * τ) ≤ 1 := by
      rw [div_le_one (by positivity : 0 < 4 * τ)]; linarith only [hτ_ge8]
    have h2 : (1 / 2 : ℝ) * C_p + 1 ≤ τ ^ 2 / 4 := by
      have hτ_le_sq : 8 * τ ≤ τ ^ 2 := by
        have hp := mul_nonneg (by linarith only [hτ_ge8] : 0 ≤ τ - 8) hτ_pos.le
        linarith only [hp, show (τ - 8) * τ = τ ^ 2 - 8 * τ by ring]
      linarith only [hCp_tau, hτ_ge8, hτ_le_sq]
    linarith only [h1, h2]
  have hrot_abs :
      ((1 / 4 : ℝ) * C_p) * (∑ k, Irot k) + (1 / (8 * τ)) * (∑ k, Irot k) ≤
        (τ / 4) * (∑ k, Irot k) := by
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ hIrot_nn
    linarith only [h1_8tau_half, hCp_tau, hτ_ge8]
  have hang_abs :
      ((1 / 4 : ℝ) * C_p) * (∑ k, Iang k) + (1 / (8 * τ)) * (∑ k, Iang k) ≤
        (C_p + 1) * (∑ k, Iang k) := by
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ hIang_nn
    linarith only [h1_8tau, hCp]
  have hCombined :
      (c_rot / 2) * τ ^ (13 / 5 : ℝ) * (∑ i, Iv i) +
        (τ / (8 * M_scale)) * (∑ j, Iu j) ≤
      (c₀ * C_tot) * J_cut := by
    have hcoef_eq :
        (4 * (NW : ℝ) * K_W_cut) * J_cut + (((NU : ℝ) / M_scale) * K_U_cut) * J_cut =
          (c₀ * C_tot) * J_cut := by
      rw [← add_mul, hC_tot_eq, mul_div_cancel₀ _ hc₀_pos.ne']
    have hpure : ∀ {Wv WDt Wrot Wang WLop TuWu Tu1 Tu2 Tv1 Tv2 TDt1 TDt2 Trot1 Trot2 Tang1 Tang2
        JW JU Jtot Wv_half Tu_quarter Tu_eighth : ℝ},
        Wv + WDt + Wrot + Wang ≤ WLop →
        WLop ≤ Tu1 + Tv1 + TDt1 + Trot1 + Tang1 + JW →
        Tu_quarter ≤ Tu2 + Tv2 + TDt2 + Trot2 + Tang2 + JU →
        Tu1 + Tu2 ≤ Tu_eighth →
        Tv1 + Tv2 ≤ Wv_half →
        TDt1 + TDt2 ≤ WDt →
        Trot1 + Trot2 ≤ Wrot →
        Tang1 + Tang2 ≤ Wang →
        JW + JU = Jtot →
        Wv = 2 * Wv_half →
        Tu_quarter = 2 * Tu_eighth →
        TuWu = 0 →
        Wv_half + Tu_eighth ≤ Jtot := by
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 _
      linarith only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    exact hpure (TuWu := 0) hWave_sum hWave_rhs hTrans_rhs hu_abs hv_abs hDt_abs hrot_abs hang_abs
      hcoef_eq (by ring) (by field_simp [hM_pos.ne']; ring) rfl
  have hrpow_ge1 : 1 ≤ τ ^ (13 / 5 : ℝ) := Real.one_le_rpow hτ_ge1 (by norm_num)
  have hc1 : c₀ ≤ (c_rot / 2) * τ ^ (13 / 5 : ℝ) :=
    le_trans (min_le_left _ _)
      (by simpa using mul_le_mul_of_nonneg_left hrpow_ge1 (by positivity : 0 ≤ c_rot / 2))
  have hc2 : c₀ ≤ τ / (8 * M_scale) :=
    le_trans (min_le_right _ _) (div_le_div_of_nonneg_right hτ_ge1 (by positivity))
  have hsub_W : ∀ i : Fin NW,
      (∫ t in t₀..t_star, E_exp2 t * EW i t) ≤ Iv i := by
    intro i
    have h1 := subinterval_int_le_full_of_nonneg
      (by linarith : a ≤ t₀) ht0_ts.le (by linarith : t_star ≤ b)
      (hgv_c i) (fun t _ => hgv_nn i t)
    have h2 : (∫ t in t₀..t_star, gv i t) = ∫ t in t₀..t_star, E_exp2 t * EW i t := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le ht0_ts.le] at ht
      exact cutoff_varcoeff_wave_v_interior_eq_4d (W i) ht2_b
        ⟨by linarith only [ha_t0, ht.1], le_trans ht.2 hts_t2.le⟩
    rw [← h2]; exact h1
  have hsub_U : ∀ j : Fin NU,
      (∫ t in t₀..t_star, E_exp2 t * EU j t) ≤ Iu j := by
    intro j
    have h1 := subinterval_int_le_full_of_nonneg
      (by linarith : a ≤ t₀) ht0_ts.le (by linarith : t_star ≤ b)
      (hgu_c j) (fun t _ => hgu_nn j t)
    have h2 : (∫ t in t₀..t_star, gu j t) = ∫ t in t₀..t_star, E_exp2 t * EU j t := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le ht0_ts.le] at ht
      exact cutoff_transport_u_interior_eq_4d (U j) ht2_b
        ⟨by linarith only [ha_t0, ht.1], le_trans ht.2 hts_t2.le⟩
    rw [← h2]; exact h1
  have hsub_E :
      (∫ t in t₀..t_star, E_exp2 t * E t) ≤ (∑ i, Iv i) + (∑ j, Iu j) := by
    have hE_eq :
        (∫ t in t₀..t_star, E_exp2 t * E t) =
          (∑ i, ∫ t in t₀..t_star, E_exp2 t * EW i t) +
          (∑ j, ∫ t in t₀..t_star, E_exp2 t * EU j t) := by
      have hrew : (fun t => E_exp2 t * E t) =
          fun t => (∑ i, E_exp2 t * EW i t) + (∑ j, E_exp2 t * EU j t) := by
        ext t; dsimp [E]; rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      have iEW_sum : IntervalIntegrable (fun t => ∑ i, E_exp2 t * EW i t) volume t₀ t_star :=
        (continuous_finsetSum univ fun i _ => hEexp2_c.mul (hEW_c i)).intervalIntegrable t₀ t_star
      have iEU_sum : IntervalIntegrable (fun t => ∑ j, E_exp2 t * EU j t) volume t₀ t_star :=
        (continuous_finsetSum univ fun j _ => hEexp2_c.mul (hEU_c j)).intervalIntegrable t₀ t_star
      have iEW_each : ∀ i ∈ (univ : Finset (Fin NW)),
          IntervalIntegrable (fun t => E_exp2 t * EW i t) volume t₀ t_star :=
        fun i _ => (hEexp2_c.mul (hEW_c i)).intervalIntegrable t₀ t_star
      have iEU_each : ∀ j ∈ (univ : Finset (Fin NU)),
          IntervalIntegrable (fun t => E_exp2 t * EU j t) volume t₀ t_star :=
        fun j _ => (hEexp2_c.mul (hEU_c j)).intervalIntegrable t₀ t_star
      rw [hrew,
          intervalIntegral.integral_add iEW_sum iEU_sum,
          intervalIntegral.integral_finsetSum iEW_each,
          intervalIntegral.integral_finsetSum iEU_each]
    rw [hE_eq]
    exact add_le_add (Finset.sum_le_sum fun i _ => hsub_W i)
      (Finset.sum_le_sum fun j _ => hsub_U j)
  have hLHS_c0 :
      c₀ * (∫ t in t₀..t_star, E_exp2 t * E t) ≤ (c₀ * C_tot) * J_cut := by
    have m1 := mul_le_mul_of_nonneg_right hc1 hIv_nn
    have m2 := mul_le_mul_of_nonneg_right hc2 hIu_nn
    have m3 := mul_le_mul_of_nonneg_left hsub_E hc₀_pos.le
    have hpure2 : ∀ {c0 IE Sv Su k1 k2 Jtot : ℝ},
        c0 * Sv ≤ k1 * Sv →
        c0 * Su ≤ k2 * Su →
        c0 * IE ≤ c0 * (Sv + Su) →
        k1 * Sv + k2 * Su ≤ Jtot →
        c0 * IE ≤ Jtot := by
      intro _ _ _ _ _ _ _ a1 a2 a3 a4
      linarith only [a1, a2, a3, a4]
    exact hpure2 m1 m2 m3 hCombined
  have hdiv : (∫ t in t₀..t_star, E_exp2 t * E t) ≤ C_tot * J_cut :=
    le_of_mul_le_mul_left (by rwa [mul_assoc] at hLHS_c0) hc₀_pos
  have hin_ub :
      (∫ t in a..(a + 1), g_ed t) ≤ E_exp2 a * (∫ t in a..(a + 1), D_int t) := by
    rw [← intervalIntegral.integral_const_mul]
    apply integral_mono_on (by linarith) (hged_c.intervalIntegrable (μ := volume) _ _)
      ((continuous_const.mul hDint_c).intervalIntegrable (μ := volume) _ _)
    intro t ht
    have ht0 : t ≤ 0 := by linarith only [ht.2, ha_t0, ht0_ts, hts_t2, ht2_b, hb0]
    have hpsi_ge : carlemanWeightPsi a ≤ carlemanWeightPsi t := by
      have hg := carlemanWeightPsi_sub_ge_half ht.1 ht0
      linarith only [hg, ht.1]
    have hexp_le : E_exp2 t ≤ E_exp2 a :=
      Real.exp_le_exp.mpr (by
        have hm := mul_le_mul_of_nonneg_left hpsi_ge (by positivity : 0 ≤ 2 * τ)
        linarith only [hm])
    exact mul_le_mul_of_nonneg_right hexp_le (hDint_nn t)
  have hout_ub :
      (∫ t in t₂..b, g_ed t) ≤ E_exp2 t₂ * (∫ t in t₂..b, D_int t) := by
    rw [← intervalIntegral.integral_const_mul]
    apply integral_mono_on ht2_b.le (hged_c.intervalIntegrable (μ := volume) _ _)
      ((continuous_const.mul hDint_c).intervalIntegrable (μ := volume) _ _)
    intro t ht
    have ht0 : t ≤ 0 := le_trans ht.2 hb0
    have hpsi_ge : carlemanWeightPsi t₂ ≤ carlemanWeightPsi t := by
      have hg := carlemanWeightPsi_sub_ge_half ht.1 ht0
      linarith only [hg, ht.1]
    have hexp_le : E_exp2 t ≤ E_exp2 t₂ :=
      Real.exp_le_exp.mpr (by
        have hm := mul_le_mul_of_nonneg_left hpsi_ge (by positivity : 0 ≤ 2 * τ)
        linarith only [hm])
    exact mul_le_mul_of_nonneg_right hexp_le (hDint_nn t)
  have hMout_nn : 0 ≤ C_tot * ∫ t in t₂..b, D_int t :=
    mul_nonneg hCtot_nn (intervalIntegral.integral_nonneg ht2_b.le fun t _ => hDint_nn t)
  have htau2_extra :
      0 ≤ τ ^ 2 * (C_tot * ∫ t in t₂..b, D_int t) * E_exp2 t₂ :=
    mul_nonneg (mul_nonneg (sq_nonneg _) hMout_nn) (Real.exp_pos _).le
  have hJ_ub : C_tot * J_cut ≤
      (1 + τ ^ 2) * (C_tot * ∫ t in t₂..b, D_int t) * E_exp2 t₂ +
      E_exp2 a * (C_tot * ∫ t in a..(a + 1), D_int t) := by
    have hm := mul_le_mul_of_nonneg_left (add_le_add hin_ub hout_ub) hCtot_nn
    dsimp [J_cut]
    linarith only [hm, htau2_extra,
      show C_tot * (E_exp2 a * (∫ t in a..(a + 1), D_int t) +
          E_exp2 t₂ * (∫ t in t₂..b, D_int t)) +
        τ ^ 2 * (C_tot * ∫ t in t₂..b, D_int t) * E_exp2 t₂ =
        (1 + τ ^ 2) * (C_tot * ∫ t in t₂..b, D_int t) * E_exp2 t₂ +
        E_exp2 a * (C_tot * ∫ t in a..(a + 1), D_int t) by ring]
  dsimp [E_exp2] at hdiv hJ_ub
  exact le_trans hdiv hJ_ub

/-- **Pole-Free 4D Variable-Coefficient Sphere-Phase Coupled Wave–Transport Unique Continuation
Theorem**:
Given a finite system of un-cutoff pole-free 4D variable-coefficient co-rotating sphere-phase
`C²` wave profiles `W : Fin NW → UncutoffVarCoeffSpherePhaseWaveProfile4D b C` (zero-mean in
`ψ ∈ [0, 2π]` across all of `y ∈ [-1, 1]`) and `C¹` radial transport profiles
`U : Fin NU → UncutoffTransportProfile4D` satisfying `(φ, ψ)`-integrated coupled wave–transport
differential inequalities and all-order horizon flatness `O((e^t)^{2N})` on the open meridian
belt `y ∈ Ioo (-1, 1)`, every wave component `(W i).w` and every transport component `(U j).u`
vanishes identically across `(-∞, b] × [-1, 1] × [0, 2π] × [0, 2π]` (including both poles
`y = ±1`). -/
theorem coupled_varcoeff_sphere_phase_wave_transport_unique_continuation_4d
    {b : ℝ} {NW NU : ℕ}
    {C : VarCoeffSphereWaveCoeffs b}
    (W : Fin NW → UncutoffVarCoeffSpherePhaseWaveProfile4D b C)
    (U : Fin NU → UncutoffTransportProfile4D)
    {C_WW C_WU C_UW : ℝ}
    (hb0 : b ≤ 0)
    (hCWW : 0 ≤ C_WW) (hCWU : 0 ≤ C_WU) (hCUW : 0 ≤ C_UW)
    (hb_kv : Real.exp (b / 2) ≤ 1 / (1024 * C.K_var ^ 3))
    (hb_om : Real.exp (b / 2) ≤ |C.Ω_rot| / (1024 * (1 + |C.Ω_rot|) * (C.K₀ + C.K_var ^ 2)))
    (h_wave_int_le : ∀ i : Fin NW, ∀ t ≤ b, ∀ y ∈ Ioo (-1 : ℝ) 1,
      intPhiPsi4D (fun t y φ ψ => (physicalVarSpherePhaseWaveOp4D (W i) t y φ ψ) ^ 2) t y ≤
        C_WU * (∑ j : Fin NU, intPhiPsi4D (fun t y φ ψ => ((U j).u t y φ ψ) ^ 2) t y) +
        C_WW * (∑ k : Fin NW, intPhiPsi4D (uncutoffVarWaveModeJet4D (W k)) t y))
    (h_trans_int_le : ∀ j : Fin NU, ∀ t ≤ b, ∀ y ∈ Ioo (-1 : ℝ) 1,
      intPhiPsi4D (fun t y φ ψ => ((U j).ut t y φ ψ) ^ 2) t y ≤
        C_UW * intPhiPsi4D (uncutoffVarSystemJetDensity4D W U) t y)
    (h_flat : ∀ N : ℕ, ∃ C_N : ℝ, 0 ≤ C_N ∧
      ∀ t ≤ b, ∀ y ∈ Ioo (-1 : ℝ) 1,
        ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ ψ ∈ Icc (0 : ℝ) (2 * Real.pi),
          uncutoffVarSystemJetDensity4D W U t y φ ψ ≤ C_N * (Real.exp t) ^ (2 * N)) :
    (∀ i : Fin NW, ∀ t ≤ b, ∀ y ∈ Icc (-1 : ℝ) 1,
      ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ ψ ∈ Icc (0 : ℝ) (2 * Real.pi),
        (W i).w t y φ ψ = 0) ∧
    (∀ j : Fin NU, ∀ t ≤ b, ∀ y ∈ Icc (-1 : ℝ) 1,
      ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ ψ ∈ Icc (0 : ℝ) (2 * Real.pi),
        (U j).u t y φ ψ = 0) := by
  let EW : Fin NW → ℝ → ℝ :=
    fun i => intSpherePhase4D (fun t y φ ψ => ((W i).w t y φ ψ) ^ 2)
  let EU : Fin NU → ℝ → ℝ :=
    fun j => intSpherePhase4D (fun t y φ ψ => ((U j).u t y φ ψ) ^ 2)
  let E : ℝ → ℝ := fun t => (∑ i : Fin NW, EW i t) + (∑ j : Fin NU, EU j t)
  let D : ℝ → ℝ → ℝ → ℝ → ℝ := uncutoffVarSystemJetDensity4D W U
  let D_int : ℝ → ℝ := intSpherePhase4D D
  have hEW_c : ∀ i, Continuous (EW i) :=
    fun i => continuous_intSpherePhase4D ((W i).cont_w.pow 2)
  have hEU_c : ∀ j, Continuous (EU j) :=
    fun j => continuous_intSpherePhase4D ((U j).cont_u.pow 2)
  have hE_c : Continuous E :=
    (continuous_finsetSum univ fun i _ => hEW_c i).add
      (continuous_finsetSum univ fun j _ => hEU_c j)
  have hD_c := continuous_uncutoffVarSystemJetDensity4D W U
  have hDint_c : Continuous D_int := continuous_intSpherePhase4D hD_c
  have hEW_nn : ∀ i t, 0 ≤ EW i t :=
    fun _ _ => intSpherePhase4D_nonneg fun _ _ _ _ _ _ => sq_nonneg _
  have hEU_nn : ∀ j t, 0 ≤ EU j t :=
    fun _ _ => intSpherePhase4D_nonneg fun _ _ _ _ _ _ => sq_nonneg _
  have hE_nn : ∀ t, 0 ≤ E t := fun t =>
    add_nonneg (Finset.sum_nonneg fun i _ => hEW_nn i t)
      (Finset.sum_nonneg fun j _ => hEU_nn j t)
  have hDint_nn : ∀ t, 0 ≤ D_int t := fun t =>
    (uncutoffVarSystemJetDensity4D_int_pieces W U t).1
  have hE_zero_lt : ∀ t_eval < b, E t_eval = 0 := by
    intro t_eval ht_lt_b
    let t_star : ℝ := (2 * t_eval + b) / 3
    let t₂ : ℝ := (t_eval + 2 * b) / 3
    have hte_ts : t_eval ≤ t_star := by dsimp [t_star]; linarith
    have hts_t2 : t_star < t₂ := by dsimp [t_star, t₂]; linarith
    have ht2_b : t₂ < b := by dsimp [t₂]; linarith
    let C_p : ℝ := 16 * (NW : ℝ) * C_WW
    let M_scale : ℝ := 8 * ((NU : ℝ) + 1) * (C_UW + 1)
    let c_rot : ℝ := (1 / 4 : ℝ) * singularWaveCarlemanRotConst C.Ω_rot
    have hc_rot_pos : 0 < c_rot := by
      dsimp [c_rot]; exact mul_pos (by norm_num) (singularWaveCarlemanRotConst_pos C.hΩ)
    let c₀ : ℝ := min (c_rot / 2) (1 / (8 * M_scale))
    let A_rot2 : ℝ :=
      2 * ((2 * (64 * (C_p + 1)) + 16 * C_p + 4) +
           ((64 * (C_p + 1)) ^ 2 + 16 * C_p + 16))
    let τ₀ : ℝ :=
      max (max 1 (64 * (64 * (C_p + 1)) + 256))
        (max ((A_rot2 / c_rot) ^ 5 + 1) (8 * M_scale * (4 * (NW : ℝ) * C_WU + 1)))
    have hτ₀_pos : 0 < τ₀ :=
      lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) (le_max_left _ _))
    let M_B1 : ℝ := (2 + 2 / (b - t₂)) ^ 2
    let M_B2 : ℝ := (16 + 8 / (b - t₂) + 16 / (b - t₂) ^ 2) ^ 2
    let K_W_cut : ℝ := 3 * (C_WU + C_WW + 1) + 12 * M_B1 + 3 * M_B2
    let K_U_cut : ℝ := 2 * (C_UW + 1) + 2 * M_B1
    let C_tot : ℝ := (4 * (NW : ℝ) * K_W_cut + ((NU : ℝ) / M_scale) * K_U_cut) / c₀
    have hCtot_nn : 0 ≤ C_tot := by
      dsimp [C_tot, c₀, K_W_cut, K_U_cut, M_B1, M_B2, M_scale]; positivity
    let M_out : ℝ := C_tot * ∫ t in t₂..b, D_int t
    have hMout_nn : 0 ≤ M_out :=
      mul_nonneg hCtot_nn (intervalIntegral.integral_nonneg ht2_b.le fun t _ => hDint_nn t)
    refine carleman_unique_continuation_from_all_order_flatness
      (E := E) (t_star := t_star) (t₂ := t₂) (b := b) (M_out := M_out) (τ₀ := τ₀)
      hE_c (fun t _ => hE_nn t) hts_t2 ht2_b.le hb0 hMout_nn hτ₀_pos ?_ t_eval hte_ts
    intro t₀ ht₀_ts τ hτ_ge
    have hτ_ge1 : 1 ≤ τ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hτ_ge
    have hτ_lin : 64 * (64 * (C_p + 1)) + 256 ≤ τ :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hτ_ge
    have hτ_5 : (A_rot2 / c_rot) ^ 5 ≤ τ := by
      have h1 : (A_rot2 / c_rot) ^ 5 + 1 ≤ τ :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hτ_ge
      linarith
    have hτ_rot2 : A_rot2 * τ ^ 2 ≤ c_rot * τ ^ (13 / 5 : ℝ) :=
      rpow_13_div_5_threshold_4d hc_rot_pos hτ_ge1 hτ_5
    have hτ_coup : 8 * M_scale * (4 * (NW : ℝ) * C_WU + 1) ≤ τ :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hτ_ge
    refine ⟨t₀ - 1, fun a => C_tot * ∫ t in a..(a + 1), D_int t, by linarith, ?_, ?_⟩
    · intro a ha_le
      exact coupled_varcoeff_wave_transport_cutoff_step_4d W U (by linarith) ht₀_ts hts_t2
        ht2_b hb0 hCWW hCWU hCUW hb_kv hb_om hτ_lin hτ_rot2 hτ_coup
        h_wave_int_le h_trans_int_le rfl
    · intro N
      rcases h_flat N with ⟨C_N, hCN_nn, hCN⟩
      refine ⟨C_tot * (8 * Real.pi ^ 2 * C_N * Real.exp (2 * (N : ℝ))),
              by positivity, fun a ha_le => ⟨?_, ?_⟩⟩
      · exact mul_nonneg hCtot_nn
          (intervalIntegral.integral_nonneg (by linarith) fun t _ => hDint_nn t)
      · have ha1_b : a + 1 ≤ b := by linarith
        let K_val : ℝ := C_N * Real.exp (2 * (N : ℝ)) * (Real.exp a) ^ (2 * N)
        have hCN_icc : ∀ t ≤ b, ∀ y ∈ Icc (-1 : ℝ) 1,
            ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ ψ ∈ Icc (0 : ℝ) (2 * Real.pi),
              D t y φ ψ ≤ C_N * (Real.exp t) ^ (2 * N) := by
          intro t ht_b y hy φ hφ ψ hψ
          exact le_on_Icc_of_le_on_Ioo_continuous
            (hD_c.comp (continuous_const.prodMk (continuous_id.prodMk
              (continuous_const.prodMk continuous_const))))
            continuous_const
            (fun y' hy' => hCN t ht_b y' hy' φ hφ ψ hψ) y hy
        have hDint_ub : ∀ t ∈ Icc a (a + 1), D_int t ≤ 8 * Real.pi ^ 2 * K_val := by
          intro t ht
          have hexp_pow : (Real.exp t) ^ (2 * N) ≤
              Real.exp (2 * (N : ℝ)) * (Real.exp a) ^ (2 * N) := by
            have hle : (Real.exp t) ^ (2 * N) ≤ (Real.exp (a + 1)) ^ (2 * N) :=
              pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr ht.2) (2 * N)
            have heq : (Real.exp (a + 1)) ^ (2 * N) =
                Real.exp (2 * (N : ℝ)) * (Real.exp a) ^ (2 * N) := by
              rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
              congr 1; push_cast; ring
            rwa [heq] at hle
          have hpt : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
              ∀ ψ ∈ Icc (0 : ℝ) (2 * Real.pi), D t y φ ψ ≤ K_val := by
            intro y hy φ hφ ψ hψ
            calc D t y φ ψ
                ≤ C_N * (Real.exp t) ^ (2 * N) := hCN_icc t (le_trans ht.2 ha1_b) y hy φ hφ ψ hψ
              _ ≤ C_N * (Real.exp (2 * (N : ℝ)) * (Real.exp a) ^ (2 * N)) :=
                  mul_le_mul_of_nonneg_left hexp_pow hCN_nn
              _ = K_val := by dsimp [K_val]; ring
          have hm := intSpherePhase4D_mono (F := D) (G := fun _ _ _ _ => K_val)
            hD_c continuous_const (t := t) fun y hy =>
            intPhiPsi4D_mono (F := D) (G := fun _ _ _ _ => K_val)
              hD_c continuous_const fun φ hφ ψ hψ => hpt y hy φ hφ ψ hψ
          have hconst : intSpherePhase4D (fun _ _ _ _ => K_val) t = 8 * Real.pi ^ 2 * K_val := by
            unfold intSpherePhase4D intPhiPsi4D
            simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
            ring
          rwa [hconst] at hm
        have hint_t : (∫ t in a..(a + 1), D_int t) ≤ 8 * Real.pi ^ 2 * K_val := by
          have hc : 8 * Real.pi ^ 2 * K_val =
              ∫ _t in a..(a + 1), (8 * Real.pi ^ 2 * K_val) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
          rw [hc]
          exact integral_mono_on (by linarith) (hDint_c.intervalIntegrable (μ := volume) _ _)
            intervalIntegrable_const hDint_ub
        have hm := mul_le_mul_of_nonneg_left hint_t hCtot_nn
        dsimp [K_val] at hm
        linarith
  have hE_zero_le : ∀ t ≤ b, E t = 0 := by
    intro t ht
    rcases lt_or_eq_of_le ht with hlt | heq
    · exact hE_zero_lt t hlt
    · rw [heq]
      by_contra hne
      have hpos : 0 < E b := lt_of_le_of_ne (hE_nn b) (Ne.symm hne)
      rcases Metric.continuous_iff.mp hE_c b (E b / 2) (by linarith) with ⟨δ, hδ_pos, hball⟩
      have hdist : dist (b - δ / 2) b < δ := by
        rw [Real.dist_eq, show (b - δ / 2) - b = -(δ / 2) by ring, abs_neg,
            abs_of_pos (by linarith)]
        linarith
      have hb_d := hball (b - δ / 2) hdist
      rw [hE_zero_lt (b - δ / 2) (by linarith), Real.dist_eq, zero_sub, abs_neg,
          abs_of_pos hpos] at hb_d
      linarith
  refine ⟨fun i t ht y hy φ hφ ψ hψ => ?_, fun j t ht y hy φ hφ ψ hψ => ?_⟩
  · have hE0 := hE_zero_le t ht
    have hEWi_le : EW i t ≤ E t := by
      have hs := Finset.single_le_sum (fun l _ => hEW_nn l t) (mem_univ i)
      have hU_nn : 0 ≤ ∑ l : Fin NU, EU l t := Finset.sum_nonneg fun l _ => hEU_nn l t
      dsimp [E]; linarith
    have hEWi0 : EW i t = 0 := le_antisymm (hEWi_le.trans_eq hE0) (hEW_nn i t)
    exact eq_zero_on_box_of_triple_int_sq_zero_4d
      ((W i).cont_w.comp (continuous_const.prodMk
        (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
          (continuous_snd.comp continuous_snd)))))
      hEWi0 y hy φ hφ ψ hψ
  · have hE0 := hE_zero_le t ht
    have hEUj_le : EU j t ≤ E t := by
      have hs := Finset.single_le_sum (fun l _ => hEU_nn l t) (mem_univ j)
      have hW_nn : 0 ≤ ∑ l : Fin NW, EW l t := Finset.sum_nonneg fun l _ => hEW_nn l t
      dsimp [E]; linarith
    have hEUj0 : EU j t = 0 := le_antisymm (hEUj_le.trans_eq hE0) (hEU_nn j t)
    exact eq_zero_on_box_of_triple_int_sq_zero_4d
      ((U j).cont_u.comp (continuous_const.prodMk
        (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
          (continuous_snd.comp continuous_snd)))))
      hEUj0 y hy φ hφ ψ hψ

end TruthMines.Results.RotatingDegenerateHawkingRigidity
