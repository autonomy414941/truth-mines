import TruthMines.RealGrothendieckConstant.PeriodicWaveMomentBounds

/-!
# Joint-`s` `w`-Conditional Outer Smoothed Jet Energy Bounds

Certifies `L²(γ₁)` bounds `integral_outerSmoothedJet_sq_le` across all `512` outer period panels
for interior radii `rn ∈ {164, 174}` via `checkOuter512 = true`.
-/

set_option autoImplicit false

namespace TruthMines.RealGrothendieckConstant

open MeasureTheory ProbabilityTheory Real Filter
open scoped Topology BigOperators ENNReal NNReal

noncomputable section

/-! ## Section 3: Joint-`s` `w`-Conditional Outer Smoothed Jet Energy (`rn ∈ {164, 174}`) -/

lemma integral_sum_sq_le_sq_sum_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {k : ℕ} (f : Fin k → Ω → ℝ) (b : Fin k → ℝ) {M : ℝ}
    (hmeas : ∀ i, Measurable (f i))
    (hbd : ∀ i ω, |f i ω| ≤ M)
    (hb : ∀ i, 0 ≤ b i)
    (hsq : ∀ i, (∫ ω, (f i ω) ^ 2 ∂μ) ≤ (b i) ^ 2) :
    (∫ ω, (∑ i : Fin k, f i ω) ^ 2 ∂μ) ≤ (∑ i : Fin k, b i) ^ 2 := by
  by_cases hk : k = 0
  · subst hk; simp
  · refine le_of_forall_pos_lt_add fun ε hε => ?_
    let B : ℝ := ∑ i : Fin k, b i
    have hB_nn : 0 ≤ B := Finset.sum_nonneg fun i _ => hb i
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    let D : ℝ := 2 * ((k : ℝ) * B + (k : ℝ) ^ 2 + 1)
    have hD_pos : 0 < D := by positivity
    let δ : ℝ := min 1 (ε / D)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε hD_pos)
    have hδ_le1 : δ ≤ 1 := min_le_left _ _
    have hδ_le2 : δ ≤ ε / D := min_le_right _ _
    have hb_pos : ∀ i : Fin k, 0 < b i + δ := fun i => add_pos_of_nonneg_of_pos (hb i) hδ_pos
    have hsq_δ : ∀ i : Fin k, (∫ ω, (f i ω) ^ 2 ∂μ) ≤ (b i + δ) ^ 2 := fun i =>
      (hsq i).trans (by nlinarith [hb i])
    have hmain := integral_sum_sq_le_sq_sum f (fun i => b i + δ) hmeas hbd hb_pos hsq_δ
    have hsum_eq : (∑ i : Fin k, (b i + δ)) = B + (k : ℝ) * δ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [hsum_eq] at hmain
    have hgap : (B + (k : ℝ) * δ) ^ 2 < B ^ 2 + ε := by
      have h1 : (B + (k : ℝ) * δ) ^ 2 - B ^ 2 = δ * (2 * (k : ℝ) * B + (k : ℝ) ^ 2 * δ) := by ring
      have h2 : 2 * (k : ℝ) * B + (k : ℝ) ^ 2 * δ < D := by
        dsimp [D]
        have : (k : ℝ) ^ 2 * δ ≤ (k : ℝ) ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hδ_le1 (by positivity)
        nlinarith
      have h3 : δ * (2 * (k : ℝ) * B + (k : ℝ) ^ 2 * δ) < δ * D :=
        mul_lt_mul_of_pos_left h2 hδ_pos
      have h4 : δ * D ≤ ε := (le_div_iff₀ hD_pos).mp hδ_le2
      linarith
    exact lt_of_le_of_lt hmain hgap

/-- `k`-th derivative with respect to `s` (`0 ≤ k ≤ 4`) of
`s ↦ smoothedSign1DDeriv p r (√r * w + outerPeriodicShift s)`. -/
def outerSmoothedJet (r : ℝ) (p : ℕ) : ℕ → ℝ → ℝ → ℝ
  | 0, w, s => smoothedSign1DDeriv p r (√r * w + outerPeriodicShift s)
  | 1, w, s =>
      smoothedSign1DDeriv (p + 1) r (√r * w + outerPeriodicShift s) *
        outerPeriodicShiftDeriv 1 s
  | 2, w, s =>
      smoothedSign1DDeriv (p + 2) r (√r * w + outerPeriodicShift s) *
          (outerPeriodicShiftDeriv 1 s) ^ 2 +
        smoothedSign1DDeriv (p + 1) r (√r * w + outerPeriodicShift s) *
          outerPeriodicShiftDeriv 2 s
  | 3, w, s =>
      smoothedSign1DDeriv (p + 3) r (√r * w + outerPeriodicShift s) *
          (outerPeriodicShiftDeriv 1 s) ^ 3 +
        3 * smoothedSign1DDeriv (p + 2) r (√r * w + outerPeriodicShift s) *
          (outerPeriodicShiftDeriv 1 s * outerPeriodicShiftDeriv 2 s) +
        smoothedSign1DDeriv (p + 1) r (√r * w + outerPeriodicShift s) *
          outerPeriodicShiftDeriv 3 s
  | 4, w, s =>
      smoothedSign1DDeriv (p + 4) r (√r * w + outerPeriodicShift s) *
          (outerPeriodicShiftDeriv 1 s) ^ 4 +
        6 * smoothedSign1DDeriv (p + 3) r (√r * w + outerPeriodicShift s) *
          ((outerPeriodicShiftDeriv 1 s) ^ 2 * outerPeriodicShiftDeriv 2 s) +
        smoothedSign1DDeriv (p + 2) r (√r * w + outerPeriodicShift s) *
          (3 * (outerPeriodicShiftDeriv 2 s) ^ 2 +
            4 * outerPeriodicShiftDeriv 1 s * outerPeriodicShiftDeriv 3 s) +
        smoothedSign1DDeriv (p + 1) r (√r * w + outerPeriodicShift s) *
          outerPeriodicShiftDeriv 4 s
  | _ + 5, _, _ => 0

lemma continuous_outerSmoothedJet {r : ℝ} (hr1 : r < 1) (p k : ℕ) :
    Continuous (fun ws : ℝ × ℝ => outerSmoothedJet r p k ws.1 ws.2) := by
  have hc_shift : Continuous outerPeriodicShift :=
    continuous_sinePolyDeriv 8 outerHarmonicAmp outerHarmonicFreq 0
  have hc_f : ∀ m : ℕ, Continuous (fun ws : ℝ × ℝ =>
      smoothedSign1DDeriv m r (√r * ws.1 + outerPeriodicShift ws.2)) := fun m =>
    (continuous_smoothedSign1DDeriv hr1 m).comp
      ((continuous_const.mul continuous_fst).add (hc_shift.comp continuous_snd))
  have hc_u : ∀ j : ℕ, Continuous (fun ws : ℝ × ℝ => outerPeriodicShiftDeriv j ws.2) := fun j =>
    (continuous_sinePolyDeriv 8 outerHarmonicAmp outerHarmonicFreq j).comp continuous_snd
  match k with
  | 0 => exact hc_f p
  | 1 => exact (hc_f (p + 1)).mul (hc_u 1)
  | 2 => exact ((hc_f (p + 2)).mul ((hc_u 1).pow 2)).add ((hc_f (p + 1)).mul (hc_u 2))
  | 3 =>
      exact (((hc_f (p + 3)).mul ((hc_u 1).pow 3)).add
        ((continuous_const.mul (hc_f (p + 2))).mul ((hc_u 1).mul (hc_u 2)))).add
        ((hc_f (p + 1)).mul (hc_u 3))
  | 4 =>
      exact ((((hc_f (p + 4)).mul ((hc_u 1).pow 4)).add
        ((continuous_const.mul (hc_f (p + 3))).mul (((hc_u 1).pow 2).mul (hc_u 2)))).add
        ((hc_f (p + 2)).mul (((continuous_const.mul ((hc_u 2).pow 2))).add
          ((continuous_const.mul (hc_u 1)).mul (hc_u 3))))).add
        ((hc_f (p + 1)).mul (hc_u 4))
  | _ + 5 => exact continuous_const

lemma exists_bound_outerSmoothedJet {r : ℝ} (hr1 : r < 1) (p k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ w s, |outerSmoothedJet r p k w s| ≤ M := by
  rcases exists_bound_smoothedSign1DDeriv hr1 p with ⟨B0, hB0, h0⟩
  rcases exists_bound_smoothedSign1DDeriv hr1 (p + 1) with ⟨B1, hB1, h1⟩
  rcases exists_bound_smoothedSign1DDeriv hr1 (p + 2) with ⟨B2, hB2, h2⟩
  rcases exists_bound_smoothedSign1DDeriv hr1 (p + 3) with ⟨B3, hB3, h3⟩
  rcases exists_bound_smoothedSign1DDeriv hr1 (p + 4) with ⟨B4, hB4, h4⟩
  let D1 := outerDerivBound 1
  let D2 := outerDerivBound 2
  let D3 := outerDerivBound 3
  let D4 := outerDerivBound 4
  have hD1 : 0 ≤ D1 := (abs_nonneg _).trans (abs_outerPeriodicShiftDeriv_le 1 0)
  have hD2 : 0 ≤ D2 := (abs_nonneg _).trans (abs_outerPeriodicShiftDeriv_le 2 0)
  have hD3 : 0 ≤ D3 := (abs_nonneg _).trans (abs_outerPeriodicShiftDeriv_le 3 0)
  have hD4 : 0 ≤ D4 := (abs_nonneg _).trans (abs_outerPeriodicShiftDeriv_le 4 0)
  have hu1 : ∀ s, |outerPeriodicShiftDeriv 1 s| ≤ D1 := abs_outerPeriodicShiftDeriv_le 1
  have hu2 : ∀ s, |outerPeriodicShiftDeriv 2 s| ≤ D2 := abs_outerPeriodicShiftDeriv_le 2
  have hu3 : ∀ s, |outerPeriodicShiftDeriv 3 s| ≤ D3 := abs_outerPeriodicShiftDeriv_le 3
  have hu4 : ∀ s, |outerPeriodicShiftDeriv 4 s| ≤ D4 := abs_outerPeriodicShiftDeriv_le 4
  match k with
  | 0 => exact ⟨B0, hB0, fun w s => h0 _⟩
  | 1 =>
      refine ⟨B1 * D1, by positivity, fun w s => ?_⟩
      unfold outerSmoothedJet; rw [abs_mul]
      exact mul_le_mul (h1 _) (hu1 s) (abs_nonneg _) hB1
  | 2 =>
      refine ⟨B2 * D1 ^ 2 + B1 * D2, by positivity, fun w s => ?_⟩
      unfold outerSmoothedJet
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_pow]
        exact mul_le_mul (h2 _) (pow_le_pow_left₀ (abs_nonneg _) (hu1 s) 2) (by positivity) hB2
      · rw [abs_mul]; exact mul_le_mul (h1 _) (hu2 s) (abs_nonneg _) hB1
  | 3 =>
      refine ⟨B3 * D1 ^ 3 + 3 * B2 * (D1 * D2) + B1 * D3, by positivity, fun w s => ?_⟩
      unfold outerSmoothedJet
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
      · rw [abs_mul, abs_pow]
        exact mul_le_mul (h3 _) (pow_le_pow_left₀ (abs_nonneg _) (hu1 s) 3) (by positivity) hB3
      · rw [abs_mul, abs_mul, abs_mul, show |(3 : ℝ)| = 3 by norm_num]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (h2 _) (by norm_num))
          (mul_le_mul (hu1 s) (hu2 s) (abs_nonneg _) hD1) (by positivity) (by positivity)
      · rw [abs_mul]; exact mul_le_mul (h1 _) (hu3 s) (abs_nonneg _) hB1
  | 4 =>
      refine ⟨B4 * D1 ^ 4 + 6 * B3 * (D1 ^ 2 * D2) + B2 * (3 * D2 ^ 2 + 4 * D1 * D3) + B1 * D4,
        by positivity, fun w s => ?_⟩
      unfold outerSmoothedJet
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)
      · rw [abs_mul, abs_pow]
        exact mul_le_mul (h4 _) (pow_le_pow_left₀ (abs_nonneg _) (hu1 s) 4) (by positivity) hB4
      · rw [abs_mul, abs_mul, abs_mul, abs_pow, show |(6 : ℝ)| = 6 by norm_num]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (h3 _) (by norm_num))
          (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hu1 s) 2) (hu2 s) (abs_nonneg _) (by positivity))
          (by positivity) (by positivity)
      · rw [abs_mul]
        refine mul_le_mul (h2 _) ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (abs_nonneg _) hB2
        · rw [abs_mul, abs_pow, show |(3 : ℝ)| = 3 by norm_num]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hu2 s) 2) (by norm_num)
        · rw [abs_mul, abs_mul, show |(4 : ℝ)| = 4 by norm_num]
          nlinarith [hu1 s, hu3 s, abs_nonneg (outerPeriodicShiftDeriv 1 s),
            abs_nonneg (outerPeriodicShiftDeriv 3 s)]
      · rw [abs_mul]; exact mul_le_mul (h1 _) (hu4 s) (abs_nonneg _) hB1
  | _ + 5 => exact ⟨0, le_rfl, fun _ _ => by simp [outerSmoothedJet]⟩

lemma hasDerivAt_outerSmoothedJet {r : ℝ} (hr1 : r < 1) (p : ℕ) {k : ℕ} (hk : k ≤ 3)
    (w s : ℝ) :
    HasDerivAt (outerSmoothedJet r p k w) (outerSmoothedJet r p (k + 1) w s) s := by
  have hdf : ∀ m : ℕ,
      HasDerivAt (fun t : ℝ => smoothedSign1DDeriv m r (√r * w + outerPeriodicShift t))
        (smoothedSign1DDeriv (m + 1) r (√r * w + outerPeriodicShift s) *
          outerPeriodicShiftDeriv 1 s) s := by
    intro m
    have h1 := hasDerivAt_smoothedSign1DDeriv hr1 m (√r * w + outerPeriodicShift s)
    have h2 : HasDerivAt (fun t : ℝ => √r * w + outerPeriodicShift t)
        (outerPeriodicShiftDeriv 1 s) s := by
      unfold outerPeriodicShift outerPeriodicShiftDeriv
      simpa using (hasDerivAt_sinePolyDeriv 8 outerHarmonicAmp outerHarmonicFreq 0 s).const_add (√r * w)
    exact h1.comp s h2
  have hdu : ∀ j : ℕ,
      HasDerivAt (outerPeriodicShiftDeriv j) (outerPeriodicShiftDeriv (j + 1) s) s :=
    fun j => hasDerivAt_sinePolyDeriv 8 outerHarmonicAmp outerHarmonicFreq j s
  interval_cases k
  · exact hdf p
  · unfold outerSmoothedJet
    convert (hdf (p + 1)).mul (hdu 1) using 1
    ring
  · unfold outerSmoothedJet
    convert ((hdf (p + 2)).mul ((hdu 1).pow 2)).add ((hdf (p + 1)).mul (hdu 2)) using 1
    dsimp only [Pi.pow_apply, Pi.mul_apply]; push_cast; ring
  · unfold outerSmoothedJet
    have hterm1 := (hdf (p + 3)).mul ((hdu 1).pow 3)
    have hterm2 := ((hdf (p + 2)).const_mul 3).mul ((hdu 1).mul (hdu 2))
    have hterm3 := (hdf (p + 1)).mul (hdu 3)
    convert (hterm1.add hterm2).add hterm3 using 1
    dsimp only [Pi.pow_apply, Pi.mul_apply]; push_cast; ring

lemma exists_fundamental_domain_8pi (s : ℝ) :
    ∃ s₀ ∈ Set.Icc (0 : ℝ) (4 * π),
      ∀ m : ℕ, |outerPeriodicShiftDeriv m s| = |outerPeriodicShiftDeriv m s₀| := by
  have hper_int : ∀ (m : ℕ) (t : ℝ) (z : ℤ),
      outerPeriodicShiftDeriv m (t + (z : ℝ) * (8 * π)) = outerPeriodicShiftDeriv m t := by
    intro m t z
    induction z using Int.induction_on with
    | zero => simp
    | succ k ih =>
        push_cast at ih ⊢
        have hrew : t + ((k : ℝ) + 1) * (8 * π) = (t + (k : ℝ) * (8 * π)) + 8 * π := by ring
        rw [hrew, outerPeriodicShiftDeriv_periodic, ih]
    | pred k ih =>
        have hstep : t + (-(k : ℝ)) * (8 * π) =
            (t + ((-((k : ℤ)) - 1 : ℤ) : ℝ) * (8 * π)) + 8 * π := by push_cast; ring
        have hp := outerPeriodicShiftDeriv_periodic m (t + ((-((k : ℤ)) - 1 : ℤ) : ℝ) * (8 * π))
        rw [← hstep] at hp
        have hi : t + (-(k : ℝ)) * (8 * π) = t + ((-(k : ℤ) : ℤ) : ℝ) * (8 * π) := by push_cast; ring
        rw [← hp, hi, ih]
  have h8pi : (0 : ℝ) < 8 * π := by positivity
  let z : ℤ := Int.floor (s / (8 * π))
  let t : ℝ := s - (z : ℝ) * (8 * π)
  have hs_eq : s = t + (z : ℝ) * (8 * π) := by dsimp [t]; ring
  have ht_lo : 0 ≤ t := by
    have := (le_div_iff₀ h8pi).mp (Int.floor_le (s / (8 * π)))
    dsimp [t]; linarith
  have ht_hi : t < 8 * π := by
    have := (div_lt_iff₀ h8pi).mp (Int.lt_floor_add_one (s / (8 * π)))
    dsimp [t]; linarith
  by_cases h4 : t ≤ 4 * π
  · refine ⟨t, ⟨ht_lo, h4⟩, fun m => ?_⟩
    rw [hs_eq, hper_int]
  · push Not at h4
    refine ⟨8 * π - t, ⟨by linarith, by linarith⟩, fun m => ?_⟩
    rw [hs_eq, hper_int]
    have ht_eq : t = 8 * π - (8 * π - t) := by ring
    conv_lhs => rw [ht_eq]
    rw [outerPeriodicShiftDeriv_antiperiodic m (8 * π - t), abs_mul]
    have hsign : |(if Even m then (-1 : ℝ) else 1)| = 1 := by
      split_ifs <;> norm_num
    rw [hsign, one_mul]

lemma integral_deg6_gaussianReal_sec3 (c₀ c₁ c₂ c₃ c₄ c₅ c₆ : ℝ) :
    (∫ z : ℝ,
      (c₀ + c₁ * z + c₂ * z ^ 2 + c₃ * z ^ 3 + c₄ * z ^ 4 + c₅ * z ^ 5 + c₆ * z ^ 6)
      ∂(gaussianReal 0 1)) =
    c₀ + c₂ + 3 * c₄ + 15 * c₆ := by
  have hint_pow : ∀ n : ℕ, Integrable (fun z : ℝ => gaussianPDFReal 0 1 z * z ^ n) := fun n => by
    simpa using integrable_eval_mul_gaussianPDFReal (Polynomial.X ^ n)
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
  simp only [smul_eq_mul]
  let f : ℕ → ℝ → ℝ := fun n z => gaussianPDFReal 0 1 z * z ^ n
  let c : ℕ → ℝ := fun n =>
    match n with
    | 0 => c₀ | 1 => c₁ | 2 => c₂ | 3 => c₃ | 4 => c₄ | 5 => c₅ | _ => c₆
  have hexpand :
      (fun z : ℝ =>
        gaussianPDFReal 0 1 z *
          (c₀ + c₁ * z + c₂ * z ^ 2 + c₃ * z ^ 3 + c₄ * z ^ 4 + c₅ * z ^ 5 + c₆ * z ^ 6)) =
      fun z : ℝ => ∑ n ∈ Finset.range 7, c n * f n z := by
    ext z; simp [Finset.sum_range_succ, c, f]; ring
  rw [hexpand, integral_finsetSum (Finset.range 7) fun n _ => (hint_pow n).const_mul (c n)]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    integral_const_mul, c]
  have h0 : ∫ z : ℝ, f 0 z = 1 := by simpa [f, oddDoubleFact] using integral_pow_two_mul_gaussianPDFReal 0
  have h1 : ∫ z : ℝ, f 1 z = 0 := by simpa [f] using integral_pow_odd_mul_gaussianPDFReal 0
  have h2 : ∫ z : ℝ, f 2 z = 1 := by simpa [f, oddDoubleFact] using integral_pow_two_mul_gaussianPDFReal 1
  have h3 : ∫ z : ℝ, f 3 z = 0 := by simpa [f] using integral_pow_odd_mul_gaussianPDFReal 1
  have h4 : ∫ z : ℝ, f 4 z = 3 := by simpa [f, oddDoubleFact] using integral_pow_two_mul_gaussianPDFReal 2
  have h5 : ∫ z : ℝ, f 5 z = 0 := by simpa [f] using integral_pow_odd_mul_gaussianPDFReal 2
  have h6 : ∫ z : ℝ, f 6 z = 15 := by simpa [f, oddDoubleFact] using integral_pow_two_mul_gaussianPDFReal 3
  rw [h0, h1, h2, h3, h4, h5, h6]; ring

lemma integral_smoothedSign1DDeriv_exact_poly {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (L : ℝ) :
    (∫ w : ℝ, (smoothedSign1DDeriv 1 r (√r * w + L)) ^ 2 ∂(gaussianReal 0 1)) =
      (2 / (π * √(1 - r ^ 2))) * Real.exp (-(L ^ 2 / (1 + r))) ∧
    (∫ w : ℝ, (smoothedSign1DDeriv 2 r (√r * w + L)) ^ 2 ∂(gaussianReal 0 1)) =
      ((2 / (π * √(1 - r ^ 2))) * (1 - r ^ 2)⁻¹) * Real.exp (-(L ^ 2 / (1 + r))) *
        (r + (1 - r) * (L ^ 2 / (1 + r))) ∧
    (∫ w : ℝ, (smoothedSign1DDeriv 3 r (√r * w + L)) ^ 2 ∂(gaussianReal 0 1)) =
      ((2 / (π * √(1 - r ^ 2))) * ((1 - r ^ 2)⁻¹) ^ 2) * Real.exp (-(L ^ 2 / (1 + r))) *
        ((2 * r ^ 2 + 1) + 2 * (1 - r) * (2 * r - 1) * (L ^ 2 / (1 + r)) +
          (1 - r) ^ 2 * (L ^ 2 / (1 + r)) ^ 2) ∧
    (∫ w : ℝ, (smoothedSign1DDeriv 4 r (√r * w + L)) ^ 2 ∂(gaussianReal 0 1)) =
      ((2 / (π * √(1 - r ^ 2))) * ((1 - r ^ 2)⁻¹) ^ 3) * Real.exp (-(L ^ 2 / (1 + r))) *
        (3 * r * (2 * r ^ 2 + 3) + 9 * (1 - r) * (2 * r ^ 2 - 2 * r + 1) * (L ^ 2 / (1 + r)) +
          3 * (1 - r) ^ 2 * (3 * r - 2) * (L ^ 2 / (1 + r)) ^ 2 +
          (1 - r) ^ 3 * (L ^ 2 / (1 + r)) ^ 3) := by
  have h1mr : 0 < 1 - r := by linarith
  have h1pr : 0 < 1 + r := by linarith
  have h1mr2 : 0 < 1 - r ^ 2 := by nlinarith
  have h1pr_ne : (1 + r : ℝ) ≠ 0 := ne_of_gt h1pr
  have h1mr_ne : (1 - r : ℝ) ≠ 0 := ne_of_gt h1mr
  have hsq_ne : √(1 - r ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1mr2)
  have hpi_ne : (π : ℝ) ≠ 0 := ne_of_gt Real.pi_pos
  have h1mr_mul : 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
  have hinv_mul : (1 - r ^ 2)⁻¹ = ((1 - r) * (1 + r))⁻¹ := by rw [h1mr_mul]
  set x : ℝ := L ^ 2 / (1 + r)
  let a : ℝ := √r / √(1 + r)
  let μ : ℝ := (√(1 - r) / (1 + r)) * L
  have ha2 : a ^ 2 = r / (1 + r) := by
    dsimp [a]; rw [div_pow, Real.sq_sqrt (le_of_lt hr0), Real.sq_sqrt (le_of_lt h1pr)]
  have hμ2 : μ ^ 2 = ((1 - r) / (1 + r)) * x := by
    dsimp [μ, x]; rw [mul_pow, div_pow, Real.sq_sqrt (le_of_lt h1mr)]
    field_simp [h1pr_ne]
  have hex : -L ^ 2 / (1 + r) = -x := by dsimp [x]; ring
  have hh0 : ∀ u : ℝ, (realHermite 0).eval u = 1 := fun u => by simp [realHermite]
  have hh1 : ∀ u : ℝ, (realHermite 1).eval u = u := fun u => by
    rw [realHermite_succ]; simp [realHermite]
  have hh2 : ∀ u : ℝ, (realHermite 2).eval u = u ^ 2 - 1 := fun u => by
    rw [show (2 : ℕ) = 1 + 1 from rfl, realHermite_succ, show (1 : ℕ) = 0 + 1 from rfl,
      realHermite_succ]; simp [realHermite]; ring
  have hh3 : ∀ u : ℝ, (realHermite 3).eval u = u ^ 3 - 3 * u := fun u => by
    have hr2 : realHermite 2 = Polynomial.X ^ 2 - 1 := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, realHermite_succ, show (1 : ℕ) = 0 + 1 from rfl,
        realHermite_succ]; simp [realHermite]; ring
    rw [show (3 : ℕ) = 2 + 1 from rfl, realHermite_succ, hr2]
    simp [Polynomial.derivative_sub, Polynomial.derivative_pow, Polynomial.derivative_X]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [integral_smoothedSign1DDeriv_succ_sq_eq hr0 hr1 0 L, hex]
    simp_rw [hh0]
    simp [pow_zero, mul_one, one_pow]
  · rw [integral_smoothedSign1DDeriv_succ_sq_eq hr0 hr1 1 L, hex]
    simp_rw [hh1]
    have hp : (fun z : ℝ => (a * z + μ) ^ 2) =
        fun z : ℝ => μ ^ 2 + (2 * a * μ) * z + a ^ 2 * z ^ 2 + 0 * z ^ 3 +
          0 * z ^ 4 + 0 * z ^ 5 + 0 * z ^ 6 := by ext z; ring
    change (2 / (π * (1 - r) ^ 1 * √(1 - r ^ 2))) * Real.exp (-x) *
      (∫ z : ℝ, (a * z + μ) ^ 2 ∂(gaussianReal 0 1)) = _
    rw [hp, integral_deg6_gaussianReal_sec3, ha2, hμ2, hinv_mul]
    field_simp [hpi_ne, h1mr_ne, h1pr_ne, hsq_ne]; ring
  · rw [integral_smoothedSign1DDeriv_succ_sq_eq hr0 hr1 2 L, hex]
    simp_rw [hh2]
    have hp : (fun z : ℝ => ((a * z + μ) ^ 2 - 1) ^ 2) =
        fun z : ℝ => (μ ^ 4 - 2 * μ ^ 2 + 1) + (4 * a * μ ^ 3 - 4 * a * μ) * z +
          (6 * a ^ 2 * μ ^ 2 - 2 * a ^ 2) * z ^ 2 + (4 * a ^ 3 * μ) * z ^ 3 +
          a ^ 4 * z ^ 4 + 0 * z ^ 5 + 0 * z ^ 6 := by ext z; ring
    change (2 / (π * (1 - r) ^ 2 * √(1 - r ^ 2))) * Real.exp (-x) *
      (∫ z : ℝ, ((a * z + μ) ^ 2 - 1) ^ 2 ∂(gaussianReal 0 1)) = _
    have ha4 : a ^ 4 = (a ^ 2) ^ 2 := by ring
    have hμ4 : μ ^ 4 = (μ ^ 2) ^ 2 := by ring
    rw [hp, integral_deg6_gaussianReal_sec3, ha4, hμ4, ha2, hμ2, hinv_mul]
    field_simp [hpi_ne, h1mr_ne, h1pr_ne, hsq_ne]; ring
  · rw [integral_smoothedSign1DDeriv_succ_sq_eq hr0 hr1 3 L, hex]
    simp_rw [hh3]
    have hp : (fun z : ℝ => ((a * z + μ) ^ 3 - 3 * (a * z + μ)) ^ 2) =
        fun z : ℝ => (μ ^ 6 - 6 * μ ^ 4 + 9 * μ ^ 2) +
          (6 * a * μ ^ 5 - 24 * a * μ ^ 3 + 18 * a * μ) * z +
          (15 * a ^ 2 * μ ^ 4 - 36 * a ^ 2 * μ ^ 2 + 9 * a ^ 2) * z ^ 2 +
          (20 * a ^ 3 * μ ^ 3 - 24 * a ^ 3 * μ) * z ^ 3 +
          (15 * a ^ 4 * μ ^ 2 - 6 * a ^ 4) * z ^ 4 +
          (6 * a ^ 5 * μ) * z ^ 5 + a ^ 6 * z ^ 6 := by ext z; ring
    change (2 / (π * (1 - r) ^ 3 * √(1 - r ^ 2))) * Real.exp (-x) *
      (∫ z : ℝ, ((a * z + μ) ^ 3 - 3 * (a * z + μ)) ^ 2 ∂(gaussianReal 0 1)) = _
    have ha4 : a ^ 4 = (a ^ 2) ^ 2 := by ring
    have ha6 : a ^ 6 = (a ^ 2) ^ 3 := by ring
    have hμ4 : μ ^ 4 = (μ ^ 2) ^ 2 := by ring
    have hμ6 : μ ^ 6 = (μ ^ 2) ^ 3 := by ring
    rw [hp, integral_deg6_gaussianReal_sec3, ha4, ha6, hμ4, hμ6, ha2, hμ2, hinv_mul]
    field_simp [hpi_ne, h1mr_ne, h1pr_ne, hsq_ne]; ring

lemma two_div_pi_le_S : (2 : ℝ) / π ≤ (twoDivPiHiS : ℝ) / (tailScale : ℝ) := by
  have hpi : (314159265358 / 100000000000 : ℝ) < π := by linarith [Real.pi_gt_d20]
  rw [div_le_div_iff₀ Real.pi_pos tailScale_real_pos]
  unfold twoDivPiHiS tailScale; push_cast; linarith

lemma pi_div_two_le_S : π / 2 ≤ (piDivTwoHiS : ℝ) / (tailScale : ℝ) := by
  have hpi : π < (314159265359 / 100000000000 : ℝ) := by linarith [Real.pi_lt_d20]
  rw [div_le_div_iff₀ (by norm_num) tailScale_real_pos]
  unfold piDivTwoHiS tailScale; push_cast; linarith

lemma invSqrt1mr2_le_S {rn : ℕ} (hrn : rn = 164 ∨ rn = 174) :
    (√(1 - ((rn : ℝ) / 200) ^ 2))⁻¹ ≤ (invSqrt1mr2HiS rn : ℝ) / (tailScale : ℝ) := by
  rcases hrn with rfl | rfl <;> push_cast
  · have hpos : (0 : ℝ) < √(1 - (164 / 200 : ℝ) ^ 2) := Real.sqrt_pos.mpr (by norm_num)
    have hInv : (0 : ℝ) < (invSqrt1mr2HiS 164 : ℝ) / (tailScale : ℝ) := by
      unfold invSqrt1mr2HiS tailScale; norm_num
    rw [inv_le_comm₀ hpos hInv, inv_div]
    rw [Real.le_sqrt (by unfold invSqrt1mr2HiS tailScale; norm_num) (by norm_num)]
    unfold invSqrt1mr2HiS tailScale; norm_num
  · have hpos : (0 : ℝ) < √(1 - (174 / 200 : ℝ) ^ 2) := Real.sqrt_pos.mpr (by norm_num)
    have hInv : (0 : ℝ) < (invSqrt1mr2HiS 174 : ℝ) / (tailScale : ℝ) := by
      unfold invSqrt1mr2HiS tailScale; norm_num
    rw [inv_le_comm₀ hpos hInv, inv_div]
    rw [Real.le_sqrt (by unfold invSqrt1mr2HiS tailScale; norm_num) (by norm_num)]
    unfold invSqrt1mr2HiS tailScale; norm_num

def checkOneRadiusBody
    (rn ew1 ew2 ew3 ew4 s1 s2 s3 s4 u1 u2 u3 u4 u1_2 u1_3 u1_4 : ℕ) : Bool :=
  ew1 * tailScale ≤ s1 * s1 &&
  ew2 * tailScale ≤ s2 * s2 &&
  ew3 * tailScale ≤ s3 * s3 &&
  ew4 * tailScale ≤ s4 * s4 &&
  s1 ≤ outerPsiCapS rn 1 0 &&
  s2 ≤ outerPsiCapS rn 2 0 &&
  s3 ≤ outerPsiCapS rn 3 0 &&
  s4 ≤ outerPsiCapS rn 4 0 &&
  tailMulHi s1 u1 ≤ outerPsiCapS rn 0 1 &&
  tailMulHi s2 u1 ≤ outerPsiCapS rn 1 1 &&
  tailMulHi s3 u1 ≤ outerPsiCapS rn 2 1 &&
  tailMulHi s4 u1 ≤ outerPsiCapS rn 3 1 &&
  tailMulHi s2 u1_2 + tailMulHi s1 u2 ≤ outerPsiCapS rn 0 2 &&
  tailMulHi s3 u1_2 + tailMulHi s2 u2 ≤ outerPsiCapS rn 1 2 &&
  tailMulHi s4 u1_2 + tailMulHi s3 u2 ≤ outerPsiCapS rn 2 2 &&
  tailMulHi s3 u1_3 + 3 * tailMulHi s2 (tailMulHi u1 u2) + tailMulHi s1 u3 ≤
    outerPsiCapS rn 0 3 &&
  tailMulHi s4 u1_3 + 3 * tailMulHi s3 (tailMulHi u1 u2) + tailMulHi s2 u3 ≤
    outerPsiCapS rn 1 3 &&
  tailMulHi s4 u1_4 + 6 * tailMulHi s3 (tailMulHi u1_2 u2) +
    tailMulHi s2 (3 * tailMulHi u2 u2 + 4 * tailMulHi u1 u3) +
    tailMulHi s1 u4 ≤ outerPsiCapS rn 0 4

lemma split_bool_and {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> simp_all

lemma pop_and_decide {a : Bool} {P : Prop} [Decidable P]
    (h : (a && decide P) = true) : a = true ∧ P := by
  rcases split_bool_and h with ⟨ha, hP⟩
  exact ⟨ha, of_decide_eq_true hP⟩

lemma checkOneRadiusBody_sound
    {rn ew1 ew2 ew3 ew4 s1 s2 s3 s4 u1 u2 u3 u4 u1_2 u1_3 u1_4 : ℕ}
    (hrn : rn = 164 ∨ rn = 174)
    (hbody : checkOneRadiusBody rn ew1 ew2 ew3 ew4 s1 s2 s3 s4 u1 u2 u3 u4 u1_2 u1_3 u1_4 = true)
    {s : ℝ}
    (hEw1 : (∫ w : ℝ, (smoothedSign1DDeriv 1 ((rn : ℝ) / 200) (√((rn : ℝ) / 200) * w + outerPeriodicShift s)) ^ 2
      ∂(gaussianReal 0 1)) ≤ (ew1 : ℝ) / (tailScale : ℝ))
    (hEw2 : (∫ w : ℝ, (smoothedSign1DDeriv 2 ((rn : ℝ) / 200) (√((rn : ℝ) / 200) * w + outerPeriodicShift s)) ^ 2
      ∂(gaussianReal 0 1)) ≤ (ew2 : ℝ) / (tailScale : ℝ))
    (hEw3 : (∫ w : ℝ, (smoothedSign1DDeriv 3 ((rn : ℝ) / 200) (√((rn : ℝ) / 200) * w + outerPeriodicShift s)) ^ 2
      ∂(gaussianReal 0 1)) ≤ (ew3 : ℝ) / (tailScale : ℝ))
    (hEw4 : (∫ w : ℝ, (smoothedSign1DDeriv 4 ((rn : ℝ) / 200) (√((rn : ℝ) / 200) * w + outerPeriodicShift s)) ^ 2
      ∂(gaussianReal 0 1)) ≤ (ew4 : ℝ) / (tailScale : ℝ))
    (hu1 : |outerPeriodicShiftDeriv 1 s| ≤ (u1 : ℝ) / (tailScale : ℝ))
    (hu2 : |outerPeriodicShiftDeriv 2 s| ≤ (u2 : ℝ) / (tailScale : ℝ))
    (hu3 : |outerPeriodicShiftDeriv 3 s| ≤ (u3 : ℝ) / (tailScale : ℝ))
    (hu4 : |outerPeriodicShiftDeriv 4 s| ≤ (u4 : ℝ) / (tailScale : ℝ))
    (hu1_2 : |(outerPeriodicShiftDeriv 1 s) ^ 2| ≤ (u1_2 : ℝ) / (tailScale : ℝ))
    (hu1_3 : |(outerPeriodicShiftDeriv 1 s) ^ 3| ≤ (u1_3 : ℝ) / (tailScale : ℝ))
    (hu1_4 : |(outerPeriodicShiftDeriv 1 s) ^ 4| ≤ (u1_4 : ℝ) / (tailScale : ℝ))
    {p k : ℕ} (hpk : p + k ≤ 4) :
    (∫ w : ℝ, (outerSmoothedJet ((rn : ℝ) / 200) p k w s) ^ 2 ∂(gaussianReal 0 1)) ≤
      ((outerPsiCapS rn p k : ℝ) / (tailScale : ℝ)) ^ 2 := by
  unfold checkOneRadiusBody at hbody
  rcases pop_and_decide hbody with ⟨hbody, hc04⟩
  rcases pop_and_decide hbody with ⟨hbody, hc13⟩
  rcases pop_and_decide hbody with ⟨hbody, hc03⟩
  rcases pop_and_decide hbody with ⟨hbody, hc22⟩
  rcases pop_and_decide hbody with ⟨hbody, hc12⟩
  rcases pop_and_decide hbody with ⟨hbody, hc02⟩
  rcases pop_and_decide hbody with ⟨hbody, hc31⟩
  rcases pop_and_decide hbody with ⟨hbody, hc21⟩
  rcases pop_and_decide hbody with ⟨hbody, hc11⟩
  rcases pop_and_decide hbody with ⟨hbody, hc01⟩
  rcases pop_and_decide hbody with ⟨hbody, hc40⟩
  rcases pop_and_decide hbody with ⟨hbody, hc30⟩
  rcases pop_and_decide hbody with ⟨hbody, hc20⟩
  rcases pop_and_decide hbody with ⟨hbody, hc10⟩
  rcases pop_and_decide hbody with ⟨hbody, hsq4⟩
  rcases pop_and_decide hbody with ⟨hbody, hsq3⟩
  rcases pop_and_decide hbody with ⟨hsq1', hsq2⟩
  have hsq1 : ew1 * tailScale ≤ s1 * s1 := of_decide_eq_true hsq1'
  let r : ℝ := (rn : ℝ) / 200
  let L : ℝ := outerPeriodicShift s
  have hr1 : r < 1 := by rcases hrn with rfl | rfl <;> dsimp [r] <;> norm_num
  have hS : (0 : ℝ) < (tailScale : ℝ) := tailScale_real_pos
  have to_sq : ∀ {I : ℝ} {ew sn : ℕ},
      I ≤ (ew : ℝ) / (tailScale : ℝ) → ew * tailScale ≤ sn * sn →
      I ≤ ((sn : ℝ) / (tailScale : ℝ)) ^ 2 := by
    intro I ew sn hI hcert
    calc
      I ≤ (ew : ℝ) / (tailScale : ℝ) := hI
      _ = ((ew * tailScale : ℕ) : ℝ) / ((tailScale : ℝ) ^ 2) := by
            push_cast; field_simp [ne_of_gt hS]
      _ ≤ ((sn * sn : ℕ) : ℝ) / ((tailScale : ℝ) ^ 2) :=
            div_le_div_of_nonneg_right (Nat.cast_le.mpr hcert) (by positivity)
      _ = ((sn : ℝ) / (tailScale : ℝ)) ^ 2 := by push_cast; ring
  have hs0 : (∫ w : ℝ, (smoothedSign1DDeriv 0 r (√r * w + L)) ^ 2 ∂(gaussianReal 0 1)) ≤ 1 := by
    have := integral_smoothedSign1DDeriv_sq_le (r := r)
      (by rcases hrn with rfl | rfl <;> dsimp [r] <;> norm_num) hr1 (m := 0) (by decide) L
    simpa [smoothedSign1DEnergyBound] using this
  have hs1 : (∫ w : ℝ, (smoothedSign1DDeriv 1 r (√r * w + L)) ^ 2 ∂(gaussianReal 0 1)) ≤
      ((s1 : ℝ) / (tailScale : ℝ)) ^ 2 := to_sq hEw1 hsq1
  have hs2 : (∫ w : ℝ, (smoothedSign1DDeriv 2 r (√r * w + L)) ^ 2 ∂(gaussianReal 0 1)) ≤
      ((s2 : ℝ) / (tailScale : ℝ)) ^ 2 := to_sq hEw2 hsq2
  have hs3 : (∫ w : ℝ, (smoothedSign1DDeriv 3 r (√r * w + L)) ^ 2 ∂(gaussianReal 0 1)) ≤
      ((s3 : ℝ) / (tailScale : ℝ)) ^ 2 := to_sq hEw3 hsq3
  have hs4 : (∫ w : ℝ, (smoothedSign1DDeriv 4 r (√r * w + L)) ^ 2 ∂(gaussianReal 0 1)) ≤
      ((s4 : ℝ) / (tailScale : ℝ)) ^ 2 := to_sq hEw4 hsq4
  have hscaled : ∀ {m sm : ℕ} {c : ℝ} {cCap : ℕ},
      (∫ w : ℝ, (smoothedSign1DDeriv m r (√r * w + L)) ^ 2 ∂(gaussianReal 0 1)) ≤
        ((sm : ℝ) / (tailScale : ℝ)) ^ 2 →
      |c| ≤ (cCap : ℝ) / (tailScale : ℝ) →
      (∫ w : ℝ, (smoothedSign1DDeriv m r (√r * w + L) * c) ^ 2 ∂(gaussianReal 0 1)) ≤
        ((tailMulHi sm cCap : ℝ) / (tailScale : ℝ)) ^ 2 := by
    intro m sm c cCap hsm hc
    have hrew : (fun w : ℝ => (smoothedSign1DDeriv m r (√r * w + L) * c) ^ 2) =
        fun w : ℝ => c ^ 2 * (smoothedSign1DDeriv m r (√r * w + L)) ^ 2 := by ext w; ring
    rw [hrew, integral_const_mul]
    have hprod : ((sm : ℝ) / (tailScale : ℝ)) * |c| ≤
        (tailMulHi sm cCap : ℝ) / (tailScale : ℝ) :=
      tailMulHi_sound (by positivity) (abs_nonneg c) le_rfl hc
    calc
      c ^ 2 * (∫ w : ℝ, (smoothedSign1DDeriv m r (√r * w + L)) ^ 2 ∂(gaussianReal 0 1))
          ≤ c ^ 2 * (((sm : ℝ) / (tailScale : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left hsm (sq_nonneg c)
      _ = (((sm : ℝ) / (tailScale : ℝ)) * |c|) ^ 2 := by rw [mul_pow, sq_abs]; ring
      _ ≤ ((tailMulHi sm cCap : ℝ) / (tailScale : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hprod 2
  have hu1u2 : |outerPeriodicShiftDeriv 1 s * outerPeriodicShiftDeriv 2 s| ≤
      (tailMulHi u1 u2 : ℝ) / (tailScale : ℝ) := by
    rw [abs_mul]; exact tailMulHi_sound (abs_nonneg _) (abs_nonneg _) hu1 hu2
  have hcap_sq : ∀ {a b : ℕ}, a ≤ b →
      ((a : ℝ) / (tailScale : ℝ)) ^ 2 ≤ ((b : ℝ) / (tailScale : ℝ)) ^ 2 := fun hab =>
    pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) (le_of_lt hS)) 2
  have hmeas_f : ∀ m : ℕ, Measurable (fun w : ℝ => smoothedSign1DDeriv m r (√r * w + L)) := fun m =>
    (continuous_smoothedSign1DDeriv hr1 m).measurable.comp ((measurable_id.const_mul _).add_const _)
  have hk2_step : ∀ {p sm2 sm1 : ℕ},
      (∫ w : ℝ, (smoothedSign1DDeriv (p + 2) r (√r * w + L)) ^ 2 ∂(gaussianReal 0 1)) ≤
        ((sm2 : ℝ) / (tailScale : ℝ)) ^ 2 →
      (∫ w : ℝ, (smoothedSign1DDeriv (p + 1) r (√r * w + L)) ^ 2 ∂(gaussianReal 0 1)) ≤
        ((sm1 : ℝ) / (tailScale : ℝ)) ^ 2 →
      (∫ w : ℝ, (smoothedSign1DDeriv (p + 2) r (√r * w + L) * (outerPeriodicShiftDeriv 1 s) ^ 2 +
        smoothedSign1DDeriv (p + 1) r (√r * w + L) * outerPeriodicShiftDeriv 2 s) ^ 2
        ∂(gaussianReal 0 1)) ≤
        (((tailMulHi sm2 u1_2 + tailMulHi sm1 u2 : ℕ) : ℝ) / (tailScale : ℝ)) ^ 2 := by
    intro p' sm2 sm1 hsm2 hsm1
    rcases exists_bound_smoothedSign1DDeriv hr1 (p' + 2) with ⟨M2, hM2, hbd2⟩
    rcases exists_bound_smoothedSign1DDeriv hr1 (p' + 1) with ⟨M1, hM1, hbd1⟩
    let Mtot := M2 * |outerPeriodicShiftDeriv 1 s ^ 2| + M1 * |outerPeriodicShiftDeriv 2 s| + 1
    let g : Fin 2 → ℝ → ℝ := ![
      fun w => smoothedSign1DDeriv (p' + 2) r (√r * w + L) * (outerPeriodicShiftDeriv 1 s) ^ 2,
      fun w => smoothedSign1DDeriv (p' + 1) r (√r * w + L) * outerPeriodicShiftDeriv 2 s]
    let b : Fin 2 → ℝ := ![
      (tailMulHi sm2 u1_2 : ℝ) / (tailScale : ℝ),
      (tailMulHi sm1 u2 : ℝ) / (tailScale : ℝ)]
    have hmink := integral_sum_sq_le_sq_sum_nonneg (μ := gaussianReal 0 1) g b (M := Mtot)
      (fun i => by fin_cases i <;> dsimp [g] <;> exact (hmeas_f _).mul_const _)
      (fun i w => by
        fin_cases i <;> dsimp [g, Mtot]
        · rw [abs_mul]
          have h1 := mul_le_mul_of_nonneg_right (hbd2 (√r * w + L)) (abs_nonneg (outerPeriodicShiftDeriv 1 s ^ 2))
          have h2 : 0 ≤ M1 * |outerPeriodicShiftDeriv 2 s| := by positivity
          linarith
        · rw [abs_mul]
          have h1 := mul_le_mul_of_nonneg_right (hbd1 (√r * w + L)) (abs_nonneg (outerPeriodicShiftDeriv 2 s))
          have h2 : 0 ≤ M2 * |outerPeriodicShiftDeriv 1 s ^ 2| := by positivity
          linarith)
      (fun i => by fin_cases i <;> dsimp [b] <;> positivity)
      (fun i => by
        fin_cases i <;> dsimp [g, b]
        · exact hscaled hsm2 hu1_2
        · exact hscaled hsm1 hu2)
    have hrew_int : (∫ w : ℝ, (smoothedSign1DDeriv (p' + 2) r (√r * w + L) * (outerPeriodicShiftDeriv 1 s) ^ 2 +
        smoothedSign1DDeriv (p' + 1) r (√r * w + L) * outerPeriodicShiftDeriv 2 s) ^ 2 ∂(gaussianReal 0 1)) =
        ∫ w : ℝ, (∑ i : Fin 2, g i w) ^ 2 ∂(gaussianReal 0 1) := by
      congr 1; ext w; simp [Fin.sum_univ_two, g]
    have hb_sum : (∑ i : Fin 2, b i) =
        ((tailMulHi sm2 u1_2 + tailMulHi sm1 u2 : ℕ) : ℝ) / (tailScale : ℝ) := by
      simp [Fin.sum_univ_two, b]; ring
    rw [hrew_int, ← hb_sum]
    exact hmink
  have hk3_step : ∀ {p sm3 sm2 sm1 : ℕ},
      (∫ w : ℝ, (smoothedSign1DDeriv (p + 3) r (√r * w + L)) ^ 2 ∂(gaussianReal 0 1)) ≤
        ((sm3 : ℝ) / (tailScale : ℝ)) ^ 2 →
      (∫ w : ℝ, (smoothedSign1DDeriv (p + 2) r (√r * w + L)) ^ 2 ∂(gaussianReal 0 1)) ≤
        ((sm2 : ℝ) / (tailScale : ℝ)) ^ 2 →
      (∫ w : ℝ, (smoothedSign1DDeriv (p + 1) r (√r * w + L)) ^ 2 ∂(gaussianReal 0 1)) ≤
        ((sm1 : ℝ) / (tailScale : ℝ)) ^ 2 →
      (∫ w : ℝ, (smoothedSign1DDeriv (p + 3) r (√r * w + L) * (outerPeriodicShiftDeriv 1 s) ^ 3 +
        3 * smoothedSign1DDeriv (p + 2) r (√r * w + L) *
          (outerPeriodicShiftDeriv 1 s * outerPeriodicShiftDeriv 2 s) +
        smoothedSign1DDeriv (p + 1) r (√r * w + L) * outerPeriodicShiftDeriv 3 s) ^ 2
        ∂(gaussianReal 0 1)) ≤
        (((tailMulHi sm3 u1_3 + 3 * tailMulHi sm2 (tailMulHi u1 u2) + tailMulHi sm1 u3 : ℕ) : ℝ) /
          (tailScale : ℝ)) ^ 2 := by
    intro p' sm3 sm2 sm1 hsm3 hsm2 hsm1
    rcases exists_bound_smoothedSign1DDeriv hr1 (p' + 3) with ⟨M3, hM3, hbd3⟩
    rcases exists_bound_smoothedSign1DDeriv hr1 (p' + 2) with ⟨M2, hM2, hbd2⟩
    rcases exists_bound_smoothedSign1DDeriv hr1 (p' + 1) with ⟨M1, hM1, hbd1⟩
    let c2 : ℝ := 3 * (outerPeriodicShiftDeriv 1 s * outerPeriodicShiftDeriv 2 s)
    let Mtot := M3 * |outerPeriodicShiftDeriv 1 s ^ 3| + M2 * |c2| + M1 * |outerPeriodicShiftDeriv 3 s| + 1
    let g : Fin 3 → ℝ → ℝ := ![
      fun w => smoothedSign1DDeriv (p' + 3) r (√r * w + L) * (outerPeriodicShiftDeriv 1 s) ^ 3,
      fun w => smoothedSign1DDeriv (p' + 2) r (√r * w + L) * c2,
      fun w => smoothedSign1DDeriv (p' + 1) r (√r * w + L) * outerPeriodicShiftDeriv 3 s]
    let b : Fin 3 → ℝ := ![
      (tailMulHi sm3 u1_3 : ℝ) / (tailScale : ℝ),
      ((3 * tailMulHi sm2 (tailMulHi u1 u2) : ℕ) : ℝ) / (tailScale : ℝ),
      (tailMulHi sm1 u3 : ℝ) / (tailScale : ℝ)]
    have hg1_sq : (∫ w : ℝ, (g 1 w) ^ 2 ∂(gaussianReal 0 1)) ≤ (b 1) ^ 2 := by
      dsimp [g, b, c2]
      have hrew : (fun w : ℝ => (smoothedSign1DDeriv (p' + 2) r (√r * w + L) *
          (3 * (outerPeriodicShiftDeriv 1 s * outerPeriodicShiftDeriv 2 s))) ^ 2) =
          fun w : ℝ => 9 * (smoothedSign1DDeriv (p' + 2) r (√r * w + L) *
            (outerPeriodicShiftDeriv 1 s * outerPeriodicShiftDeriv 2 s)) ^ 2 := by ext w; ring
      rw [hrew, integral_const_mul]
      have hsub := hscaled hsm2 hu1u2
      calc
        9 * (∫ w : ℝ, (smoothedSign1DDeriv (p' + 2) r (√r * w + L) *
            (outerPeriodicShiftDeriv 1 s * outerPeriodicShiftDeriv 2 s)) ^ 2 ∂(gaussianReal 0 1))
            ≤ 9 * (((tailMulHi sm2 (tailMulHi u1 u2) : ℝ) / (tailScale : ℝ)) ^ 2) :=
              mul_le_mul_of_nonneg_left hsub (by norm_num)
        _ = (((3 * tailMulHi sm2 (tailMulHi u1 u2) : ℕ) : ℝ) / (tailScale : ℝ)) ^ 2 := by
              push_cast; ring
    have hmink := integral_sum_sq_le_sq_sum_nonneg (μ := gaussianReal 0 1) g b (M := Mtot)
      (fun i => by fin_cases i <;> dsimp [g] <;> exact (hmeas_f _).mul_const _)
      (fun i w => by
        fin_cases i <;> dsimp [g, Mtot]
        · rw [abs_mul]
          have h1 := mul_le_mul_of_nonneg_right (hbd3 (√r * w + L)) (abs_nonneg (outerPeriodicShiftDeriv 1 s ^ 3))
          have h2 : 0 ≤ M2 * |c2| + M1 * |outerPeriodicShiftDeriv 3 s| := by positivity
          linarith
        · rw [abs_mul]
          have h1 := mul_le_mul_of_nonneg_right (hbd2 (√r * w + L)) (abs_nonneg c2)
          have h2 : 0 ≤ M3 * |outerPeriodicShiftDeriv 1 s ^ 3| + M1 * |outerPeriodicShiftDeriv 3 s| := by positivity
          linarith
        · rw [abs_mul]
          have h1 := mul_le_mul_of_nonneg_right (hbd1 (√r * w + L)) (abs_nonneg (outerPeriodicShiftDeriv 3 s))
          have h2 : 0 ≤ M3 * |outerPeriodicShiftDeriv 1 s ^ 3| + M2 * |c2| := by positivity
          linarith)
      (fun i => by fin_cases i <;> dsimp [b] <;> positivity)
      (fun i => by
        fin_cases i
        · exact hscaled hsm3 hu1_3
        · exact hg1_sq
        · exact hscaled hsm1 hu3)
    have hrew_int : (∫ w : ℝ, (smoothedSign1DDeriv (p' + 3) r (√r * w + L) * (outerPeriodicShiftDeriv 1 s) ^ 3 +
        3 * smoothedSign1DDeriv (p' + 2) r (√r * w + L) *
          (outerPeriodicShiftDeriv 1 s * outerPeriodicShiftDeriv 2 s) +
        smoothedSign1DDeriv (p' + 1) r (√r * w + L) * outerPeriodicShiftDeriv 3 s) ^ 2 ∂(gaussianReal 0 1)) =
        ∫ w : ℝ, (∑ i : Fin 3, g i w) ^ 2 ∂(gaussianReal 0 1) := by
      congr 1; ext w; simp [Fin.sum_univ_three, g, c2]; ring
    have hb_sum : (∑ i : Fin 3, b i) =
        ((tailMulHi sm3 u1_3 + 3 * tailMulHi sm2 (tailMulHi u1 u2) +
          tailMulHi sm1 u3 : ℕ) : ℝ) / (tailScale : ℝ) := by
      simp [Fin.sum_univ_three, b]; ring
    rw [hrew_int, ← hb_sum]
    exact hmink
  have hk4 : k ≤ 4 := by omega
  interval_cases k
  · unfold outerSmoothedJet
    have hp4 : p ≤ 4 := by omega
    interval_cases p
    · refine hs0.trans (le_of_eq ?_)
      rcases hrn with rfl | rfl <;> unfold outerPsiCapS tailScale <;> norm_num
    · exact hs1.trans (hcap_sq hc10)
    · exact hs2.trans (hcap_sq hc20)
    · exact hs3.trans (hcap_sq hc30)
    · exact hs4.trans (hcap_sq hc40)
  · unfold outerSmoothedJet
    have hp3 : p ≤ 3 := by omega
    interval_cases p
    · exact (hscaled hs1 hu1).trans (hcap_sq hc01)
    · exact (hscaled hs2 hu1).trans (hcap_sq hc11)
    · exact (hscaled hs3 hu1).trans (hcap_sq hc21)
    · exact (hscaled hs4 hu1).trans (hcap_sq hc31)
  · unfold outerSmoothedJet
    have hp2 : p ≤ 2 := by omega
    interval_cases p
    · exact (hk2_step hs2 hs1).trans (hcap_sq hc02)
    · exact (hk2_step hs3 hs2).trans (hcap_sq hc12)
    · exact (hk2_step hs4 hs3).trans (hcap_sq hc22)
  · unfold outerSmoothedJet
    have hp1 : p ≤ 1 := by omega
    interval_cases p
    · exact (hk3_step hs3 hs2 hs1).trans (hcap_sq hc03)
    · exact (hk3_step hs4 hs3 hs2).trans (hcap_sq hc13)
  · have hp0 : p = 0 := by omega
    subst hp0
    unfold outerSmoothedJet
    simp only [zero_add]
    rcases exists_bound_smoothedSign1DDeriv hr1 4 with ⟨M4, hM4, hbd4⟩
    rcases exists_bound_smoothedSign1DDeriv hr1 3 with ⟨M3, hM3, hbd3⟩
    rcases exists_bound_smoothedSign1DDeriv hr1 2 with ⟨M2, hM2, hbd2⟩
    rcases exists_bound_smoothedSign1DDeriv hr1 1 with ⟨M1, hM1, hbd1⟩
    let c3 : ℝ := 6 * ((outerPeriodicShiftDeriv 1 s) ^ 2 * outerPeriodicShiftDeriv 2 s)
    let c2 : ℝ := 3 * (outerPeriodicShiftDeriv 2 s) ^ 2 +
      4 * outerPeriodicShiftDeriv 1 s * outerPeriodicShiftDeriv 3 s
    let Mtot := M4 * |outerPeriodicShiftDeriv 1 s ^ 4| + M3 * |c3| + M2 * |c2| +
      M1 * |outerPeriodicShiftDeriv 4 s| + 1
    let g : Fin 4 → ℝ → ℝ := ![
      fun w => smoothedSign1DDeriv 4 r (√r * w + L) * (outerPeriodicShiftDeriv 1 s) ^ 4,
      fun w => smoothedSign1DDeriv 3 r (√r * w + L) * c3,
      fun w => smoothedSign1DDeriv 2 r (√r * w + L) * c2,
      fun w => smoothedSign1DDeriv 1 r (√r * w + L) * outerPeriodicShiftDeriv 4 s]
    let b : Fin 4 → ℝ := ![
      (tailMulHi s4 u1_4 : ℝ) / (tailScale : ℝ),
      ((6 * tailMulHi s3 (tailMulHi u1_2 u2) : ℕ) : ℝ) / (tailScale : ℝ),
      (tailMulHi s2 (3 * tailMulHi u2 u2 + 4 * tailMulHi u1 u3) : ℝ) / (tailScale : ℝ),
      (tailMulHi s1 u4 : ℝ) / (tailScale : ℝ)]
    have hu12_u2 : |(outerPeriodicShiftDeriv 1 s) ^ 2 * outerPeriodicShiftDeriv 2 s| ≤
        (tailMulHi u1_2 u2 : ℝ) / (tailScale : ℝ) := by
      rw [abs_mul]; exact tailMulHi_sound (abs_nonneg _) (abs_nonneg _) hu1_2 hu2
    have hg1_sq : (∫ w : ℝ, (g 1 w) ^ 2 ∂(gaussianReal 0 1)) ≤ (b 1) ^ 2 := by
      dsimp [g, b, c3]
      have hrew : (fun w : ℝ => (smoothedSign1DDeriv 3 r (√r * w + L) *
          (6 * ((outerPeriodicShiftDeriv 1 s) ^ 2 * outerPeriodicShiftDeriv 2 s))) ^ 2) =
          fun w : ℝ => 36 * (smoothedSign1DDeriv 3 r (√r * w + L) *
            ((outerPeriodicShiftDeriv 1 s) ^ 2 * outerPeriodicShiftDeriv 2 s)) ^ 2 := by ext w; ring
      rw [hrew, integral_const_mul]
      have hsub := hscaled hs3 hu12_u2
      calc
        36 * (∫ w : ℝ, (smoothedSign1DDeriv 3 r (√r * w + L) *
            ((outerPeriodicShiftDeriv 1 s) ^ 2 * outerPeriodicShiftDeriv 2 s)) ^ 2 ∂(gaussianReal 0 1))
            ≤ 36 * (((tailMulHi s3 (tailMulHi u1_2 u2) : ℝ) / (tailScale : ℝ)) ^ 2) :=
              mul_le_mul_of_nonneg_left hsub (by norm_num)
        _ = (((6 * tailMulHi s3 (tailMulHi u1_2 u2) : ℕ) : ℝ) / (tailScale : ℝ)) ^ 2 := by
              push_cast; ring
    have hc2_bd : |c2| ≤ ((3 * tailMulHi u2 u2 + 4 * tailMulHi u1 u3 : ℕ) : ℝ) / (tailScale : ℝ) := by
      dsimp [c2]
      have ha : |(outerPeriodicShiftDeriv 2 s) ^ 2| ≤ (tailMulHi u2 u2 : ℝ) / (tailScale : ℝ) := by
        rw [abs_pow, sq]; exact tailMulHi_sound (abs_nonneg _) (abs_nonneg _) hu2 hu2
      have hb' : |outerPeriodicShiftDeriv 1 s * outerPeriodicShiftDeriv 3 s| ≤
          (tailMulHi u1 u3 : ℝ) / (tailScale : ℝ) := by
        rw [abs_mul]; exact tailMulHi_sound (abs_nonneg _) (abs_nonneg _) hu1 hu3
      calc
        |3 * (outerPeriodicShiftDeriv 2 s) ^ 2 +
            4 * outerPeriodicShiftDeriv 1 s * outerPeriodicShiftDeriv 3 s|
            ≤ |3 * (outerPeriodicShiftDeriv 2 s) ^ 2| +
                |4 * (outerPeriodicShiftDeriv 1 s * outerPeriodicShiftDeriv 3 s)| := by
              rw [show 4 * outerPeriodicShiftDeriv 1 s * outerPeriodicShiftDeriv 3 s =
                4 * (outerPeriodicShiftDeriv 1 s * outerPeriodicShiftDeriv 3 s) by ring]
              exact abs_add_le _ _
        _ = 3 * |(outerPeriodicShiftDeriv 2 s) ^ 2| +
              4 * |outerPeriodicShiftDeriv 1 s * outerPeriodicShiftDeriv 3 s| := by
              rw [abs_mul, abs_mul]; norm_num
        _ ≤ ((3 * tailMulHi u2 u2 + 4 * tailMulHi u1 u3 : ℕ) : ℝ) / (tailScale : ℝ) := by
              push_cast; rw [add_div, mul_div_assoc, mul_div_assoc]; linarith
    have hmink := integral_sum_sq_le_sq_sum_nonneg (μ := gaussianReal 0 1) g b (M := Mtot)
      (fun i => by fin_cases i <;> dsimp [g] <;> exact (hmeas_f _).mul_const _)
      (fun i w => by
        fin_cases i <;> dsimp [g, Mtot]
        · rw [abs_mul]
          have h1 := mul_le_mul_of_nonneg_right (hbd4 (√r * w + L)) (abs_nonneg (outerPeriodicShiftDeriv 1 s ^ 4))
          have h2 : 0 ≤ M3 * |c3| + M2 * |c2| + M1 * |outerPeriodicShiftDeriv 4 s| := by positivity
          linarith
        · rw [abs_mul]
          have h1 := mul_le_mul_of_nonneg_right (hbd3 (√r * w + L)) (abs_nonneg c3)
          have h2 : 0 ≤ M4 * |outerPeriodicShiftDeriv 1 s ^ 4| + M2 * |c2| + M1 * |outerPeriodicShiftDeriv 4 s| := by positivity
          linarith
        · rw [abs_mul]
          have h1 := mul_le_mul_of_nonneg_right (hbd2 (√r * w + L)) (abs_nonneg c2)
          have h2 : 0 ≤ M4 * |outerPeriodicShiftDeriv 1 s ^ 4| + M3 * |c3| + M1 * |outerPeriodicShiftDeriv 4 s| := by positivity
          linarith
        · rw [abs_mul]
          have h1 := mul_le_mul_of_nonneg_right (hbd1 (√r * w + L)) (abs_nonneg (outerPeriodicShiftDeriv 4 s))
          have h2 : 0 ≤ M4 * |outerPeriodicShiftDeriv 1 s ^ 4| + M3 * |c3| + M2 * |c2| := by positivity
          linarith)
      (fun i => by fin_cases i <;> dsimp [b] <;> positivity)
      (fun i => by
        fin_cases i
        · exact hscaled hs4 hu1_4
        · exact hg1_sq
        · exact hscaled hs2 hc2_bd
        · exact hscaled hs1 hu4)
    have hrew_int : (∫ w : ℝ, (smoothedSign1DDeriv 4 r (√r * w + L) * (outerPeriodicShiftDeriv 1 s) ^ 4 +
        6 * smoothedSign1DDeriv 3 r (√r * w + L) *
          ((outerPeriodicShiftDeriv 1 s) ^ 2 * outerPeriodicShiftDeriv 2 s) +
        smoothedSign1DDeriv 2 r (√r * w + L) *
          (3 * (outerPeriodicShiftDeriv 2 s) ^ 2 +
            4 * outerPeriodicShiftDeriv 1 s * outerPeriodicShiftDeriv 3 s) +
        smoothedSign1DDeriv 1 r (√r * w + L) * outerPeriodicShiftDeriv 4 s) ^ 2 ∂(gaussianReal 0 1)) =
        ∫ w : ℝ, (∑ i : Fin 4, g i w) ^ 2 ∂(gaussianReal 0 1) := by
      congr 1; ext w
      simp [Fin.sum_univ_four, g, c3, c2]; ring
    rw [hrew_int]
    refine hmink.trans ?_
    have hb_sum : (∑ i : Fin 4, b i) =
        ((tailMulHi s4 u1_4 + 6 * tailMulHi s3 (tailMulHi u1_2 u2) +
          tailMulHi s2 (3 * tailMulHi u2 u2 + 4 * tailMulHi u1 u3) +
          tailMulHi s1 u4 : ℕ) : ℝ) / (tailScale : ℝ) := by
      simp [Fin.sum_univ_four, b]; ring
    rw [hb_sum]
    exact hcap_sq hc04

lemma checkOneRadiusAtBox_sound {rn lLo lHi u1 u2 u3 u4 : ℕ}
    (hrn : rn = 164 ∨ rn = 174)
    (hchk : checkOneRadiusAtBox rn lLo lHi u1 u2 u3 u4 = true)
    {s : ℝ}
    (hL_lo : (lLo : ℝ) / (tailScale : ℝ) ≤ |outerPeriodicShift s|)
    (hL_hi : |outerPeriodicShift s| ≤ (lHi : ℝ) / (tailScale : ℝ))
    (hu1 : |outerPeriodicShiftDeriv 1 s| ≤ (u1 : ℝ) / (tailScale : ℝ))
    (hu2 : |outerPeriodicShiftDeriv 2 s| ≤ (u2 : ℝ) / (tailScale : ℝ))
    (hu3 : |outerPeriodicShiftDeriv 3 s| ≤ (u3 : ℝ) / (tailScale : ℝ))
    (hu4 : |outerPeriodicShiftDeriv 4 s| ≤ (u4 : ℝ) / (tailScale : ℝ))
    {p k : ℕ} (hpk : p + k ≤ 4) :
    (∫ w : ℝ, (outerSmoothedJet ((rn : ℝ) / 200) p k w s) ^ 2 ∂(gaussianReal 0 1)) ≤
      ((outerPsiCapS rn p k : ℝ) / (tailScale : ℝ)) ^ 2 := by
  let r : ℝ := (rn : ℝ) / 200
  have hr0 : 0 < r := by rcases hrn with rfl | rfl <;> dsimp [r] <;> norm_num
  have hr1 : r < 1 := by rcases hrn with rfl | rfl <;> dsimp [r] <;> norm_num
  have hS : (0 : ℝ) < (tailScale : ℝ) := tailScale_real_pos
  let inv1mr2 := (40000 * tailScale + (40000 - rn * rn) - 1) / (40000 - rn * rn)
  let p1 := tailMulHi twoDivPiHiS (invSqrt1mr2HiS rn)
  let p2 := tailMulHi p1 inv1mr2
  let p3 := tailMulHi p2 inv1mr2
  let p4 := tailMulHi p3 inv1mr2
  let q2_0 := (rn * tailScale + 199) / 200
  let q2_1 := ((200 - rn) * tailScale + 199) / 200
  let q3_0 := ((2 * rn * rn + 40000) * tailScale + 39999) / 40000
  let q3_1 := ((2 * (200 - rn) * (2 * rn - 200)) * tailScale + 39999) / 40000
  let q3_2 := (((200 - rn) * (200 - rn)) * tailScale + 39999) / 40000
  let d3 := 8000000
  let q4_0 := ((3 * rn * (2 * rn * rn + 120000)) * tailScale + d3 - 1) / d3
  let q4_1 := ((9 * (200 - rn) * (2 * rn * rn + 40000 - 400 * rn)) * tailScale + d3 - 1) / d3
  let q4_2 := ((3 * ((200 - rn) * (200 - rn)) * (3 * rn - 400)) * tailScale + d3 - 1) / d3
  let q4_3 := (((200 - rn) * (200 - rn) * (200 - rn)) * tailScale + d3 - 1) / d3
  let ehi := expNegHiS (tailMulLo lLo lLo * 200) (tailScale * (200 + rn))
  let xHi := (tailMulHi lHi lHi * 200 + (200 + rn) - 1) / (200 + rn)
  let x2Hi := tailMulHi xHi xHi
  let x3Hi := tailMulHi x2Hi xHi
  let ew1 := tailMulHi p1 ehi
  let ew2 := tailMulHi (tailMulHi p2 ehi) (q2_0 + tailMulHi q2_1 xHi)
  let ew3 := tailMulHi (tailMulHi p3 ehi)
    (q3_0 + tailMulHi q3_1 xHi + tailMulHi q3_2 x2Hi)
  let ew4 := tailMulHi (tailMulHi p4 ehi)
    (q4_0 + tailMulHi q4_1 xHi + tailMulHi q4_2 x2Hi + tailMulHi q4_3 x3Hi)
  let u1_2 := tailMulHi u1 u1
  let u1_3 := tailMulHi u1_2 u1
  let u1_4 := tailMulHi u1_2 u1_2
  let L : ℝ := outerPeriodicShift s
  let x : ℝ := L ^ 2 / (1 + r)
  have hx_nn : 0 ≤ x := by dsimp [x]; positivity
  have h1pr_eq : 1 + r = ((200 + rn : ℕ) : ℝ) / 200 := by dsimp [r]; push_cast; ring
  have h200pr_pos : 0 < 200 + rn := by omega
  have hexp_x : Real.exp (-x) ≤ (ehi : ℝ) / (tailScale : ℝ) := by
    have hL2_lo : (tailMulLo lLo lLo : ℝ) / (tailScale : ℝ) ≤ L ^ 2 := by
      rw [← sq_abs]; exact tailMulLo_sound hL_lo (by positivity)
    have hx_lo : ((tailMulLo lLo lLo * 200 : ℕ) : ℝ) / ((tailScale * (200 + rn) : ℕ) : ℝ) ≤ x := by
      dsimp [x]; rw [h1pr_eq]
      have h1 : ((tailMulLo lLo lLo * 200 : ℕ) : ℝ) / ((tailScale * (200 + rn) : ℕ) : ℝ) =
          ((tailMulLo lLo lLo : ℝ) / (tailScale : ℝ)) / (((200 + rn : ℕ) : ℝ) / 200) := by
        push_cast; field_simp [ne_of_gt hS]
      rw [h1]; exact div_le_div_of_nonneg_right hL2_lo (by positivity)
    have hneg_rew : -((tailMulLo lLo lLo * 200 : ℕ) : ℝ) / ((tailScale * (200 + rn) : ℕ) : ℝ) =
        -(((tailMulLo lLo lLo * 200 : ℕ) : ℝ) / ((tailScale * (200 + rn) : ℕ) : ℝ)) := by ring
    exact (Real.exp_le_exp.mpr (neg_le_neg hx_lo)).trans
      (by rw [← hneg_rew]; exact exp_neg_le_expNegHiS _ _ (Nat.mul_pos tailScale_pos h200pr_pos))
  have hx_hi : x ≤ (xHi : ℝ) / (tailScale : ℝ) := by
    have hL2_hi : L ^ 2 ≤ (tailMulHi lHi lHi : ℝ) / (tailScale : ℝ) := by
      rw [← sq_abs, sq]; exact tailMulHi_sound (abs_nonneg L) (abs_nonneg L) hL_hi hL_hi
    calc
      x = L ^ 2 / (((200 + rn : ℕ) : ℝ) / 200) := by dsimp [x]; rw [h1pr_eq]
      _ ≤ ((tailMulHi lHi lHi : ℝ) / (tailScale : ℝ)) / (((200 + rn : ℕ) : ℝ) / 200) :=
            div_le_div_of_nonneg_right hL2_hi (by positivity)
      _ = (((tailMulHi lHi lHi * 200 : ℕ) : ℝ) / ((200 + rn : ℕ) : ℝ)) / (tailScale : ℝ) := by
            push_cast; field_simp [ne_of_gt hS]
      _ ≤ (xHi : ℝ) / (tailScale : ℝ) :=
            div_le_div_of_nonneg_right (real_div_le_nat_ceil_div h200pr_pos) (le_of_lt hS)
  have hx2_hi : x ^ 2 ≤ (x2Hi : ℝ) / (tailScale : ℝ) := by
    rw [sq]; exact tailMulHi_sound hx_nn hx_nn hx_hi hx_hi
  have hx3_hi : x ^ 3 ≤ (x3Hi : ℝ) / (tailScale : ℝ) := by
    rw [show x ^ 3 = x ^ 2 * x by ring]
    exact tailMulHi_sound (sq_nonneg x) hx_nn hx2_hi hx_hi
  have hp1_le : 2 / (π * √(1 - r ^ 2)) ≤ (p1 : ℝ) / (tailScale : ℝ) := by
    have hrew : 2 / (π * √(1 - r ^ 2)) = ((2 : ℝ) / π) * (√(1 - r ^ 2))⁻¹ := by ring
    rw [hrew]
    exact tailMulHi_sound (by positivity) (by positivity) two_div_pi_le_S (invSqrt1mr2_le_S hrn)
  have hinv_le : (1 - r ^ 2)⁻¹ ≤ (inv1mr2 : ℝ) / (tailScale : ℝ) := by
    dsimp only [r, inv1mr2]
    rcases hrn with rfl | rfl <;> unfold tailScale <;> norm_num
  have h1mr2_pos : 0 < 1 - r ^ 2 := by
    dsimp only [r]
    rcases hrn with rfl | rfl <;> norm_num
  have hp2_le : (2 / (π * √(1 - r ^ 2))) * (1 - r ^ 2)⁻¹ ≤ (p2 : ℝ) / (tailScale : ℝ) :=
    tailMulHi_sound (by positivity) (by positivity) hp1_le hinv_le
  have hp3_le : (2 / (π * √(1 - r ^ 2))) * ((1 - r ^ 2)⁻¹) ^ 2 ≤ (p3 : ℝ) / (tailScale : ℝ) := by
    rw [show ((1 - r ^ 2)⁻¹) ^ 2 = (1 - r ^ 2)⁻¹ * (1 - r ^ 2)⁻¹ by ring, ← mul_assoc]
    exact tailMulHi_sound (by positivity) (by positivity) hp2_le hinv_le
  have hp4_le : (2 / (π * √(1 - r ^ 2))) * ((1 - r ^ 2)⁻¹) ^ 3 ≤ (p4 : ℝ) / (tailScale : ℝ) := by
    rw [show ((1 - r ^ 2)⁻¹) ^ 3 = ((1 - r ^ 2)⁻¹) ^ 2 * (1 - r ^ 2)⁻¹ by ring, ← mul_assoc]
    exact tailMulHi_sound (by positivity) (by positivity) hp3_le hinv_le
  have hq_bounds :
      r ≤ (q2_0 : ℝ) / (tailScale : ℝ) ∧
      0 ≤ 1 - r ∧ 1 - r ≤ (q2_1 : ℝ) / (tailScale : ℝ) ∧
      2 * r ^ 2 + 1 ≤ (q3_0 : ℝ) / (tailScale : ℝ) ∧
      0 ≤ 2 * (1 - r) * (2 * r - 1) ∧ 2 * (1 - r) * (2 * r - 1) ≤ (q3_1 : ℝ) / (tailScale : ℝ) ∧
      0 ≤ (1 - r) ^ 2 ∧ (1 - r) ^ 2 ≤ (q3_2 : ℝ) / (tailScale : ℝ) ∧
      3 * r * (2 * r ^ 2 + 3) ≤ (q4_0 : ℝ) / (tailScale : ℝ) ∧
      0 ≤ 9 * (1 - r) * (2 * r ^ 2 - 2 * r + 1) ∧
      9 * (1 - r) * (2 * r ^ 2 - 2 * r + 1) ≤ (q4_1 : ℝ) / (tailScale : ℝ) ∧
      0 ≤ 3 * (1 - r) ^ 2 * (3 * r - 2) ∧
      3 * (1 - r) ^ 2 * (3 * r - 2) ≤ (q4_2 : ℝ) / (tailScale : ℝ) ∧
      0 ≤ (1 - r) ^ 3 ∧ (1 - r) ^ 3 ≤ (q4_3 : ℝ) / (tailScale : ℝ) := by
    dsimp only [r, q2_0, q2_1, q3_0, q3_1, q3_2, q4_0, q4_1, q4_2, q4_3, d3]
    rcases hrn with rfl | rfl <;> unfold tailScale <;> norm_num
  rcases hq_bounds with ⟨hq20, h1mr_nn, hq21, hq30, hq31_nn, hq31, hq32_nn, hq32,
    hq40, hq41_nn, hq41, hq42_nn, hq42, hq43_nn, hq43⟩
  rcases integral_smoothedSign1DDeriv_exact_poly hr0 hr1 L with ⟨he1, he2, he3, he4⟩
  have hEw1 : (∫ w : ℝ, (smoothedSign1DDeriv 1 r (√r * w + L)) ^ 2 ∂(gaussianReal 0 1)) ≤
      (ew1 : ℝ) / (tailScale : ℝ) := by
    rw [he1]; exact tailMulHi_sound (by positivity) (Real.exp_nonneg _) hp1_le hexp_x
  have hEw2 : (∫ w : ℝ, (smoothedSign1DDeriv 2 r (√r * w + L)) ^ 2 ∂(gaussianReal 0 1)) ≤
      (ew2 : ℝ) / (tailScale : ℝ) := by
    rw [he2]
    have hpe := tailMulHi_sound (by positivity) (Real.exp_nonneg _) hp2_le hexp_x
    have hqx : r + (1 - r) * x ≤ ((q2_0 + tailMulHi q2_1 xHi : ℕ) : ℝ) / (tailScale : ℝ) := by
      have h1 := tailMulHi_sound h1mr_nn hx_nn hq21 hx_hi
      push_cast; rw [add_div]
      exact add_le_add hq20 h1
    exact tailMulHi_sound (by positivity) (add_nonneg (le_of_lt hr0) (mul_nonneg h1mr_nn hx_nn)) hpe hqx
  have hEw3 : (∫ w : ℝ, (smoothedSign1DDeriv 3 r (√r * w + L)) ^ 2 ∂(gaussianReal 0 1)) ≤
      (ew3 : ℝ) / (tailScale : ℝ) := by
    rw [he3]
    have hpe := tailMulHi_sound (by positivity) (Real.exp_nonneg _) hp3_le hexp_x
    have hqx : (2 * r ^ 2 + 1) + 2 * (1 - r) * (2 * r - 1) * x + (1 - r) ^ 2 * x ^ 2 ≤
        ((q3_0 + tailMulHi q3_1 xHi + tailMulHi q3_2 x2Hi : ℕ) : ℝ) / (tailScale : ℝ) := by
      have h1 := tailMulHi_sound hq31_nn hx_nn hq31 hx_hi
      have h2 := tailMulHi_sound hq32_nn (sq_nonneg x) hq32 hx2_hi
      push_cast; rw [add_div, add_div]
      exact add_le_add (add_le_add hq30 h1) h2
    have hqx_nn : 0 ≤ (2 * r ^ 2 + 1) + 2 * (1 - r) * (2 * r - 1) * x + (1 - r) ^ 2 * x ^ 2 :=
      add_nonneg (add_nonneg (by positivity) (mul_nonneg hq31_nn hx_nn))
        (mul_nonneg hq32_nn (sq_nonneg x))
    exact tailMulHi_sound (by positivity) hqx_nn hpe hqx
  have hEw4 : (∫ w : ℝ, (smoothedSign1DDeriv 4 r (√r * w + L)) ^ 2 ∂(gaussianReal 0 1)) ≤
      (ew4 : ℝ) / (tailScale : ℝ) := by
    rw [he4]
    have hpe := tailMulHi_sound (by positivity) (Real.exp_nonneg _) hp4_le hexp_x
    have hqx : 3 * r * (2 * r ^ 2 + 3) + 9 * (1 - r) * (2 * r ^ 2 - 2 * r + 1) * x +
        3 * (1 - r) ^ 2 * (3 * r - 2) * x ^ 2 + (1 - r) ^ 3 * x ^ 3 ≤
        ((q4_0 + tailMulHi q4_1 xHi + tailMulHi q4_2 x2Hi + tailMulHi q4_3 x3Hi : ℕ) : ℝ) /
          (tailScale : ℝ) := by
      have h1 := tailMulHi_sound hq41_nn hx_nn hq41 hx_hi
      have h2 := tailMulHi_sound hq42_nn (sq_nonneg x) hq42 hx2_hi
      have h3 := tailMulHi_sound hq43_nn (by positivity) hq43 hx3_hi
      push_cast; rw [add_div, add_div, add_div]
      exact add_le_add (add_le_add (add_le_add hq40 h1) h2) h3
    have hqx_nn : 0 ≤ 3 * r * (2 * r ^ 2 + 3) + 9 * (1 - r) * (2 * r ^ 2 - 2 * r + 1) * x +
        3 * (1 - r) ^ 2 * (3 * r - 2) * x ^ 2 + (1 - r) ^ 3 * x ^ 3 :=
      add_nonneg
        (add_nonneg
          (add_nonneg (by positivity) (mul_nonneg hq41_nn hx_nn))
          (mul_nonneg hq42_nn (sq_nonneg x)))
        (mul_nonneg hq43_nn (by positivity))
    exact tailMulHi_sound (by positivity) hqx_nn hpe hqx
  have hu1_2 : |(outerPeriodicShiftDeriv 1 s) ^ 2| ≤ (u1_2 : ℝ) / (tailScale : ℝ) := by
    rw [abs_pow, sq]; exact tailMulHi_sound (abs_nonneg _) (abs_nonneg _) hu1 hu1
  have hu1_3 : |(outerPeriodicShiftDeriv 1 s) ^ 3| ≤ (u1_3 : ℝ) / (tailScale : ℝ) := by
    rw [show (outerPeriodicShiftDeriv 1 s) ^ 3 = (outerPeriodicShiftDeriv 1 s) ^ 2 * outerPeriodicShiftDeriv 1 s by ring, abs_mul]
    exact tailMulHi_sound (abs_nonneg _) (abs_nonneg _) hu1_2 hu1
  have hu1_4 : |(outerPeriodicShiftDeriv 1 s) ^ 4| ≤ (u1_4 : ℝ) / (tailScale : ℝ) := by
    rw [show (outerPeriodicShiftDeriv 1 s) ^ 4 = (outerPeriodicShiftDeriv 1 s) ^ 2 * (outerPeriodicShiftDeriv 1 s) ^ 2 by ring, abs_mul]
    exact tailMulHi_sound (abs_nonneg _) (abs_nonneg _) hu1_2 hu1_2
  exact checkOneRadiusBody_sound hrn hchk hEw1 hEw2 hEw3 hEw4
    hu1 hu2 hu3 hu4 hu1_2 hu1_3 hu1_4 hpk

def outerCommonDen : ℕ := 5250000000000000000

def outerAmpNumSign : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | 2 => 1
  | 3 => 0
  | 4 => 0
  | 5 => 1
  | 6 => 0
  | 7 => 1
  | _ => 1

def outerAmpNumMag : ℕ → ℕ
  | 0 => 25122070312500000000
  | 1 => 1674804687500000000
  | 2 => 200976562500000000
  | 3 => 14648437500000000
  | 4 => 717848030037832050
  | 5 => 441527160963884100
  | 6 => 224377244974975785
  | 7 => 80130411533512599
  | _ => 0

def outerFreqNum : ℕ → ℕ
  | 0 => 1 | 1 => 3 | 2 => 5 | 3 => 7 | 4 => 8 | 5 => 16 | 6 => 24 | 7 => 32
  | _ => 0

lemma outerHarmonic_nat_eq {i : ℕ} (hi : i < 8) :
    outerHarmonicAmp i =
      (signedFromSignMag (outerAmpNumSign i) (outerAmpNumMag i) : ℝ) / (outerCommonDen : ℝ) ∧
    outerHarmonicFreq i = (outerFreqNum i : ℝ) / 4 := by
  interval_cases i <;>
    simp only [outerHarmonicAmp, outerHarmonicFreq, ramp8PiCoeff, pengOuterAmp,
      outerAmpNumSign, outerAmpNumMag, outerFreqNum, outerCommonDen, signedFromSignMag] <;>
    norm_num

def checkOutAmpNat (m i : ℕ) : Bool :=
  let den := outerCommonDen * (4 ^ m)
  let exSign := outerAmpNumSign i
  let exMag := tailScale * outerAmpNumMag i * ((outerFreqNum i) ^ m)
  if exSign == 1 then
    (outAmpSign m i == 1) &&
    (outAmpMag m i * den ≤ exMag) &&
    (exMag ≤ outAmpMag m i * den + den)
  else
    (outAmpSign m i == 0) &&
    (exMag ≤ outAmpMag m i * den) &&
    (outAmpMag m i * den ≤ exMag + den)

lemma checkOutAmpNat_all :
    ((List.range 5).all fun m => (List.range 8).all fun i => checkOutAmpNat m i) = true := by
  decide +kernel

lemma outAmp_sound (m : ℕ) (hm4 : m ≤ 4) :
    (∀ i, outAmpSign m i ≤ 1) ∧
    (∀ i, i < 8 →
      0 ≤ (tailScale : ℝ) * (outerHarmonicAmp i * (outerHarmonicFreq i) ^ m) -
          (signedFromSignMag (outAmpSign m i) (outAmpMag m i) : ℝ) ∧
      (tailScale : ℝ) * (outerHarmonicAmp i * (outerHarmonicFreq i) ^ m) -
          (signedFromSignMag (outAmpSign m i) (outAmpMag m i) : ℝ) ≤ 1) := by
  constructor
  · intro i; unfold outAmpSign; split <;> decide
  · intro i hi
    have hall := checkOutAmpNat_all
    simp only [List.all_eq_true, List.mem_range] at hall
    have hchk := hall m (by omega) i hi
    unfold checkOutAmpNat at hchk
    rcases outerHarmonic_nat_eq hi with ⟨hA, hF⟩
    rw [hA, hF]
    set den : ℕ := outerCommonDen * (4 ^ m)
    have hden_pos : (0 : ℝ) < (den : ℝ) := by dsimp [den, outerCommonDen]; positivity
    have hcd_ne : (outerCommonDen : ℝ) ≠ 0 :=
      ne_of_gt (Nat.cast_pos.mpr (by unfold outerCommonDen; decide))
    have hex_rew :
        (tailScale : ℝ) * (((signedFromSignMag (outerAmpNumSign i) (outerAmpNumMag i) : ℝ) /
          (outerCommonDen : ℝ)) * ((outerFreqNum i : ℝ) / 4) ^ m) =
        ((signedFromSignMag (outerAmpNumSign i)
          (tailScale * outerAmpNumMag i * (outerFreqNum i) ^ m) : ℤ) : ℝ) / (den : ℝ) := by
      rw [div_pow]; dsimp [den, signedFromSignMag]
      cases (outerAmpNumSign i == 1) <;> simp <;> field_simp [hcd_ne]
    rw [hex_rew]
    dsimp only at hchk
    cases heS : (outerAmpNumSign i == 1)
    · rw [heS] at hchk
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨hfS, h1⟩, h2⟩
      have h1r : ((tailScale * outerAmpNumMag i * outerFreqNum i ^ m : ℕ) : ℝ) ≤
          ((outAmpMag m i * den : ℕ) : ℝ) := Nat.cast_le.mpr h1
      have h2r : ((outAmpMag m i * den : ℕ) : ℝ) ≤
          ((tailScale * outerAmpNumMag i * outerFreqNum i ^ m + den : ℕ) : ℝ) := Nat.cast_le.mpr h2
      unfold signedFromSignMag
      rw [heS, show (outAmpSign m i == 1) = false by rw [hfS]; rfl]
      simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_neg, Int.cast_natCast]
      push_cast at h1r h2r ⊢
      constructor
      · rw [sub_nonneg, neg_div, neg_le_neg_iff, div_le_iff₀ hden_pos]; linarith
      · rw [sub_le_iff_le_add, div_le_iff₀ hden_pos]; linarith
    · rw [heS] at hchk
      simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨hfS, h1⟩, h2⟩
      have h1r : ((outAmpMag m i * den : ℕ) : ℝ) ≤
          ((tailScale * outerAmpNumMag i * outerFreqNum i ^ m : ℕ) : ℝ) := Nat.cast_le.mpr h1
      have h2r : ((tailScale * outerAmpNumMag i * outerFreqNum i ^ m : ℕ) : ℝ) ≤
          ((outAmpMag m i * den + den : ℕ) : ℝ) := Nat.cast_le.mpr h2
      unfold signedFromSignMag
      rw [heS, show (outAmpSign m i == 1) = true by rw [hfS]; rfl]
      simp only [↓reduceIte, Int.cast_natCast]
      push_cast at h1r h2r ⊢
      constructor
      · rw [sub_nonneg, le_div_iff₀ hden_pos]; linarith
      · rw [sub_le_iff_le_add, div_le_iff₀ hden_pos]; linarith

lemma outerDerivBound_le_S (m : ℕ) (hm : m ≤ 5) :
    outerDerivBound m ≤ (outerDerivBoundS m : ℝ) / (tailScale : ℝ) := by
  interval_cases m <;> dsimp [outerDerivBound, outerDerivBoundS, tailScale] <;> norm_num

lemma pop_guards_outer
    {c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 tail : Bool}
    (h : (if (!c0 || !c1) = true then false else
          if (!c2) = true then false else
          if (!c3) = true then false else
          if (!c4) = true then false else
          if (!c5) = true then false else
          if (!c6) = true then false else
          if (!c7) = true then false else
          if (!c8) = true then false else
          if (!c9) = true then false else
          if (!c10) = true then false else
          if (c11 && c12) = true then tail else false) = true) :
    c0 = true ∧ c1 = true ∧ c2 = true ∧ c3 = true ∧ c4 = true ∧ c5 = true ∧
    c6 = true ∧ c7 = true ∧ c8 = true ∧ c9 = true ∧ c10 = true ∧
    c11 = true ∧ c12 = true ∧ tail = true := by
  cases c0 <;> simp at h
  cases c1 <;> simp at h
  cases c2 <;> simp at h
  cases c3 <;> simp at h
  cases c4 <;> simp at h
  cases c5 <;> simp at h
  cases c6 <;> simp at h
  cases c7 <;> simp at h
  cases c8 <;> simp at h
  cases c9 <;> simp at h
  cases c10 <;> simp at h
  cases c11 <;> simp at h
  cases c12 <;> simp at h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h⟩

lemma runOuter512_spec :
    ∀ (rem : ℕ), rem ≤ 512 →
      ∀ (zCur zStep : ℕ),
        validCSR zStep = true →
        ComplexBallS (circleExp ((2514 : ℝ) / 409600)) (unpackCSR zStep) →
        ((512 - rem) % 16 ≠ 0 →
          validCSR zCur = true ∧
          ComplexBallS (circleExp ((((2 * (512 - rem) + 1) * 1257 : ℕ) : ℝ) / 409600))
            (unpackCSR zCur)) →
        runOuter512 rem zCur zStep = true →
        ∀ (b : ℕ), 512 - rem ≤ b → b < 512 →
          ∀ s₁ ∈ Set.Icc (((b * 1257 : ℕ) : ℝ) / 51200) ((((b + 1) * 1257 : ℕ) : ℝ) / 51200),
            ∀ (s : ℝ), (∀ m : ℕ, |outerPeriodicShiftDeriv m s| = |outerPeriodicShiftDeriv m s₁|) →
              ∀ {rn : ℕ}, (rn = 164 ∨ rn = 174) →
                ∀ {p k : ℕ}, p + k ≤ 4 →
                  (∫ w : ℝ, (outerSmoothedJet ((rn : ℝ) / 200) p k w s) ^ 2 ∂(gaussianReal 0 1)) ≤
                    ((outerPsiCapS rn p k : ℝ) / (tailScale : ℝ)) ^ 2
  | 0, _, _, _, _, _, _, _, b, hb1, hb2 => by omega
  | rem + 1, hrem, zCur, zStep, hvStep, hzStep, hzCur, hrun, b_idx, hb_lo, hb_hi => by
      set b := 512 - (rem + 1)
      have hb_lt : b < 512 := by omega
      set okInit := if b % 16 == 0 then trigNat12Valid ((2 * b + 1) * 1257) 409600 else true
      set z1 := if b % 16 == 0 then trigNat12 ((2 * b + 1) * 1257) 409600 else zCur
      set z2 := cMulNat z1 z1
      set z3 := cMulNat z2 z1
      set z5 := cMulNat z3 z2
      set z7 := cMulNat z5 z2
      set z8 := cMulNat z7 z1
      set z16 := cMulNat z8 z8
      set z24 := cMulNat z16 z8
      set z32 := cMulNat z16 z16
      set zbs : List ℕ := [z1, z3, z5, z7, z8, z16, z24, z32]
      set res0 := evalAbsErrNat 0 (outAmpSign 0) (outAmpMag 0) zbs
      set rad0 := ((0x3fffffff + res0.2) >>> 30) + 1 +
        (102399 + outerDerivBoundS 1 * 1257) / 102400
      set lLo := (res0.1 >>> 30) - rad0
      set lHi := ((0x3fffffff + res0.1) >>> 30) + rad0
      set u1 := evalUbNat 1 ((102399 + outerDerivBoundS 2 * 1257) / 102400)
        (outAmpSign 1) (outAmpMag 1) zbs
      set u2 := evalUbNat 2 ((102399 + outerDerivBoundS 3 * 1257) / 102400)
        (outAmpSign 2) (outAmpMag 2) zbs
      set u3 := evalUbNat 3 ((102399 + outerDerivBoundS 4 * 1257) / 102400)
        (outAmpSign 3) (outAmpMag 3) zbs
      set u4 := evalUbNat 4 ((102399 + outerDerivBoundS 5 * 1257) / 102400)
        (outAmpSign 4) (outAmpMag 4) zbs
      set zNext := cMulNat z1 zStep
      have hrun_def : runOuter512 (rem + 1) zCur zStep =
        (if (!okInit || !validCSR z1) = true then false else
         if (!validCSR z2) = true then false else
         if (!validCSR z3) = true then false else
         if (!validCSR z5) = true then false else
         if (!validCSR z7) = true then false else
         if (!validCSR z8) = true then false else
         if (!validCSR z16) = true then false else
         if (!validCSR z24) = true then false else
         if (!validCSR z32) = true then false else
         if (!validCSR zNext) = true then false else
         if (checkOneRadiusAtBox 164 lLo lHi u1 u2 u3 u4 &&
             checkOneRadiusAtBox 174 lLo lHi u1 u2 u3 u4) = true then
           runOuter512 rem zNext zStep
         else false) := rfl
      rcases pop_guards_outer (hrun_def ▸ hrun) with
        ⟨hokInit, hv1, hv2, hv3, hv5, hv7, hv8, hv16, hv24, hv32, hvNext, hc164, hc174, htail⟩
      have hz1 : ComplexBallS (circleExp ((((2 * b + 1) * 1257 : ℕ) : ℝ) / 409600)) (unpackCSR z1) := by
        by_cases hmod : b % 16 = 0
        · have hbeq : (b % 16 == 0) = true := beq_iff_eq.mpr hmod
          have hok : trigNat12Valid ((2 * b + 1) * 1257) 409600 = true := by
            dsimp [okInit] at hokInit; rwa [hbeq, ite_eq_left rfl] at hokInit
          have h1 : z1 = trigNat12 ((2 * b + 1) * 1257) 409600 := by
            dsimp [z1]; rw [hbeq, ite_eq_left rfl]
          rw [h1]
          exact (trigNat12_sound (by decide) (by omega) hok).2
        · have hbeq : (b % 16 == 0) = false := beq_eq_false_iff_ne.mpr hmod
          have h1 : z1 = zCur := by dsimp [z1]; rw [hbeq]; rfl
          rw [h1]; exact (hzCur hmod).2
      by_cases hbb : b_idx = b
      · subst hbb
        intro s₁ hs₁ s hs_eq rn hrn p k hpk
        have hS : (0 : ℝ) < (tailScale : ℝ) := tailScale_real_pos
        set wBase : ℂ := circleExp ((((2 * b + 1) * 1257 : ℕ) : ℝ) / 409600)
        have hz2 := cMulNat_sound hv1 hv1 hv2 hz1 hz1
        have hz3 := cMulNat_sound hv2 hv1 hv3 hz2 hz1
        have hz5 := cMulNat_sound hv3 hv2 hv5 hz3 hz2
        have hz7 := cMulNat_sound hv5 hv2 hv7 hz5 hz2
        have hz8 := cMulNat_sound hv7 hv1 hv8 hz7 hz1
        have hz16 := cMulNat_sound hv8 hv8 hv16 hz8 hz8
        have hz24 := cMulNat_sound hv16 hv8 hv24 hz16 hz8
        have hz32 := cMulNat_sound hv16 hv16 hv32 hz16 hz16
        let s₀ : ℝ := (((2 * b + 1) * 1257 : ℕ) : ℝ) / 102400
        have hdist : |s₁ - s₀| ≤ 1257 / 102400 := by
          rcases hs₁ with ⟨hlo, hhi⟩
          dsimp [s₀]; push_cast at hlo hhi ⊢
          rw [abs_le]; constructor <;> linarith
        have hzb_all : ∀ i, i < 8 →
            ComplexBallS (circleExp (outerHarmonicFreq i * s₀)) (unpackCSR (zbs.getD i 0)) := by
          have hw_pow : ∀ j : ℕ, circleExp (((j : ℝ) / 4) * s₀) = wBase ^ j := by
            intro j; dsimp [wBase, s₀]; rw [circleExp_pow]; unfold circleExp
            congr 2; push_cast; ring
          intro i hi
          rw [(outerHarmonic_nat_eq hi).2, hw_pow (outerFreqNum i)]
          interval_cases i <;>
            simp only [outerFreqNum, zbs, List.getD, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD]
          · rw [pow_one]; exact hz1
          · rw [show wBase ^ 3 = (wBase * wBase) * wBase by ring]; exact hz3
          · rw [show wBase ^ 5 = ((wBase * wBase) * wBase) * (wBase * wBase) by ring]; exact hz5
          · rw [show wBase ^ 7 = (((wBase * wBase) * wBase) * (wBase * wBase)) * (wBase * wBase) by ring]; exact hz7
          · rw [show wBase ^ 8 = ((((wBase * wBase) * wBase) * (wBase * wBase)) * (wBase * wBase)) * wBase by ring]; exact hz8
          · rw [show wBase ^ 16 = (((((wBase * wBase) * wBase) * (wBase * wBase)) * (wBase * wBase)) * wBase) *
              (((((wBase * wBase) * wBase) * (wBase * wBase)) * (wBase * wBase)) * wBase) by ring]; exact hz16
          · rw [show wBase ^ 24 = ((((((wBase * wBase) * wBase) * (wBase * wBase)) * (wBase * wBase)) * wBase) *
              (((((wBase * wBase) * wBase) * (wBase * wBase)) * (wBase * wBase)) * wBase)) *
              (((((wBase * wBase) * wBase) * (wBase * wBase)) * (wBase * wBase)) * wBase) by ring]; exact hz24
          · rw [show wBase ^ 32 = ((((((wBase * wBase) * wBase) * (wBase * wBase)) * (wBase * wBase)) * wBase) *
              (((((wBase * wBase) * wBase) * (wBase * wBase)) * (wBase * wBase)) * wBase)) *
              ((((((wBase * wBase) * wBase) * (wBase * wBase)) * (wBase * wBase)) * wBase) *
              (((((wBase * wBase) * wBase) * (wBase * wBase)) * (wBase * wBase)) * wBase)) by ring]; exact hz32
        have hmvt_m : ∀ (m : ℕ), m ≤ 4 →
            outerDerivBound (m + 1) * (1257 / 102400 : ℝ) ≤
              (((102399 + outerDerivBoundS (m + 1) * 1257) / 102400 : ℕ) : ℝ) / (tailScale : ℝ) := by
          intro m hm
          have hcomm : 102399 + outerDerivBoundS (m + 1) * 1257 =
              outerDerivBoundS (m + 1) * 1257 + 102400 - 1 := by omega
          rw [hcomm]
          calc
            outerDerivBound (m + 1) * (1257 / 102400 : ℝ)
                ≤ ((outerDerivBoundS (m + 1) : ℝ) / (tailScale : ℝ)) * (1257 / 102400 : ℝ) :=
                  mul_le_mul_of_nonneg_right (outerDerivBound_le_S (m + 1) (by omega)) (by norm_num)
            _ = (((outerDerivBoundS (m + 1) * 1257 : ℕ) : ℝ) / 102400) / (tailScale : ℝ) := by
                  push_cast; ring
            _ ≤ (((outerDerivBoundS (m + 1) * 1257 + 102400 - 1) / 102400 : ℕ) : ℝ) / (tailScale : ℝ) :=
                  div_le_div_of_nonneg_right (real_div_le_nat_ceil_div (by decide : 0 < 102400))
                    (le_of_lt hS)
        have hub_m : ∀ (m : ℕ), 1 ≤ m → m ≤ 4 →
            |outerPeriodicShiftDeriv m s| ≤
              (evalUbNat m ((102399 + outerDerivBoundS (m + 1) * 1257) / 102400)
                (outAmpSign m) (outAmpMag m) zbs : ℝ) / (tailScale : ℝ) := by
          intro m hm1 hm4
          rw [hs_eq m]
          rcases outAmp_sound m hm4 with ⟨haS, haB⟩
          exact evalUbNat_sound 8 outerHarmonicAmp outerHarmonicFreq m
            ((102399 + outerDerivBoundS (m + 1) * 1257) / 102400) s₁ s₀ (1257 / 102400)
            (abs_outerPeriodicShiftDeriv_le (m + 1)) (outAmpSign m) (outAmpMag m) zbs
            rfl haS haB hzb_all hdist (hmvt_m m hm4)
        rcases outAmp_sound 0 (by decide) with ⟨haS0, haB0⟩
        rcases accumSineNat_sound 8 outerHarmonicAmp outerHarmonicFreq 0 s₀
          (outAmpSign 0) (outAmpMag 0) zbs rfl haS0 haB0 hzb_all with ⟨hmid_lo, hmid_hi⟩
        change (res0.1 : ℝ) - (res0.2 : ℝ) ≤ (tailScale : ℝ) ^ 2 * |outerPeriodicShift s₀| at hmid_lo
        change (tailScale : ℝ) ^ 2 * |outerPeriodicShift s₀| ≤ (res0.1 : ℝ) + (res0.2 : ℝ) at hmid_hi
        have hmvt0 : |outerPeriodicShift s₁ - outerPeriodicShift s₀| ≤
            (((102399 + outerDerivBoundS 1 * 1257) / 102400 : ℕ) : ℝ) / (tailScale : ℝ) := by
          have hB1 : 0 ≤ outerDerivBound 1 := (abs_nonneg _).trans (abs_outerPeriodicShiftDeriv_le 1 0)
          exact (abs_sinePolyDeriv_sub_le 8 outerHarmonicAmp outerHarmonicFreq 0
            (abs_outerPeriodicShiftDeriv_le 1) s₁ s₀).trans
            ((mul_le_mul_of_nonneg_left hdist hB1).trans (hmvt_m 0 (by decide)))
        have herr2 : (res0.2 : ℝ) / (tailScale : ℝ) ≤
            ((((0x3fffffff + res0.2) >>> 30 : ℕ)) : ℝ) := by
          rw [Nat.shiftRight_eq_div_pow, show 2 ^ 30 = tailScale by rfl]
          have hc : 0x3fffffff + res0.2 = res0.2 + tailScale - 1 := by unfold tailScale; omega
          rw [hc]; exact real_div_le_nat_ceil_div tailScale_pos
        have hr1_lo : (((res0.1 >>> 30 : ℕ)) : ℝ) ≤ (res0.1 : ℝ) / (tailScale : ℝ) := by
          rw [Nat.shiftRight_eq_div_pow, show 2 ^ 30 = tailScale by rfl]
          exact nat_div_le_real_div _ _
        have hr1_hi : (res0.1 : ℝ) / (tailScale : ℝ) ≤
            ((((0x3fffffff + res0.1) >>> 30 : ℕ)) : ℝ) := by
          rw [Nat.shiftRight_eq_div_pow, show 2 ^ 30 = tailScale by rfl]
          have hc : 0x3fffffff + res0.1 = res0.1 + tailScale - 1 := by unfold tailScale; omega
          rw [hc]; exact real_div_le_nat_ceil_div tailScale_pos
        have hmid_lo_div : ((res0.1 : ℝ) - (res0.2 : ℝ)) / (tailScale : ℝ) ≤
            (tailScale : ℝ) * |outerPeriodicShift s₀| := by
          rw [div_le_iff₀ hS]; nlinarith
        have hmid_hi_div : (tailScale : ℝ) * |outerPeriodicShift s₀| ≤
            ((res0.1 : ℝ) + (res0.2 : ℝ)) / (tailScale : ℝ) := by
          rw [le_div_iff₀ hS]; nlinarith
        have hs_diff : |(tailScale : ℝ) * (|outerPeriodicShift s₁|) -
            (tailScale : ℝ) * (|outerPeriodicShift s₀|)| ≤
            (((102399 + outerDerivBoundS 1 * 1257) / 102400 : ℕ) : ℝ) := by
          rw [← mul_sub, abs_mul, abs_of_pos hS, mul_comm]
          have h1 := (abs_abs_sub_abs_le (outerPeriodicShift s₁) (outerPeriodicShift s₀)).trans hmvt0
          exact (le_div_iff₀ hS).mp h1
        have hshift_eq : |outerPeriodicShift s| = |outerPeriodicShift s₁| := hs_eq 0
        have hL_lo : (lLo : ℝ) / (tailScale : ℝ) ≤ |outerPeriodicShift s| := by
          rw [hshift_eq, div_le_iff₀ hS, mul_comm]
          by_cases hle : res0.1 >>> 30 ≤ rad0
          · have hz : lLo = 0 := Nat.sub_eq_zero_of_le hle
            rw [hz]; simp; positivity
          · push Not at hle
            have hcast : (lLo : ℝ) = (((res0.1 >>> 30 : ℕ)) : ℝ) - (rad0 : ℝ) := by
              dsimp [lLo]; rw [Nat.cast_sub (le_of_lt hle)]
            rw [hcast]; dsimp [rad0]; push_cast
            rw [sub_div] at hmid_lo_div
            rcases abs_le.mp hs_diff with ⟨hs1, _⟩
            linarith
        have hL_hi : |outerPeriodicShift s| ≤ (lHi : ℝ) / (tailScale : ℝ) := by
          rw [hshift_eq, le_div_iff₀ hS, mul_comm]
          dsimp [lHi, rad0]; push_cast
          rw [add_div] at hmid_hi_div
          rcases abs_le.mp hs_diff with ⟨_, hs2⟩
          linarith
        have hchk_rn : checkOneRadiusAtBox rn lLo lHi u1 u2 u3 u4 = true := by
          rcases hrn with rfl | rfl
          · exact hc164
          · exact hc174
        exact checkOneRadiusAtBox_sound hrn hchk_rn hL_lo hL_hi
          (hub_m 1 (by decide) (by decide))
          (hub_m 2 (by decide) (by decide))
          (hub_m 3 (by decide) (by decide))
          (hub_m 4 (by decide) (by decide)) hpk
      · intro s₁ hs₁ s hs_eq rn hrn p k hpk
        have hzNext_ball :
            ComplexBallS (circleExp ((((2 * (512 - rem) + 1) * 1257 : ℕ) : ℝ) / 409600))
              (unpackCSR zNext) := by
          have hmul_ce : circleExp ((((2 * (512 - rem) + 1) * 1257 : ℕ) : ℝ) / 409600) =
              circleExp ((((2 * b + 1) * 1257 : ℕ) : ℝ) / 409600) *
                circleExp ((2514 : ℝ) / 409600) := by
            unfold circleExp; rw [← Complex.exp_add]
            have hb_succ : 512 - rem = b + 1 := by omega
            rw [hb_succ]; congr 1; push_cast; ring
          rw [hmul_ce]
          exact cMulNat_sound hv1 hvStep hvNext hz1 hzStep
        exact runOuter512_spec rem (by omega) zNext zStep hvStep hzStep
          (fun _ => ⟨hvNext, hzNext_ball⟩) htail b_idx (by omega) hb_hi s₁ hs₁ s hs_eq hrn hpk

def checkOuterAux (tv : Bool) (zStep : ℕ) (res : Bool) : Bool :=
  if !tv then false else
  if !(validCSR zStep) then false else
  res

lemma checkOuterAux_unpack {tv : Bool} {zStep : ℕ} {res : Bool}
    (h : checkOuterAux tv zStep res = true) :
    tv = true ∧ validCSR zStep = true ∧ res = true := by
  unfold checkOuterAux at h
  cases tv with
  | false => simp at h
  | true =>
    cases hv : validCSR zStep with
    | false => simp [hv] at h
    | true => simp [hv] at h; exact ⟨rfl, rfl, h⟩

lemma integral_outerSmoothedJet_sq_le_gen {rn : ℕ} (_hrn : rn = 164 ∨ rn = 174)
    {p k : ℕ} (_hpk : p + k ≤ 4) (s : ℝ)
    (tv : Bool) (zStep : ℕ) (res : Bool)
    (hraw : checkOuterAux tv zStep res = true)
    (htrig : tv = true → ComplexBallS (circleExp ((2514 : ℝ) / 409600)) (unpackCSR zStep))
    (hspec : validCSR zStep = true →
      ComplexBallS (circleExp ((2514 : ℝ) / 409600)) (unpackCSR zStep) →
      res = true →
      ∀ (b : ℕ), 0 ≤ b → b < 512 →
        ∀ s₁ ∈ Set.Icc (((b * 1257 : ℕ) : ℝ) / 51200) ((((b + 1) * 1257 : ℕ) : ℝ) / 51200),
          ∀ (s : ℝ), (∀ m : ℕ, |outerPeriodicShiftDeriv m s| = |outerPeriodicShiftDeriv m s₁|) →
            (∫ w : ℝ, (outerSmoothedJet ((rn : ℝ) / 200) p k w s) ^ 2 ∂(gaussianReal 0 1)) ≤
              ((outerPsiCapS rn p k : ℝ) / (tailScale : ℝ)) ^ 2) :
    (∫ w : ℝ, (outerSmoothedJet ((rn : ℝ) / 200) p k w s) ^ 2 ∂(gaussianReal 0 1)) ≤
      ((outerPsiCapS rn p k : ℝ) / (tailScale : ℝ)) ^ 2 := by
  rcases checkOuterAux_unpack hraw with ⟨htv, hvStep, hres⟩
  rcases exists_fundamental_domain_8pi s with ⟨s₁, ⟨hs₁_0, hs₁_4pi⟩, hs_eq⟩
  have hpi_lt : π < 31416 / 10000 := by linarith [Real.pi_lt_d4]
  have hs₁_lt : s₁ < 1257 / 100 := by linarith
  let b : ℕ := Nat.floor (s₁ * 51200 / 1257)
  have harg_nn : 0 ≤ s₁ * 51200 / 1257 := by positivity
  have harg_lt : s₁ * 51200 / 1257 < 512 := by linarith
  have hb_lt : b < 512 := (Nat.floor_lt harg_nn).mpr harg_lt
  have hb_lo : ((b * 1257 : ℕ) : ℝ) / 51200 ≤ s₁ := by
    have := Nat.floor_le harg_nn
    push_cast; linarith
  have hb_hi : s₁ ≤ (((b + 1) * 1257 : ℕ) : ℝ) / 51200 := by
    have := le_of_lt (Nat.lt_floor_add_one (s₁ * 51200 / 1257))
    push_cast at this ⊢; linarith
  exact hspec hvStep (htrig htv) hres b (Nat.zero_le b) hb_lt s₁ ⟨hb_lo, hb_hi⟩ s hs_eq

theorem integral_outerSmoothedJet_sq_le {rn : ℕ} (hrn : rn = 164 ∨ rn = 174)
    {p k : ℕ} (hpk : p + k ≤ 4) (s : ℝ) :
    (∫ w : ℝ, (outerSmoothedJet ((rn : ℝ) / 200) p k w s) ^ 2 ∂(gaussianReal 0 1)) ≤
      ((outerPsiCapS rn p k : ℝ) / (tailScale : ℝ)) ^ 2 := by
  exact integral_outerSmoothedJet_sq_le_gen hrn hpk s
    (trigNat12Valid 2514 409600) (trigNat12 2514 409600)
    (runOuter512 512 (trigNat12 2514 409600) (trigNat12 2514 409600))
    all_three_tail_certificates_true.2.1
    (fun htv => (trigNat12_sound (by decide) (by decide) htv).2)
    (fun hv hz hr b _ hb s₁ hs₁ s' hseq =>
      runOuter512_spec 512 le_rfl _ _ hv hz (fun h => absurd rfl h) hr
        b (Nat.zero_le b) hb s₁ hs₁ s' hseq hrn hpk)



end

end TruthMines.RealGrothendieckConstant
