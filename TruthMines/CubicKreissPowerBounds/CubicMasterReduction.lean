import TruthMines.CubicKreissPowerBounds.CubicOuterRegion2

/-!
# Master Domain Reduction for Cubic-Annihilated Kreiss-Bounded Operators (`k ≥ 3`)

Reduces an arbitrary cubic-annihilated `K`-Kreiss-bounded operator `A` on any complex Banach space
`E` and any power `k ≥ 3` (under the compact cluster certificate hypothesis
`CubicCompactClusterBound`) to `‖A ^ k‖ ≤ (6749 / 1000) * K`:

1. Exterior root cancellation (`max ‖aⱼ‖ > 1` reduces to `C(2) = 4 ≤ 6749 / 1000`).
2. Small-disk Cayley–Hamilton bound (`max ‖aⱼ‖ ≤ 1 / 4` gives `‖A ^ k‖ ≤ (67 / 10) * K`).
3. Closest-pair permutation and decreasing-norm swap (`‖c₂‖ ≤ ‖c₁‖`, `(c₁, c₂)` closest pair).
4. Outer Region 1 (`k ‖c₁ - c₂‖ ≥ 40` gives `‖A ^ k‖ ≤ (1349 / 200) * K`).
5. Unit operator rotation (`u • A` with `‖u‖ = 1`, `u * c₁ = (r₁ : ℂ)`, `r₁ ∈ [0, 1]`).
6. Exhaustive partition of `k ‖(r₁ : ℂ) - d₂‖ < 40` into Outer Region 2, Outer Region 3, and
   `Box 4A ∪ Box 4B` (discharged via complex-conjugation symmetry + `CubicCompactClusterBound`).
-/

set_option autoImplicit false

open TruthMines.QuadraticKreissPowerBounds

namespace TruthMines.CubicKreissPowerBounds

section ClosestPairAndUnitNormalization

/-- Permutes any cubic factorization `(A - a₁ • 1)(A - a₂ • 1)(A - a₃ • 1) = 0` so that `(c₁, c₂)`
is a closest pair (`‖c₁ - c₂‖ ≤ ‖c₁ - c₃‖`, `‖c₁ - c₂‖ ≤ ‖c₂ - c₃‖`) with `‖c₂‖ ≤ ‖c₁‖`, preserving
`max`-norm and the `≤ 1` disk bound. -/
private lemma exists_closest_pair_ordered_roots
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : E →L[ℂ] E} {a₁ a₂ a₃ : ℂ}
    (hfac : (A - a₁ • (1 : E →L[ℂ] E)) * (A - a₂ • (1 : E →L[ℂ] E)) *
      (A - a₃ • (1 : E →L[ℂ] E)) = 0)
    (ha₁ : ‖a₁‖ ≤ 1) (ha₂ : ‖a₂‖ ≤ 1) (ha₃ : ‖a₃‖ ≤ 1)
    (hmax : (1 / 4 : ℝ) < max (max ‖a₁‖ ‖a₂‖) ‖a₃‖) :
    ∃ c₁ c₂ c₃ : ℂ,
      (A - c₁ • (1 : E →L[ℂ] E)) * (A - c₂ • (1 : E →L[ℂ] E)) *
        (A - c₃ • (1 : E →L[ℂ] E)) = 0 ∧
      ‖c₁‖ ≤ 1 ∧ ‖c₂‖ ≤ ‖c₁‖ ∧ ‖c₃‖ ≤ 1 ∧
      (1 / 4 : ℝ) < max ‖c₁‖ ‖c₃‖ ∧
      ‖c₁ - c₂‖ ≤ ‖c₁ - c₃‖ ∧ ‖c₁ - c₂‖ ≤ ‖c₂ - c₃‖ := by
  have hclosest :
      ∃ b₁ b₂ b₃ : ℂ,
        (A - b₁ • (1 : E →L[ℂ] E)) * (A - b₂ • (1 : E →L[ℂ] E)) *
          (A - b₃ • (1 : E →L[ℂ] E)) = 0 ∧
        ‖b₁‖ ≤ 1 ∧ ‖b₂‖ ≤ 1 ∧ ‖b₃‖ ≤ 1 ∧
        (1 / 4 : ℝ) < max (max ‖b₁‖ ‖b₂‖) ‖b₃‖ ∧
        ‖b₁ - b₂‖ ≤ ‖b₁ - b₃‖ ∧ ‖b₁ - b₂‖ ≤ ‖b₂ - b₃‖ := by
    by_cases h12_13 : ‖a₁ - a₂‖ ≤ ‖a₁ - a₃‖
    · by_cases h12_23 : ‖a₁ - a₂‖ ≤ ‖a₂ - a₃‖
      · exact ⟨a₁, a₂, a₃, hfac, ha₁, ha₂, ha₃, hmax, h12_13, h12_23⟩
      · refine ⟨a₂, a₃, a₁, ?_, ha₂, ha₃, ha₁, ?_, ?_, ?_⟩
        · exact cubic_factors_perm₂₃ (cubic_factors_perm₁₂ hfac)
        · have : max (max ‖a₂‖ ‖a₃‖) ‖a₁‖ = max (max ‖a₁‖ ‖a₂‖) ‖a₃‖ := by
            simp [max_assoc, max_comm]
          rwa [this]
        · rw [norm_sub_rev a₂ a₁]; linarith
        · rw [norm_sub_rev a₃ a₁]; linarith
    · by_cases h13_23 : ‖a₁ - a₃‖ ≤ ‖a₂ - a₃‖
      · refine ⟨a₁, a₃, a₂, cubic_factors_perm₂₃ hfac, ha₁, ha₃, ha₂, ?_, ?_, ?_⟩
        · have : max (max ‖a₁‖ ‖a₃‖) ‖a₂‖ = max (max ‖a₁‖ ‖a₂‖) ‖a₃‖ := by
            simp [max_assoc, max_left_comm, max_comm]
          rwa [this]
        · linarith
        · rwa [norm_sub_rev a₃ a₂]
      · refine ⟨a₂, a₃, a₁, cubic_factors_perm₂₃ (cubic_factors_perm₁₂ hfac),
          ha₂, ha₃, ha₁, ?_, ?_, ?_⟩
        · have : max (max ‖a₂‖ ‖a₃‖) ‖a₁‖ = max (max ‖a₁‖ ‖a₂‖) ‖a₃‖ := by
            simp [max_assoc, max_comm]
          rwa [this]
        · rw [norm_sub_rev a₂ a₁]; linarith
        · rw [norm_sub_rev a₃ a₁]; linarith
  obtain ⟨b₁, b₂, b₃, hfb, hb₁, hb₂, hb₃, hmb, hd13, hd23⟩ := hclosest
  rcases le_total ‖b₂‖ ‖b₁‖ with hle | hge
  · refine ⟨b₁, b₂, b₃, hfb, hb₁, hle, hb₃, ?_, hd13, hd23⟩
    have hmax_eq : max ‖b₁‖ ‖b₂‖ = ‖b₁‖ := max_eq_left hle
    rwa [hmax_eq] at hmb
  · refine ⟨b₂, b₁, b₃, cubic_factors_perm₁₂ hfb, hb₂, hge, hb₃, ?_, ?_, ?_⟩
    · have hmax_eq : max ‖b₁‖ ‖b₂‖ = ‖b₂‖ := max_eq_right hge
      rwa [hmax_eq] at hmb
    · rwa [norm_sub_rev b₂ b₁]
    · rwa [norm_sub_rev b₂ b₁]

/-- For every `c₁ : ℂ`, there exists `u : ℂ` with `‖u‖ = 1` and `u * c₁ = (‖c₁‖ : ℂ)`. -/
private lemma exists_unit_mul_eq_norm (c₁ : ℂ) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ u * c₁ = (‖c₁‖ : ℂ) := by
  by_cases hc0 : c₁ = 0
  · refine ⟨1, norm_one, ?_⟩
    simp [hc0]
  · have hr_pos : 0 < ‖c₁‖ := norm_pos_iff.mpr hc0
    have hrc_ne : (‖c₁‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    let u : ℂ := starRingEnd ℂ c₁ / (‖c₁‖ : ℂ)
    refine ⟨u, ?_, ?_⟩
    · dsimp [u]
      rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
        div_self hr_pos.ne']
    · dsimp [u]
      rw [div_mul_eq_mul_div, mul_comm (starRingEnd ℂ c₁) c₁, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
      push_cast
      rw [sq, mul_div_cancel_right₀ _ hrc_ne]

/-- Extending `CubicCompactClusterBound` across complex conjugation (`b₂.im < 0` vs `0 ≤ b₂.im`). -/
private lemma hasPolyDivContourBound_of_cluster_any_im
    (hcert : CubicCompactClusterBound) {k : ℕ} (hk : 3 ≤ k)
    {r₁ : ℝ} {d₂ d₃ : ℂ}
    (hr₁0 : 0 ≤ r₁) (hr₁1 : r₁ ≤ 1)
    (hd₂ : ‖d₂‖ ≤ r₁) (hd₃ : ‖d₃‖ ≤ 1)
    (hmax : (1 / 4 : ℝ) < max r₁ ‖d₃‖)
    (hcl13 : ‖(r₁ : ℂ) - d₂‖ ≤ ‖(r₁ : ℂ) - d₃‖)
    (hcl23 : ‖(r₁ : ℂ) - d₂‖ ≤ ‖d₂ - d₃‖)
    (hbox : ((k : ℝ) * (1 - r₁) ≤ 48 ∧ (k : ℝ) * ‖(r₁ : ℂ) - d₂‖ ≤ 40 ∧
        300 ≤ (k : ℝ) * ‖(r₁ : ℂ) - d₃‖) ∨
      ((k : ℝ) * (1 - r₁) ≤ 380 ∧ (k : ℝ) * ‖(r₁ : ℂ) - d₂‖ < 40 ∧
        (k : ℝ) * ‖(r₁ : ℂ) - d₃‖ < 300)) :
    HasPolyDivContourBound k (6749 / 1000) (r₁ : ℂ) d₂ d₃ := by
  by_cases him : 0 ≤ d₂.im
  · exact hcert hk hr₁0 hr₁1 hd₂ him hd₃ hmax hcl13 hcl23 hbox
  · apply hasPolyDivContourBound_of_conj
    rw [Complex.conj_ofReal]
    have him' : 0 ≤ (starRingEnd ℂ d₂).im := by
      rw [Complex.conj_im]; linarith
    have hd₂' : ‖starRingEnd ℂ d₂‖ ≤ r₁ := by rwa [Complex.norm_conj]
    have hd₃' : ‖starRingEnd ℂ d₃‖ ≤ 1 := by rwa [Complex.norm_conj]
    have hmax' : (1 / 4 : ℝ) < max r₁ ‖starRingEnd ℂ d₃‖ := by rwa [Complex.norm_conj]
    have hn12 : ‖(r₁ : ℂ) - starRingEnd ℂ d₂‖ = ‖(r₁ : ℂ) - d₂‖ := by
      have : (r₁ : ℂ) - starRingEnd ℂ d₂ = starRingEnd ℂ ((r₁ : ℂ) - d₂) := by
        rw [map_sub, Complex.conj_ofReal]
      rw [this, Complex.norm_conj]
    have hn13 : ‖(r₁ : ℂ) - starRingEnd ℂ d₃‖ = ‖(r₁ : ℂ) - d₃‖ := by
      have : (r₁ : ℂ) - starRingEnd ℂ d₃ = starRingEnd ℂ ((r₁ : ℂ) - d₃) := by
        rw [map_sub, Complex.conj_ofReal]
      rw [this, Complex.norm_conj]
    have hn23 : ‖starRingEnd ℂ d₂ - starRingEnd ℂ d₃‖ = ‖d₂ - d₃‖ := by
      rw [← map_sub, Complex.norm_conj]
    refine hcert hk hr₁0 hr₁1 hd₂' him' hd₃' hmax' ?_ ?_ ?_
    · rwa [hn12, hn13]
    · rwa [hn12, hn23]
    · rwa [hn12, hn13]

end ClosestPairAndUnitNormalization

section MasterCubicPowerBound

/-- **Master higher-power Banach bound (`k ≥ 3`) for cubic-annihilated operators**: under
`CubicCompactClusterBound`, every `K`-Kreiss-bounded operator (`1 ≤ K`) on any complex Banach space
`E` satisfying `IsAnnihilatedByCubic A` satisfies `‖A ^ k‖ ≤ (6749 / 1000) * K` for all `k ≥ 3`. -/
theorem norm_pow_le_of_cubic_banach_ge_three
    (hcert : CubicCompactClusterBound)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {A : E →L[ℂ] E} {K : ℝ} (hK : 1 ≤ K) (hA : IsKreissBounded A K)
    (hcub : IsAnnihilatedByCubic A) {k : ℕ} (hk : 3 ≤ k) :
    ‖A ^ k‖ ≤ (6749 / 1000) * K := by
  have hK0 : 0 ≤ K := by linarith
  obtain ⟨a₁, a₂, a₃, hfac⟩ := (isAnnihilatedByCubic_iff_exists_roots A).mp hcub
  -- 1. If any root lies strictly outside the closed unit disk, reduce to quadratic C(2) = 4:
  have hquad_le : IsAnnihilatedByQuadratic A → ‖A ^ k‖ ≤ (6749 / 1000) * K := fun hq =>
    (norm_pow_le_four_mul_banach_quadratic hq hK hA k).trans (by nlinarith)
  by_cases ha₃_gt : 1 < ‖a₃‖
  · exact hquad_le (isAnnihilatedByQuadratic_of_cubic_root_gt_one hA hfac ha₃_gt)
  by_cases ha₂_gt : 1 < ‖a₂‖
  · exact hquad_le (isAnnihilatedByQuadratic_of_cubic_root_gt_one hA
      (cubic_factors_perm₂₃ hfac) ha₂_gt)
  by_cases ha₁_gt : 1 < ‖a₁‖
  · exact hquad_le (isAnnihilatedByQuadratic_of_cubic_root_gt_one hA
      (cubic_factors_perm₂₃ (cubic_factors_perm₁₂ hfac)) ha₁_gt)
  have ha₁ : ‖a₁‖ ≤ 1 := not_lt.mp ha₁_gt
  have ha₂ : ‖a₂‖ ≤ 1 := not_lt.mp ha₂_gt
  have ha₃ : ‖a₃‖ ≤ 1 := not_lt.mp ha₃_gt
  -- 2. If all three roots lie in ‖aⱼ‖ ≤ 1 / 4, apply the Cayley–Hamilton small-disk bound 6.7 K:
  by_cases hsmall : max (max ‖a₁‖ ‖a₂‖) ‖a₃‖ ≤ 1 / 4
  · have hr₁ : ‖a₁‖ ≤ 1 / 4 := (le_max_left _ _).trans ((le_max_left _ _).trans hsmall)
    have hr₂ : ‖a₂‖ ≤ 1 / 4 := (le_max_right _ _).trans ((le_max_left _ _).trans hsmall)
    have hr₃ : ‖a₃‖ ≤ 1 / 4 := (le_max_right _ _).trans hsmall
    exact (norm_pow_le_sixtySeven_div_ten_of_roots_le_quarter hK hA hfac hr₁ hr₂ hr₃ hk).trans
      (by nlinarith)
  have hmax : (1 / 4 : ℝ) < max (max ‖a₁‖ ‖a₂‖) ‖a₃‖ := not_le.mp hsmall
  -- 3. Permute so (c₁, c₂) is a closest pair with ‖c₂‖ ≤ ‖c₁‖:
  obtain ⟨c₁, c₂, c₃, hfac_c, hc₁, hc₂_le, hc₃, hmax_c, hcl13, hcl23⟩ :=
    exists_closest_pair_ordered_roots hfac ha₁ ha₂ ha₃ hmax
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  -- 4. Outer Region 1: all pairwise scaled distances ≥ 40:
  by_cases hd12_ge : 40 ≤ (k : ℝ) * ‖c₁ - c₂‖
  · have hd13_ge : 40 ≤ (k : ℝ) * ‖c₁ - c₃‖ :=
      hd12_ge.trans (mul_le_mul_of_nonneg_left hcl13 hk_nn)
    have hd23_ge : 40 ≤ (k : ℝ) * ‖c₂ - c₃‖ :=
      hd12_ge.trans (mul_le_mul_of_nonneg_left hcl23 hk_nn)
    exact (norm_pow_le_of_all_pairs_ge_forty hK0 hA hfac_c hc₁ (hc₂_le.trans hc₁) hc₃
      hd12_ge hd13_ge hd23_ge).trans (by nlinarith)
  have hd12_lt : (k : ℝ) * ‖c₁ - c₂‖ < 40 := not_le.mp hd12_ge
  -- 5. Unit operator rotation u • A mapping u * c₁ = (r₁ : ℂ) with r₁ = ‖c₁‖ ∈ [0, 1]:
  set r₁ : ℝ := ‖c₁‖
  have hr₁0 : 0 ≤ r₁ := norm_nonneg c₁
  obtain ⟨u, hu_norm, hu_c1⟩ := exists_unit_mul_eq_norm c₁
  let A' : E →L[ℂ] E := u • A
  let d₂ : ℂ := u * c₂
  let d₃ : ℂ := u * c₃
  have hA'_K : IsKreissBounded A' K := isKreissBounded_unit_smul hA hu_norm
  have hfac' : (A' - (r₁ : ℂ) • (1 : E →L[ℂ] E)) * (A' - d₂ • (1 : E →L[ℂ] E)) *
      (A' - d₃ • (1 : E →L[ℂ] E)) = 0 := by
    have hf := cubic_factors_unit_smul (u := u) hfac_c
    rwa [hu_c1] at hf
  have hnorm_pow_eq : ‖A ^ k‖ = ‖A' ^ k‖ := by
    dsimp [A']
    rw [smul_pow, norm_smul, Complex.norm_pow, hu_norm, one_pow, one_mul]
  rw [hnorm_pow_eq]
  have hd₂_le : ‖d₂‖ ≤ r₁ := by dsimp [d₂]; rw [norm_mul, hu_norm, one_mul]; exact hc₂_le
  have hd₃_le : ‖d₃‖ ≤ 1 := by dsimp [d₃]; rw [norm_mul, hu_norm, one_mul]; exact hc₃
  have hmax_d : (1 / 4 : ℝ) < max r₁ ‖d₃‖ := by
    dsimp [d₃]; rw [norm_mul, hu_norm, one_mul]; exact hmax_c
  have hdist12 : ‖(r₁ : ℂ) - d₂‖ = ‖c₁ - c₂‖ := by
    rw [← hu_c1]; dsimp [d₂]; rw [← mul_sub, norm_mul, hu_norm, one_mul]
  have hdist13 : ‖(r₁ : ℂ) - d₃‖ = ‖c₁ - c₃‖ := by
    rw [← hu_c1]; dsimp [d₃]; rw [← mul_sub, norm_mul, hu_norm, one_mul]
  have hdist23 : ‖d₂ - d₃‖ = ‖c₂ - c₃‖ := by
    dsimp [d₂, d₃]; rw [← mul_sub, norm_mul, hu_norm, one_mul]
  have hd12'_lt : (k : ℝ) * ‖(r₁ : ℂ) - d₂‖ < 40 := by rwa [hdist12]
  have hcl13' : ‖(r₁ : ℂ) - d₂‖ ≤ ‖(r₁ : ℂ) - d₃‖ := by rwa [hdist12, hdist13]
  have hcl23' : ‖(r₁ : ℂ) - d₂‖ ≤ ‖d₂ - d₃‖ := by rwa [hdist12, hdist23]
  -- 6. Partition into Outer Region 2, Outer Region 3, Box 4A, and Box 4B:
  by_cases hd13_ge : 300 ≤ (k : ℝ) * ‖(r₁ : ℂ) - d₃‖
  · by_cases hx1_gt48 : 48 < (k : ℝ) * (1 - r₁)
    · exact norm_pow_le_of_outer_region_two hK0 hA'_K hfac' hr₁0 hc₁ hd₂_le hd₃_le
        hd12'_lt.le hd13_ge hx1_gt48
    · exact norm_pow_le_of_hasPolyDivContourBound hK0 hA'_K hfac'
        (hasPolyDivContourBound_of_cluster_any_im hcert hk hr₁0 hc₁ hd₂_le hd₃_le hmax_d
          hcl13' hcl23' (Or.inl ⟨not_lt.mp hx1_gt48, hd12'_lt.le, hd13_ge⟩))
  · have hd13_lt : (k : ℝ) * ‖(r₁ : ℂ) - d₃‖ < 300 := not_le.mp hd13_ge
    by_cases hx1_gt380 : 380 < (k : ℝ) * (1 - r₁)
    · exact norm_pow_le_of_outer_region_three hK0 hA'_K hfac' hr₁0 hc₁ hd₂_le
        hd12'_lt hd13_lt hx1_gt380
    · exact norm_pow_le_of_hasPolyDivContourBound hK0 hA'_K hfac'
        (hasPolyDivContourBound_of_cluster_any_im hcert hk hr₁0 hc₁ hd₂_le hd₃_le hmax_d
          hcl13' hcl23' (Or.inr ⟨not_lt.mp hx1_gt380, hd12'_lt, hd13_lt⟩))

end MasterCubicPowerBound

end TruthMines.CubicKreissPowerBounds
