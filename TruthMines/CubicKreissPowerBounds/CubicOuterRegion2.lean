import TruthMines.CubicKreissPowerBounds.CubicOuterRegion2Dvd

/-!
# Analytic Outer Region 2 Reduction (`x₁ > 48`, `d₁₂ ≤ 40`, `d₁₃ ≥ 300`)

Combines `newton_blaschke_dvd_of_last_distinct` (`CubicOuterRegion2Dvd.lean`), polynomial power
decay `pow_le_of_one_sub_ge` (`CubicOuterRegion3.lean`), and `norm_pow_le_newton_blaschke_of_dvd_banach`
on `|z| = 1 + 1 / k` to prove `‖A ^ k‖ ≤ (6749 / 1000) * K` unconditionally across Outer Region 2.
-/

set_option autoImplicit false

open TruthMines.QuadraticKreissPowerBounds

namespace TruthMines.CubicKreissPowerBounds

section OuterRegionTwoScalarBounds

private lemma outer_region2_tail_decay {x₁ r₁ : ℝ} {k : ℕ}
    (hx48 : 48 < x₁) (hdecay : r₁ ^ (k - 2) ≤ (1800 : ℝ) ^ 5 / x₁ ^ 15) :
    335 * x₁ ^ 3 * r₁ ^ (k - 2) ≤ 1 / 4 := by
  have hx_pos : 0 < x₁ := by linarith
  have hx12 : (48 : ℝ) ^ 12 ≤ x₁ ^ 12 := pow_le_pow_left₀ (by norm_num) hx48.le 12
  calc 335 * x₁ ^ 3 * r₁ ^ (k - 2)
      ≤ (335 * x₁ ^ 3) * ((1800 : ℝ) ^ 5 / x₁ ^ 15) :=
        mul_le_mul_of_nonneg_left hdecay (by positivity)
    _ = (335 * (1800 : ℝ) ^ 5) / x₁ ^ 12 := by
        have hx3_ne : x₁ ^ 3 ≠ 0 := pow_ne_zero 3 hx_pos.ne'
        have hx12_ne : x₁ ^ 12 ≠ 0 := pow_ne_zero 12 hx_pos.ne'
        have hsplit : x₁ ^ 15 = x₁ ^ 3 * x₁ ^ 12 := by ring
        rw [hsplit]
        field_simp [hx3_ne, hx12_ne]
    _ ≤ (335 * (1800 : ℝ) ^ 5) / (48 : ℝ) ^ 12 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hx12
    _ ≤ 1 / 4 := by norm_num

/-- Scaled gap and `c₀, c₁` bounds in Outer Region 2 (`x₁ = k(1 - r₁) > 48`, `k ‖r₁ - b₂‖ ≤ 40`). -/
private lemma outer_region2_c0_c1_bounds {r₁ : ℝ} {b₂ : ℂ} {k : ℕ}
    (hk150 : 150 ≤ k) (hr₁0 : 0 ≤ r₁) (hr₁1 : r₁ ≤ 1) (hb₂ : ‖b₂‖ ≤ r₁)
    (hd12 : (k : ℝ) * ‖(r₁ : ℂ) - b₂‖ ≤ 40) (hx1 : 48 < (k : ℝ) * (1 - r₁)) :
    let R : ℝ := 1 + 1 / (k : ℝ)
    let x₁ : ℝ := (k : ℝ) * (1 - r₁)
    let d₁ : Polynomial ℂ :=
      Polynomial.C ((R : ℂ) ^ 2) - Polynomial.C (starRingEnd ℂ (r₁ : ℂ)) * Polynomial.X
    let s₁_r : ℝ := R ^ 2 - ‖(r₁ : ℂ)‖ ^ 2
    let s₂_r : ℝ := R ^ 2 - ‖b₂‖ ^ 2
    let c₀ : ℂ := (r₁ : ℂ) ^ k
    let c₁ : ℂ :=
      (dividedDiff b₂ (r₁ : ℂ) k * d₁.eval b₂ -
        (r₁ : ℂ) ^ k * starRingEnd ℂ (r₁ : ℂ) * (1 + (s₁_r : ℂ) / d₁.eval b₂)) / (R : ℂ)
    ((k : ℝ) * s₁_r / R ≤ 3 * x₁) ∧
    ((k : ℝ) * s₁_r ≤ 6 * x₁) ∧
    ((k : ℝ) * s₂_r ≤ 8 * x₁) ∧
    ((k : ℝ) * s₂_r / R ≤ 8 * x₁) ∧
    (‖c₀‖ ≤ r₁ ^ (k - 2)) ∧
    (‖c₁‖ ≤ 8 * x₁ * r₁ ^ (k - 2)) ∧
    ((1 / (R * (R - 1))) * (‖c₀‖ * s₁_r) + (1 / (R * (R - 1))) * (‖c₁‖ * s₂_r) ≤
      67 * x₁ ^ 3 * r₁ ^ (k - 2)) := by
  intro R x₁ d₁ s₁_r s₂_r c₀ c₁
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hR : 1 < R := by dsimp [R]; linarith [div_pos one_pos hk_pos]
  have hR0 : 0 < R := by linarith
  have hR_le2 : R ≤ 2 := by
    dsimp [R]
    have : 1 / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr (by exact_mod_cast (by omega : 1 ≤ k))
    linarith
  have hR1 : R - 1 = 1 / (k : ℝ) := by dsimp [R]; ring
  have hr₁_norm : ‖(r₁ : ℂ)‖ = r₁ := by rw [Complex.norm_real, Real.norm_of_nonneg hr₁0]
  have hs₁_nn : 0 ≤ s₁_r := by dsimp [s₁_r]; rw [hr₁_norm]; nlinarith
  have hs₂_nn : 0 ≤ s₂_r := by dsimp [s₂_r]; nlinarith [norm_nonneg b₂, hb₂]
  have hks1_div_R : (k : ℝ) * s₁_r / R ≤ 3 * x₁ := by
    rw [div_le_iff₀ hR0]
    have hr_eq : r₁ = 1 - x₁ / (k : ℝ) := by dsimp [x₁]; field_simp [hk_pos.ne']; ring
    have hid : (2 + 2 * x₁) * R - (k : ℝ) * s₁_r = (1 + x₁) ^ 2 / (k : ℝ) := by
      dsimp [R, s₁_r]; rw [hr₁_norm, hr_eq]; field_simp [hk_pos.ne']; ring
    have hnn : 0 ≤ (1 + x₁) ^ 2 / (k : ℝ) := div_nonneg (sq_nonneg _) hk_pos.le
    have h2 : (2 + 2 * x₁) * R ≤ (3 * x₁) * R :=
      mul_le_mul_of_nonneg_right (by linarith) hR0.le
    linarith
  have hks1 : (k : ℝ) * s₁_r ≤ 6 * x₁ := by
    have h1 := (div_le_iff₀ hR0).mp hks1_div_R
    have h2 : 3 * x₁ * R ≤ 3 * x₁ * 2 := mul_le_mul_of_nonneg_left hR_le2 (by positivity)
    linarith
  have hks2 : (k : ℝ) * s₂_r ≤ 8 * x₁ := by
    have hs2_sub : s₂_r - s₁_r ≤ 2 * ‖(r₁ : ℂ) - b₂‖ := by
      have heq : s₂_r - s₁_r = (r₁ + ‖b₂‖) * (r₁ - ‖b₂‖) := by
        dsimp [s₁_r, s₂_r]; rw [hr₁_norm]; ring
      rw [heq]
      have hdiff : r₁ - ‖b₂‖ ≤ ‖(r₁ : ℂ) - b₂‖ := by
        have := norm_sub_norm_le (r₁ : ℂ) b₂
        rwa [hr₁_norm] at this
      calc (r₁ + ‖b₂‖) * (r₁ - ‖b₂‖) ≤ 2 * (r₁ - ‖b₂‖) :=
            mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        _ ≤ 2 * ‖(r₁ : ℂ) - b₂‖ := by linarith
    have hmul := mul_le_mul_of_nonneg_left hs2_sub hk_pos.le
    linarith
  have hks2_div_R : (k : ℝ) * s₂_r / R ≤ 8 * x₁ := by
    calc (k : ℝ) * s₂_r / R ≤ (k : ℝ) * s₂_r / 1 :=
          div_le_div_of_nonneg_left (mul_nonneg hk_pos.le hs₂_nn) one_pos hR.le
      _ ≤ 8 * x₁ := by simpa using hks2
  have hc₀_le : ‖c₀‖ ≤ r₁ ^ (k - 2) := by
    dsimp [c₀]; rw [norm_pow, hr₁_norm]
    exact pow_le_pow_of_le_one hr₁0 hr₁1 (by omega)
  have hd1_b2_ev : d₁.eval b₂ = (R : ℂ) ^ 2 - starRingEnd ℂ (r₁ : ℂ) * b₂ := by simp [d₁]
  have hd1_b2_ge : s₁_r ≤ ‖d₁.eval b₂‖ := by
    rw [hd1_b2_ev]
    have h1 : R ^ 2 - ‖starRingEnd ℂ (r₁ : ℂ) * b₂‖ ≤
        ‖(R : ℂ) ^ 2 - starRingEnd ℂ (r₁ : ℂ) * b₂‖ := by
      have := norm_sub_norm_le ((R : ℂ) ^ 2) (starRingEnd ℂ (r₁ : ℂ) * b₂)
      have hR2n : ‖(R : ℂ) ^ 2‖ = R ^ 2 := by
        rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hR0.le]
      rwa [hR2n] at this
    have h2 : ‖starRingEnd ℂ (r₁ : ℂ) * b₂‖ ≤ ‖(r₁ : ℂ)‖ ^ 2 := by
      rw [norm_mul, Complex.norm_conj, hr₁_norm, sq]
      exact mul_le_mul_of_nonneg_left hb₂ hr₁0
    dsimp [s₁_r]; linarith
  have hd1_b2_pos : 0 < ‖d₁.eval b₂‖ := by
    have : 0 < s₁_r := by dsimp [s₁_r]; rw [hr₁_norm]; nlinarith
    linarith
  have hd1_b2_le : ‖d₁.eval b₂‖ ≤ (7 * x₁) / (k : ℝ) := by
    rw [hd1_b2_ev]
    have hrew : (R : ℂ) ^ 2 - starRingEnd ℂ (r₁ : ℂ) * b₂ =
        (s₁_r : ℂ) + starRingEnd ℂ (r₁ : ℂ) * ((r₁ : ℂ) - b₂) := by
      dsimp [s₁_r]; rw [hr₁_norm, Complex.conj_ofReal]; push_cast; ring
    rw [hrew]
    calc ‖(s₁_r : ℂ) + starRingEnd ℂ (r₁ : ℂ) * ((r₁ : ℂ) - b₂)‖
        ≤ ‖(s₁_r : ℂ)‖ + ‖starRingEnd ℂ (r₁ : ℂ) * ((r₁ : ℂ) - b₂)‖ := norm_add_le _ _
      _ = s₁_r + r₁ * ‖(r₁ : ℂ) - b₂‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg hs₁_nn, norm_mul, Complex.norm_conj, hr₁_norm]
      _ ≤ s₁_r + 1 * ‖(r₁ : ℂ) - b₂‖ := by gcongr
      _ = s₁_r + ‖(r₁ : ℂ) - b₂‖ := by ring
      _ ≤ (6 * x₁) / (k : ℝ) + 40 / (k : ℝ) :=
          add_le_add ((le_div_iff₀ hk_pos).mpr (by linarith))
            ((le_div_iff₀ hk_pos).mpr (by linarith))
      _ ≤ (7 * x₁) / (k : ℝ) := by rw [← add_div]; gcongr; linarith
  have hc₁_le : ‖c₁‖ ≤ 8 * x₁ * r₁ ^ (k - 2) := by
    dsimp [c₁]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR0.le]
    have hdd : ‖dividedDiff b₂ (r₁ : ℂ) k‖ ≤ (k : ℝ) * r₁ ^ (k - 2) := by
      have h1 : ‖dividedDiff b₂ (r₁ : ℂ) k‖ ≤ (k : ℝ) * ‖(r₁ : ℂ)‖ ^ (k - 1) :=
        norm_dividedDiff_le_mul (by rwa [hr₁_norm]) le_rfl k
      rw [hr₁_norm] at h1
      exact h1.trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr₁0 hr₁1 (by omega)) hk_pos.le)
    have hpart1 : ‖dividedDiff b₂ (r₁ : ℂ) k * d₁.eval b₂‖ ≤ 7 * x₁ * r₁ ^ (k - 2) := by
      rw [norm_mul]
      calc ‖dividedDiff b₂ (r₁ : ℂ) k‖ * ‖d₁.eval b₂‖
          ≤ ((k : ℝ) * r₁ ^ (k - 2)) * ((7 * x₁) / (k : ℝ)) :=
            mul_le_mul hdd hd1_b2_le (norm_nonneg _) (by positivity)
        _ = 7 * x₁ * r₁ ^ (k - 2) := by field_simp [hk_pos.ne']
    have hpart2 : ‖(r₁ : ℂ) ^ k * starRingEnd ℂ (r₁ : ℂ) *
        (1 + (s₁_r : ℂ) / d₁.eval b₂)‖ ≤ x₁ * r₁ ^ (k - 2) := by
      rw [norm_mul, norm_mul, Complex.norm_conj, hr₁_norm]
      have hs1_div : ‖(1 : ℂ) + (s₁_r : ℂ) / d₁.eval b₂‖ ≤ 2 := by
        calc ‖(1 : ℂ) + (s₁_r : ℂ) / d₁.eval b₂‖
            ≤ ‖(1 : ℂ)‖ + ‖(s₁_r : ℂ) / d₁.eval b₂‖ := norm_add_le _ _
          _ = 1 + s₁_r / ‖d₁.eval b₂‖ := by
              rw [norm_one, norm_div, Complex.norm_real, Real.norm_of_nonneg hs₁_nn]
          _ ≤ 2 := by
              have : s₁_r / ‖d₁.eval b₂‖ ≤ 1 := (div_le_one hd1_b2_pos).mpr hd1_b2_ge
              linarith
      have hrk1 : ‖(r₁ : ℂ) ^ k‖ * r₁ ≤ r₁ ^ (k - 2) :=
        (mul_le_mul hc₀_le hr₁1 hr₁0 (pow_nonneg hr₁0 _)).trans (mul_one _).le
      calc ‖(r₁ : ℂ) ^ k‖ * r₁ * ‖(1 : ℂ) + (s₁_r : ℂ) / d₁.eval b₂‖
          ≤ r₁ ^ (k - 2) * 2 := mul_le_mul hrk1 hs1_div (norm_nonneg _) (pow_nonneg hr₁0 _)
        _ ≤ x₁ * r₁ ^ (k - 2) := by
            have h2x : (2 : ℝ) ≤ x₁ := by linarith
            calc r₁ ^ (k - 2) * 2 = 2 * r₁ ^ (k - 2) := mul_comm _ _
              _ ≤ x₁ * r₁ ^ (k - 2) := mul_le_mul_of_nonneg_right h2x (pow_nonneg hr₁0 _)
    have hnum : ‖dividedDiff b₂ (r₁ : ℂ) k * d₁.eval b₂ -
        (r₁ : ℂ) ^ k * starRingEnd ℂ (r₁ : ℂ) * (1 + (s₁_r : ℂ) / d₁.eval b₂)‖ ≤
        8 * x₁ * r₁ ^ (k - 2) :=
      (norm_sub_le _ _).trans (by linarith)
    exact (div_le_div₀ (by positivity) hnum one_pos hR.le).trans (by rw [div_one])
  have hpref_eq : 1 / (R * (R - 1)) = (k : ℝ) / R := by
    rw [hR1]; field_simp [hR0.ne', hk_pos.ne']
  have hx1_gt1 : 1 ≤ x₁ := by linarith
  have hterm01 : (1 / (R * (R - 1))) * (‖c₀‖ * s₁_r) + (1 / (R * (R - 1))) * (‖c₁‖ * s₂_r) ≤
      67 * x₁ ^ 3 * r₁ ^ (k - 2) := by
    rw [hpref_eq]
    have ht0 : ((k : ℝ) / R) * (‖c₀‖ * s₁_r) ≤ 3 * x₁ ^ 3 * r₁ ^ (k - 2) := by
      have hx3 : x₁ ≤ x₁ ^ 3 := by simpa using pow_le_pow_right₀ hx1_gt1 (by norm_num : 1 ≤ 3)
      calc ((k : ℝ) / R) * (‖c₀‖ * s₁_r) = ((k : ℝ) * s₁_r / R) * ‖c₀‖ := by ring
        _ ≤ (3 * x₁) * r₁ ^ (k - 2) := mul_le_mul hks1_div_R hc₀_le (norm_nonneg _) (by positivity)
        _ ≤ 3 * x₁ ^ 3 * r₁ ^ (k - 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx3 (by norm_num))
              (pow_nonneg hr₁0 _)
    have ht1 : ((k : ℝ) / R) * (‖c₁‖ * s₂_r) ≤ 64 * x₁ ^ 3 * r₁ ^ (k - 2) := by
      have hx3 : x₁ ^ 2 ≤ x₁ ^ 3 := pow_le_pow_right₀ hx1_gt1 (by norm_num : 2 ≤ 3)
      calc ((k : ℝ) / R) * (‖c₁‖ * s₂_r) = ((k : ℝ) * s₂_r / R) * ‖c₁‖ := by ring
        _ ≤ (8 * x₁) * (8 * x₁ * r₁ ^ (k - 2)) :=
            mul_le_mul hks2_div_R hc₁_le (norm_nonneg _) (by positivity)
        _ = 64 * x₁ ^ 2 * r₁ ^ (k - 2) := by ring
        _ ≤ 64 * x₁ ^ 3 * r₁ ^ (k - 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx3 (by norm_num))
              (pow_nonneg hr₁0 _)
    refine (add_le_add ht0 ht1).trans ?_
    linarith
  exact ⟨hks1_div_R, hks1, hks2, hks2_div_R, hc₀_le, hc₁_le, hterm01⟩

/-- Scaled `c₂` bound in Outer Region 2 (`d₁₃ ≥ 300`, `d₂₃ ≥ 260`). -/
private lemma outer_region2_c2_bound {r₁ : ℝ} {b₂ b₃ : ℂ} {k : ℕ}
    (hk150 : 150 ≤ k) (hr₁0 : 0 ≤ r₁) (hr₁1 : r₁ ≤ 1) (hb₂ : ‖b₂‖ ≤ r₁) (hb₃ : ‖b₃‖ ≤ 1)
    (hd13 : 300 ≤ (k : ℝ) * ‖(r₁ : ℂ) - b₃‖) (hd23 : 260 ≤ (k : ℝ) * ‖b₂ - b₃‖)
    (hx1 : 48 < (k : ℝ) * (1 - r₁))
    {c₀ c₁ : ℂ}
    (hks1_div_R : (k : ℝ) * ((1 + 1 / (k : ℝ)) ^ 2 - ‖(r₁ : ℂ)‖ ^ 2) / (1 + 1 / (k : ℝ)) ≤
      3 * ((k : ℝ) * (1 - r₁)))
    (hks1 : (k : ℝ) * ((1 + 1 / (k : ℝ)) ^ 2 - ‖(r₁ : ℂ)‖ ^ 2) ≤ 6 * ((k : ℝ) * (1 - r₁)))
    (hks2 : (k : ℝ) * ((1 + 1 / (k : ℝ)) ^ 2 - ‖b₂‖ ^ 2) ≤ 8 * ((k : ℝ) * (1 - r₁)))
    (hks2_div_R : (k : ℝ) * ((1 + 1 / (k : ℝ)) ^ 2 - ‖b₂‖ ^ 2) / (1 + 1 / (k : ℝ)) ≤
      8 * ((k : ℝ) * (1 - r₁)))
    (hc₀_le : ‖c₀‖ ≤ r₁ ^ (k - 2))
    (hc₁_le : ‖c₁‖ ≤ 8 * ((k : ℝ) * (1 - r₁)) * r₁ ^ (k - 2)) :
    let R : ℝ := 1 + 1 / (k : ℝ)
    let x₁ : ℝ := (k : ℝ) * (1 - r₁)
    let d₁ : Polynomial ℂ :=
      Polynomial.C ((R : ℂ) ^ 2) - Polynomial.C (starRingEnd ℂ (r₁ : ℂ)) * Polynomial.X
    let d₂ : Polynomial ℂ :=
      Polynomial.C ((R : ℂ) ^ 2) - Polynomial.C (starRingEnd ℂ b₂) * Polynomial.X
    let s₁_r : ℝ := R ^ 2 - ‖(r₁ : ℂ)‖ ^ 2
    let s₂_r : ℝ := R ^ 2 - ‖b₂‖ ^ 2
    let s₃_r : ℝ := R ^ 2 - ‖b₃‖ ^ 2
    let c₂ : ℂ :=
      (b₃ ^ k * d₁.eval b₃ * d₂.eval b₃ -
        c₀ * (s₁_r : ℂ) ^ 2 * (d₂.eval b₃ / d₁.eval b₃) -
        c₁ * (R : ℂ) * (s₂_r : ℂ) ^ 2 * (b₃ - (r₁ : ℂ)) / d₂.eval b₃) /
      ((R : ℂ) ^ 2 * (b₃ - (r₁ : ℂ)) * (b₃ - b₂))
    (1 / (R * (R - 1))) * (‖c₂‖ * s₃_r) ≤ 1349 / 600 + 268 * x₁ ^ 3 * r₁ ^ (k - 2) := by
  intro R x₁ d₁ d₂ s₁_r s₂_r s₃_r c₂
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hR : 1 < R := by dsimp [R]; linarith [div_pos one_pos hk_pos]
  have hR0 : 0 < R := by linarith
  have hR1 : R - 1 = 1 / (k : ℝ) := by dsimp [R]; ring
  have ha₁ : ‖(r₁ : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hr₁0]; exact hr₁1
  have ha₂ : ‖b₂‖ ≤ 1 := hb₂.trans hr₁1
  have hs₁_nn : 0 ≤ s₁_r := by dsimp [s₁_r]; nlinarith [norm_nonneg (r₁ : ℂ)]
  have hs₂_nn : 0 ≤ s₂_r := by dsimp [s₂_r]; nlinarith [norm_nonneg b₂]
  have hs₃_nn : 0 ≤ s₃_r := by dsimp [s₃_r]; nlinarith [norm_nonneg b₃]
  have h31 : b₃ ≠ (r₁ : ℂ) := fun heq => by
    rw [heq, sub_self, norm_zero, mul_zero] at hd13; linarith
  have h32 : b₃ ≠ b₂ := fun heq => by
    rw [heq, sub_self, norm_zero, mul_zero] at hd23; linarith
  have hd1_b3_ev : d₁.eval b₃ = (R : ℂ) ^ 2 - starRingEnd ℂ (r₁ : ℂ) * b₃ := by simp [d₁]
  have hd2_b3_ev : d₂.eval b₃ = (R : ℂ) ^ 2 - starRingEnd ℂ b₂ * b₃ := by simp [d₂]
  have hd1_b3_pos : 0 < ‖d₁.eval b₃‖ :=
    norm_pos_iff.mpr (by rw [hd1_b3_ev]; exact sq_sub_conj_mul_ne_zero hR0 (lt_of_le_of_lt ha₁ hR) (hb₃.trans hR.le))
  have hd2_b3_pos : 0 < ‖d₂.eval b₃‖ :=
    norm_pos_iff.mpr (by rw [hd2_b3_ev]; exact sq_sub_conj_mul_ne_zero hR0 (lt_of_le_of_lt ha₂ hR) (hb₃.trans hR.le))
  have hs3_div_d1 : s₃_r / ‖d₁.eval b₃‖ ≤ 4 := by
    rw [div_le_iff₀ hd1_b3_pos, hd1_b3_ev]
    exact gap_le_four_mul_blaschke_den hR ha₁ hb₃
  have hs3_div_d2 : s₃_r / ‖d₂.eval b₃‖ ≤ 4 := by
    rw [div_le_iff₀ hd2_b3_pos, hd2_b3_ev]
    exact gap_le_four_mul_blaschke_den hR ha₂ hb₃
  have hb31_pos : 0 < ‖b₃ - (r₁ : ℂ)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h31)
  have hb32_pos : 0 < ‖b₃ - b₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h32)
  have hd31_ge : 300 ≤ (k : ℝ) * ‖b₃ - (r₁ : ℂ)‖ := by rwa [norm_sub_rev]
  have hd32_ge : 260 ≤ (k : ℝ) * ‖b₃ - b₂‖ := by rwa [norm_sub_rev]
  have hd2_b3_ratio : ‖d₂.eval b₃‖ / (R * ‖b₃ - b₂‖) ≤ x₁ := by
    rw [hd2_b3_ev]
    have hrew : (R : ℂ) ^ 2 - starRingEnd ℂ b₂ * b₃ =
        (s₂_r : ℂ) + starRingEnd ℂ b₂ * (b₂ - b₃) := by
      dsimp [s₂_r]
      have hbb : (‖b₂‖ : ℂ) ^ 2 = starRingEnd ℂ b₂ * b₂ := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
      push_cast; rw [hbb]; ring
    have hnum : ‖(R : ℂ) ^ 2 - starRingEnd ℂ b₂ * b₃‖ ≤ s₂_r + ‖b₃ - b₂‖ := by
      rw [hrew]
      calc ‖(s₂_r : ℂ) + starRingEnd ℂ b₂ * (b₂ - b₃)‖
          ≤ ‖(s₂_r : ℂ)‖ + ‖starRingEnd ℂ b₂ * (b₂ - b₃)‖ := norm_add_le _ _
        _ = s₂_r + ‖b₂‖ * ‖b₃ - b₂‖ := by
            rw [Complex.norm_real, Real.norm_of_nonneg hs₂_nn, norm_mul, Complex.norm_conj,
              norm_sub_rev b₂ b₃]
        _ ≤ s₂_r + 1 * ‖b₃ - b₂‖ := by gcongr
        _ = s₂_r + ‖b₃ - b₂‖ := by ring
    calc ‖(R : ℂ) ^ 2 - starRingEnd ℂ b₂ * b₃‖ / (R * ‖b₃ - b₂‖)
        ≤ (s₂_r + ‖b₃ - b₂‖) / (1 * ‖b₃ - b₂‖) :=
          div_le_div₀ (by positivity) hnum (mul_pos one_pos hb32_pos)
            (mul_le_mul_of_nonneg_right hR.le hb32_pos.le)
      _ = ((k : ℝ) * s₂_r) / ((k : ℝ) * ‖b₃ - b₂‖) + 1 := by field_simp [hb32_pos.ne', hk_pos.ne']
      _ ≤ (8 * x₁) / 260 + 1 := by
          have : ((k : ℝ) * s₂_r) / ((k : ℝ) * ‖b₃ - b₂‖) ≤ (8 * x₁) / 260 :=
            div_le_div₀ (by positivity) hks2 (by norm_num) hd32_ge
          linarith
      _ ≤ x₁ := by linarith
  have hs1_b31_ratio : s₁_r / (R * ‖b₃ - (r₁ : ℂ)‖) ≤ x₁ := by
    calc s₁_r / (R * ‖b₃ - (r₁ : ℂ)‖)
        ≤ s₁_r / (1 * ‖b₃ - (r₁ : ℂ)‖) :=
          div_le_div_of_nonneg_left hs₁_nn (mul_pos one_pos hb31_pos)
            (mul_le_mul_of_nonneg_right hR.le hb31_pos.le)
      _ = ((k : ℝ) * s₁_r) / ((k : ℝ) * ‖b₃ - (r₁ : ℂ)‖) := by field_simp [hb31_pos.ne', hk_pos.ne']
      _ ≤ (6 * x₁) / 300 := div_le_div₀ (by positivity) hks1 (by norm_num) hd31_ge
      _ ≤ x₁ := by linarith
  have hs2_b32_ratio : s₂_r / (R * ‖b₃ - b₂‖) ≤ x₁ := by
    calc s₂_r / (R * ‖b₃ - b₂‖)
        ≤ s₂_r / (1 * ‖b₃ - b₂‖) :=
          div_le_div_of_nonneg_left hs₂_nn (mul_pos one_pos hb32_pos)
            (mul_le_mul_of_nonneg_right hR.le hb32_pos.le)
      _ = ((k : ℝ) * s₂_r) / ((k : ℝ) * ‖b₃ - b₂‖) := by field_simp [hb32_pos.ne', hk_pos.ne']
      _ ≤ (8 * x₁) / 260 := div_le_div₀ (by positivity) hks2 (by norm_num) hd32_ge
      _ ≤ x₁ := by linarith
  have hpref_eq : 1 / (R * (R - 1)) = (k : ℝ) / R := by
    rw [hR1]; field_simp [hR0.ne', hk_pos.ne']
  have hc2_tri : ‖c₂‖ ≤
      ‖b₃‖ ^ k * (‖d₁.eval b₃‖ / (R * ‖b₃ - (r₁ : ℂ)‖)) *
          (‖d₂.eval b₃‖ / (R * ‖b₃ - b₂‖)) +
        ‖c₀‖ * s₁_r * (s₁_r / (R * ‖b₃ - (r₁ : ℂ)‖)) *
          (‖d₂.eval b₃‖ / (R * ‖b₃ - b₂‖)) / ‖d₁.eval b₃‖ +
        ‖c₁‖ * s₂_r * (s₂_r / (R * ‖b₃ - b₂‖)) / ‖d₂.eval b₃‖ := by
    have hc2_split : c₂ =
        (b₃ ^ k * d₁.eval b₃ * d₂.eval b₃) / ((R : ℂ) ^ 2 * (b₃ - (r₁ : ℂ)) * (b₃ - b₂)) -
        (c₀ * (s₁_r : ℂ) ^ 2 * (d₂.eval b₃ / d₁.eval b₃)) / ((R : ℂ) ^ 2 * (b₃ - (r₁ : ℂ)) * (b₃ - b₂)) -
        (c₁ * (R : ℂ) * (s₂_r : ℂ) ^ 2 * (b₃ - (r₁ : ℂ)) / d₂.eval b₃) /
          ((R : ℂ) ^ 2 * (b₃ - (r₁ : ℂ)) * (b₃ - b₂)) := by
      dsimp [c₂]; ring
    rw [hc2_split]
    have htri : ∀ u v w : ℂ, ‖u - v - w‖ ≤ ‖u‖ + ‖v‖ + ‖w‖ := fun u v w =>
      (norm_sub_le (u - v) w).trans (add_le_add (norm_sub_le u v) le_rfl)
    refine (htri _ _ _).trans ?_
    have hs1_n : ‖(s₁_r : ℂ)‖ = s₁_r := by rw [Complex.norm_real, Real.norm_of_nonneg hs₁_nn]
    have hs2_n : ‖(s₂_r : ℂ)‖ = s₂_r := by rw [Complex.norm_real, Real.norm_of_nonneg hs₂_nn]
    have hR_n : ‖(R : ℂ)‖ = R := by rw [Complex.norm_real, Real.norm_of_nonneg hR0.le]
    have he1 : ‖(b₃ ^ k * d₁.eval b₃ * d₂.eval b₃) /
        ((R : ℂ) ^ 2 * (b₃ - (r₁ : ℂ)) * (b₃ - b₂))‖ =
        ‖b₃‖ ^ k * (‖d₁.eval b₃‖ / (R * ‖b₃ - (r₁ : ℂ)‖)) *
          (‖d₂.eval b₃‖ / (R * ‖b₃ - b₂‖)) := by
      simp only [norm_div, norm_mul, norm_pow, hR_n]
      field_simp [hR0.ne', hb31_pos.ne', hb32_pos.ne']
    have he2 : ‖(c₀ * (s₁_r : ℂ) ^ 2 * (d₂.eval b₃ / d₁.eval b₃)) /
        ((R : ℂ) ^ 2 * (b₃ - (r₁ : ℂ)) * (b₃ - b₂))‖ =
        ‖c₀‖ * s₁_r * (s₁_r / (R * ‖b₃ - (r₁ : ℂ)‖)) *
          (‖d₂.eval b₃‖ / (R * ‖b₃ - b₂‖)) / ‖d₁.eval b₃‖ := by
      simp only [norm_div, norm_mul, norm_pow, hs1_n, hR_n]
      field_simp [hR0.ne', hb31_pos.ne', hb32_pos.ne', hd1_b3_pos.ne']
    have he3 : ‖(c₁ * (R : ℂ) * (s₂_r : ℂ) ^ 2 * (b₃ - (r₁ : ℂ)) / d₂.eval b₃) /
        ((R : ℂ) ^ 2 * (b₃ - (r₁ : ℂ)) * (b₃ - b₂))‖ =
        ‖c₁‖ * s₂_r * (s₂_r / (R * ‖b₃ - b₂‖)) / ‖d₂.eval b₃‖ := by
      simp only [norm_div, norm_mul, norm_pow, hs2_n, hR_n]
      field_simp [hR0.ne', hb31_pos.ne', hb32_pos.ne', hd2_b3_pos.ne']
    rw [he1, he2, he3]
  have h2a : (1 / (R * (R - 1))) *
      ((‖b₃‖ ^ k * (‖d₁.eval b₃‖ / (R * ‖b₃ - (r₁ : ℂ)‖)) *
        (‖d₂.eval b₃‖ / (R * ‖b₃ - b₂‖))) * s₃_r) ≤ 1349 / 600 := by
    have hsz := szego_summand_le_of_sep_forty (by omega : 20 ≤ k) hb₃
      (by linarith : 40 ≤ (k : ℝ) * ‖b₃ - (r₁ : ℂ)‖)
      (by linarith : 40 ≤ (k : ℝ) * ‖b₃ - b₂‖)
    have heq_lhs :
        (1 / (R * (R - 1))) *
          ((‖b₃‖ ^ k * (‖d₁.eval b₃‖ / (R * ‖b₃ - (r₁ : ℂ)‖)) *
            (‖d₂.eval b₃‖ / (R * ‖b₃ - b₂‖))) * s₃_r) =
        (1 / (R * (R - 1))) *
          (‖b₃‖ ^ k * (R ^ 2 - ‖b₃‖ ^ 2) *
            (‖(R : ℂ) ^ 2 - starRingEnd ℂ (r₁ : ℂ) * b₃‖ / (R * ‖b₃ - (r₁ : ℂ)‖)) *
            (‖(R : ℂ) ^ 2 - starRingEnd ℂ b₂ * b₃‖ / (R * ‖b₃ - b₂‖))) := by
      rw [hd1_b3_ev, hd2_b3_ev]; dsimp [s₃_r]; ring
    rw [heq_lhs]; exact hsz
  have h2b : (1 / (R * (R - 1))) *
      ((‖c₀‖ * s₁_r * (s₁_r / (R * ‖b₃ - (r₁ : ℂ)‖)) *
        (‖d₂.eval b₃‖ / (R * ‖b₃ - b₂‖)) / ‖d₁.eval b₃‖) * s₃_r) ≤
      12 * x₁ ^ 3 * r₁ ^ (k - 2) := by
    rw [hpref_eq]
    have hrew : ((k : ℝ) / R) *
        ((‖c₀‖ * s₁_r * (s₁_r / (R * ‖b₃ - (r₁ : ℂ)‖)) *
          (‖d₂.eval b₃‖ / (R * ‖b₃ - b₂‖)) / ‖d₁.eval b₃‖) * s₃_r) =
        (((k : ℝ) * s₁_r / R) * (s₃_r / ‖d₁.eval b₃‖)) *
          ((s₁_r / (R * ‖b₃ - (r₁ : ℂ)‖)) * (‖d₂.eval b₃‖ / (R * ‖b₃ - b₂‖))) * ‖c₀‖ := by
      field_simp [hR0.ne', hd1_b3_pos.ne']
    rw [hrew]
    have hp1 : ((k : ℝ) * s₁_r / R) * (s₃_r / ‖d₁.eval b₃‖) ≤ (3 * x₁) * 4 :=
      mul_le_mul hks1_div_R hs3_div_d1 (by positivity) (by positivity)
    have hp2 : (s₁_r / (R * ‖b₃ - (r₁ : ℂ)‖)) * (‖d₂.eval b₃‖ / (R * ‖b₃ - b₂‖)) ≤ x₁ * x₁ :=
      mul_le_mul hs1_b31_ratio hd2_b3_ratio (by positivity) (by positivity)
    have hp12 : (((k : ℝ) * s₁_r / R) * (s₃_r / ‖d₁.eval b₃‖)) *
        ((s₁_r / (R * ‖b₃ - (r₁ : ℂ)‖)) * (‖d₂.eval b₃‖ / (R * ‖b₃ - b₂‖))) ≤ 12 * x₁ ^ 3 := by
      calc (((k : ℝ) * s₁_r / R) * (s₃_r / ‖d₁.eval b₃‖)) *
            ((s₁_r / (R * ‖b₃ - (r₁ : ℂ)‖)) * (‖d₂.eval b₃‖ / (R * ‖b₃ - b₂‖)))
          ≤ ((3 * x₁) * 4) * (x₁ * x₁) := mul_le_mul hp1 hp2 (by positivity) (by positivity)
        _ = 12 * x₁ ^ 3 := by ring
    exact mul_le_mul hp12 hc₀_le (norm_nonneg _) (by positivity)
  have h2c : (1 / (R * (R - 1))) *
      ((‖c₁‖ * s₂_r * (s₂_r / (R * ‖b₃ - b₂‖)) / ‖d₂.eval b₃‖) * s₃_r) ≤
      256 * x₁ ^ 3 * r₁ ^ (k - 2) := by
    rw [hpref_eq]
    have hrew : ((k : ℝ) / R) *
        ((‖c₁‖ * s₂_r * (s₂_r / (R * ‖b₃ - b₂‖)) / ‖d₂.eval b₃‖) * s₃_r) =
        (((k : ℝ) * s₂_r / R) * (s₃_r / ‖d₂.eval b₃‖)) *
          (s₂_r / (R * ‖b₃ - b₂‖)) * ‖c₁‖ := by
      field_simp [hR0.ne', hd2_b3_pos.ne']
    rw [hrew]
    have hp1 : ((k : ℝ) * s₂_r / R) * (s₃_r / ‖d₂.eval b₃‖) ≤ (8 * x₁) * 4 :=
      mul_le_mul hks2_div_R hs3_div_d2 (by positivity) (by positivity)
    have hp12 : (((k : ℝ) * s₂_r / R) * (s₃_r / ‖d₂.eval b₃‖)) *
        (s₂_r / (R * ‖b₃ - b₂‖)) ≤ 32 * x₁ ^ 2 := by
      calc (((k : ℝ) * s₂_r / R) * (s₃_r / ‖d₂.eval b₃‖)) * (s₂_r / (R * ‖b₃ - b₂‖))
          ≤ ((8 * x₁) * 4) * x₁ := mul_le_mul hp1 hs2_b32_ratio (by positivity) (by positivity)
        _ = 32 * x₁ ^ 2 := by ring
    calc (((k : ℝ) * s₂_r / R) * (s₃_r / ‖d₂.eval b₃‖)) * (s₂_r / (R * ‖b₃ - b₂‖)) * ‖c₁‖
        ≤ (32 * x₁ ^ 2) * (8 * x₁ * r₁ ^ (k - 2)) :=
          mul_le_mul hp12 hc₁_le (norm_nonneg _) (by positivity)
      _ = 256 * x₁ ^ 3 * r₁ ^ (k - 2) := by ring
  have hmul_tri : (1 / (R * (R - 1))) * (‖c₂‖ * s₃_r) ≤
      (1 / (R * (R - 1))) *
        ((‖b₃‖ ^ k * (‖d₁.eval b₃‖ / (R * ‖b₃ - (r₁ : ℂ)‖)) *
          (‖d₂.eval b₃‖ / (R * ‖b₃ - b₂‖))) * s₃_r) +
      (1 / (R * (R - 1))) *
        ((‖c₀‖ * s₁_r * (s₁_r / (R * ‖b₃ - (r₁ : ℂ)‖)) *
          (‖d₂.eval b₃‖ / (R * ‖b₃ - b₂‖)) / ‖d₁.eval b₃‖) * s₃_r) +
      (1 / (R * (R - 1))) *
        ((‖c₁‖ * s₂_r * (s₂_r / (R * ‖b₃ - b₂‖)) / ‖d₂.eval b₃‖) * s₃_r) := by
    have h1 := mul_le_mul_of_nonneg_right hc2_tri hs₃_nn
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 / (R * (R - 1)))
    have hdist : ∀ P A B C S : ℝ, P * ((A + B + C) * S) =
        P * (A * S) + P * (B * S) + P * (C * S) := by intros; ring
    rwa [hdist] at h2
  refine (hmul_tri.trans (add_le_add (add_le_add h2a h2b) h2c)).trans ?_
  linarith

end OuterRegionTwoScalarBounds

section OuterRegionTwoMain

/-- **Outer Region 2 (`x₁ > 48`, `d₁₂ ≤ 40`, `d₁₃ ≥ 300`)**: when the close pair `((r₁ : ℂ), b₂)`
is separated from the unit circle by `x₁ > 48` and `b₃` is separated from `(r₁ : ℂ)` by
`d₁₃ ≥ 300`, `norm_pow_le_newton_blaschke_of_dvd_banach` at `R = 1 + 1 / k` yields
`‖A ^ k‖ ≤ (6749 / 1000) * K` unconditionally on any complex Banach space. -/
theorem norm_pow_le_of_outer_region_two
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {A : E →L[ℂ] E} {K : ℝ} (hK : 0 ≤ K) (hA : IsKreissBounded A K)
    {r₁ : ℝ} {b₂ b₃ : ℂ}
    (hfac : (A - (r₁ : ℂ) • (1 : E →L[ℂ] E)) * (A - b₂ • (1 : E →L[ℂ] E)) *
      (A - b₃ • (1 : E →L[ℂ] E)) = 0)
    (hr₁0 : 0 ≤ r₁) (hr₁1 : r₁ ≤ 1)
    (hb₂ : ‖b₂‖ ≤ r₁) (hb₃ : ‖b₃‖ ≤ 1)
    {k : ℕ}
    (hd12 : (k : ℝ) * ‖(r₁ : ℂ) - b₂‖ ≤ 40)
    (hd13 : 300 ≤ (k : ℝ) * ‖(r₁ : ℂ) - b₃‖)
    (hx1 : 48 < (k : ℝ) * (1 - r₁)) :
    ‖A ^ k‖ ≤ (6749 / 1000) * K := by
  have ha₁ : ‖(r₁ : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hr₁0]; exact hr₁1
  have ha₂ : ‖b₂‖ ≤ 1 := hb₂.trans hr₁1
  have h13_le2 : ‖(r₁ : ℂ) - b₃‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by linarith)
  have hk150 : 150 ≤ k := by
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have : (150 : ℝ) ≤ (k : ℝ) := by
      linarith [hd13.trans (mul_le_mul_of_nonneg_left h13_le2 hk_nn)]
    exact_mod_cast this
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hd23 : 260 ≤ (k : ℝ) * ‖b₂ - b₃‖ := by
    have htri : ‖(r₁ : ℂ) - b₃‖ ≤ ‖(r₁ : ℂ) - b₂‖ + ‖b₂ - b₃‖ := by
      calc ‖(r₁ : ℂ) - b₃‖ = ‖((r₁ : ℂ) - b₂) + (b₂ - b₃)‖ := by congr 1; ring
        _ ≤ ‖(r₁ : ℂ) - b₂‖ + ‖b₂ - b₃‖ := norm_add_le _ _
    linarith [mul_le_mul_of_nonneg_left htri hk_pos.le]
  have h31 : b₃ ≠ (r₁ : ℂ) := fun heq => by
    rw [heq, sub_self, norm_zero, mul_zero] at hd13; linarith
  have h32 : b₃ ≠ b₂ := fun heq => by
    rw [heq, sub_self, norm_zero, mul_zero] at hd23; linarith
  have hdecay : r₁ ^ (k - 2) ≤ (1800 : ℝ) ^ 5 / ((k : ℝ) * (1 - r₁)) ^ 15 :=
    pow_le_of_one_sub_ge hk150 hr₁0 hr₁1 le_rfl hx1.le
  let R : ℝ := 1 + 1 / (k : ℝ)
  have hR : 1 < R := by dsimp [R]; linarith [div_pos one_pos hk_pos]
  let d₁ : Polynomial ℂ :=
    Polynomial.C ((R : ℂ) ^ 2) - Polynomial.C (starRingEnd ℂ (r₁ : ℂ)) * Polynomial.X
  let d₂ : Polynomial ℂ :=
    Polynomial.C ((R : ℂ) ^ 2) - Polynomial.C (starRingEnd ℂ b₂) * Polynomial.X
  let s₁_r : ℝ := R ^ 2 - ‖(r₁ : ℂ)‖ ^ 2
  let s₂_r : ℝ := R ^ 2 - ‖b₂‖ ^ 2
  let s₃_r : ℝ := R ^ 2 - ‖b₃‖ ^ 2
  let c₀ : ℂ := (r₁ : ℂ) ^ k
  let c₁ : ℂ :=
    (dividedDiff b₂ (r₁ : ℂ) k * d₁.eval b₂ -
      (r₁ : ℂ) ^ k * starRingEnd ℂ (r₁ : ℂ) * (1 + (s₁_r : ℂ) / d₁.eval b₂)) / (R : ℂ)
  let c₂ : ℂ :=
    (b₃ ^ k * d₁.eval b₃ * d₂.eval b₃ -
      c₀ * (s₁_r : ℂ) ^ 2 * (d₂.eval b₃ / d₁.eval b₃) -
      c₁ * (R : ℂ) * (s₂_r : ℂ) ^ 2 * (b₃ - (r₁ : ℂ)) / d₂.eval b₃) /
    ((R : ℂ) ^ 2 * (b₃ - (r₁ : ℂ)) * (b₃ - b₂))
  have hdvd := newton_blaschke_dvd_of_last_distinct (a₁ := (r₁ : ℂ)) (a₂ := b₂) (a₃ := b₃)
    hR ha₁ ha₂ hb₃ h31 h32 k
  have hnb := norm_pow_le_newton_blaschke_of_dvd_banach hK hA hfac ha₁ ha₂ hb₃ hR k
    (c₀ := c₀) (c₁ := c₁) (c₂ := c₂) hdvd
  obtain ⟨hks1_R, hks1, hks2, hks2_R, hc0, hc1, hterm01⟩ :=
    outer_region2_c0_c1_bounds hk150 hr₁0 hr₁1 hb₂ hd12 hx1
  have hterm2 := outer_region2_c2_bound hk150 hr₁0 hr₁1 hb₂ hb₃ hd13 hd23 hx1
    hks1_R hks1 hks2 hks2_R hc0 hc1
  have htail := outer_region2_tail_decay hx1 hdecay
  have hsum : (1 / (R * (R - 1))) * (‖c₀‖ * s₁_r + ‖c₁‖ * s₂_r + ‖c₂‖ * s₃_r) ≤ 6749 / 1000 := by
    have hsplit : (1 / (R * (R - 1))) * (‖c₀‖ * s₁_r + ‖c₁‖ * s₂_r + ‖c₂‖ * s₃_r) =
        ((1 / (R * (R - 1))) * (‖c₀‖ * s₁_r) + (1 / (R * (R - 1))) * (‖c₁‖ * s₂_r)) +
        (1 / (R * (R - 1))) * (‖c₂‖ * s₃_r) := by ring
    rw [hsplit]
    refine (add_le_add hterm01 hterm2).trans ?_
    linarith
  have hKmul : (K / (R * (R - 1))) * (‖c₀‖ * s₁_r + ‖c₁‖ * s₂_r + ‖c₂‖ * s₃_r) =
      ((1 / (R * (R - 1))) * (‖c₀‖ * s₁_r + ‖c₁‖ * s₂_r + ‖c₂‖ * s₃_r)) * K := by ring
  change ‖A ^ k‖ ≤ (K / (R * (R - 1))) * (‖c₀‖ * s₁_r + ‖c₁‖ * s₂_r + ‖c₂‖ * s₃_r) at hnb
  rw [hKmul] at hnb
  exact hnb.trans (mul_le_mul_of_nonneg_right hsum hK)

end OuterRegionTwoMain

end TruthMines.CubicKreissPowerBounds
