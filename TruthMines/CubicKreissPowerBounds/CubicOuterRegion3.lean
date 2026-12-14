import TruthMines.CubicKreissPowerBounds.CubicBounds

/-!
# Analytic Outer Region 3 Reduction (`x₁ > 380`, `d₁₂ < 40`, `d₁₃ < 300`)

Discharges the deep-interior cluster region (`(k : ℝ) * (1 - r₁) > 380`,
`(k : ℝ) * ‖(r₁ : ℂ) - b₂‖ < 40`, `(k : ℝ) * ‖(r₁ : ℂ) - b₃‖ < 300`) unconditionally on any
complex Banach space via polynomial power decay (`r ^ (k - 2) ≤ 1800 ^ 5 / u ^ 15`) and the
three-point exterior resolvent identity `norm_pow_le_three_point_banach` at
`w₁ = 1 + t`, `w₂ = 1 + t + i t`, `w₃ = 1 + t - i t` (`t = (x₁ - 300) / k`).
-/

set_option autoImplicit false

open TruthMines.QuadraticKreissPowerBounds

namespace TruthMines.CubicKreissPowerBounds

section PolynomialPowerDecay

/-- Degree-`15` polynomial power decay for `k ≥ 150`, `0 ≤ r ≤ 1`, and `u = k * (1 - r) ≥ 48`:
`r ^ (k - 2) ≤ 1800 ^ 5 / u ^ 15`. -/
theorem pow_le_of_one_sub_ge {k : ℕ} (hk : 150 ≤ k) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {u : ℝ} (hu_le : u ≤ (k : ℝ) * (1 - r)) (hu48 : 48 ≤ u) :
    r ^ (k - 2) ≤ (1800 : ℝ) ^ 5 / u ^ 15 := by
  have hu_pos : 0 < u := by linarith
  have hu15_pos : 0 < u ^ 15 := pow_pos hu_pos 15
  by_cases hr_zero : r = 0
  · rw [hr_zero, zero_pow (by omega : k - 2 ≠ 0)]
    exact div_nonneg (by positivity) hu15_pos.le
  · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_zero)
    let q : ℕ := (k - 2) / 5
    have hq29 : 29 ≤ q := by dsimp [q]; omega
    have h5q_le : 5 * q ≤ k - 2 := by dsimp [q]; omega
    have hk_le_6q : k ≤ 6 * q := by dsimp [q]; omega
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hq29_r : (29 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq29
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk_le_6q_r : (k : ℝ) ≤ 6 * (q : ℝ) := by exact_mod_cast hk_le_6q
    set x : ℝ := (1 - r) / r
    have hx0 : 0 ≤ x := div_nonneg (by linarith) hr_pos.le
    have h1x_eq : 1 + x = r⁻¹ := by
      dsimp [x]; field_simp [hr_pos.ne']; ring
    have h1x_ge1 : 1 ≤ 1 + x := by linarith
    have hx_ge : u / (6 * (q : ℝ)) ≤ x := by
      have h1 : u / (6 * (q : ℝ)) ≤ u / (k : ℝ) :=
        div_le_div_of_nonneg_left hu_pos.le hk_pos hk_le_6q_r
      have h2 : u / (k : ℝ) ≤ 1 - r := (div_le_iff₀ hk_pos).mpr (by linarith)
      have h3 : 1 - r ≤ (1 - r) / r := by
        rw [le_div_iff₀ hr_pos]
        nlinarith
      exact (h1.trans h2).trans h3
    have hcub := one_add_pow_ge_cubic hx0 q
    have hq_poly : (3 / 25 : ℝ) * (q : ℝ) ^ 3 ≤
        (q : ℝ) * ((q : ℝ) - 1) * ((q : ℝ) - 2) / 6 := by
      have hsq : (18 / 25 : ℝ) * (q : ℝ) ^ 2 ≤ ((q : ℝ) - 1) * ((q : ℝ) - 2) := by
        nlinarith [sq_nonneg ((q : ℝ) - 29)]
      have hmul := mul_le_mul_of_nonneg_left hsq (div_nonneg hq_pos.le (by norm_num : (0 : ℝ) ≤ 6))
      linarith
    have hx3_ge : u ^ 3 / (216 * (q : ℝ) ^ 3) ≤ x ^ 3 := by
      have hbase_nn : 0 ≤ u / (6 * (q : ℝ)) := by positivity
      have hp := pow_le_pow_left₀ hbase_nn hx_ge 3
      have hrew : (u / (6 * (q : ℝ))) ^ 3 = u ^ 3 / (216 * (q : ℝ) ^ 3) := by ring
      rwa [hrew] at hp
    have hterm3 : u ^ 3 / 1800 ≤ ((q : ℝ) * ((q : ℝ) - 1) * ((q : ℝ) - 2) / 6) * x ^ 3 := by
      calc u ^ 3 / 1800
          = ((3 / 25 : ℝ) * (q : ℝ) ^ 3) * (u ^ 3 / (216 * (q : ℝ) ^ 3)) := by
            field_simp [hq_pos.ne']; ring
        _ ≤ ((q : ℝ) * ((q : ℝ) - 1) * ((q : ℝ) - 2) / 6) * x ^ 3 :=
            mul_le_mul hq_poly hx3_ge (by positivity)
              (div_nonneg (by nlinarith [hq29_r]) (by norm_num))
    have hq_pow : u ^ 3 / 1800 ≤ (1 + x) ^ q := by
      have hnn1 : 0 ≤ (q : ℝ) * x := mul_nonneg hq_pos.le hx0
      have hnn2 : 0 ≤ ((q : ℝ) * ((q : ℝ) - 1) / 2) * x ^ 2 :=
        mul_nonneg (div_nonneg (mul_nonneg hq_pos.le (by linarith)) (by norm_num)) (sq_nonneg x)
      linarith
    have h5q_pow : u ^ 15 / (1800 : ℝ) ^ 5 ≤ (1 + x) ^ (5 * q) := by
      have hp5 := pow_le_pow_left₀ (by positivity) hq_pow 5
      have hlhs : (u ^ 3 / 1800) ^ 5 = u ^ 15 / (1800 : ℝ) ^ 5 := by ring
      rw [hlhs, ← pow_mul, Nat.mul_comm q 5] at hp5
      exact hp5
    have hk2_pow : u ^ 15 / (1800 : ℝ) ^ 5 ≤ (r ^ (k - 2))⁻¹ := by
      calc u ^ 15 / (1800 : ℝ) ^ 5
          ≤ (1 + x) ^ (5 * q) := h5q_pow
        _ ≤ (1 + x) ^ (k - 2) := pow_le_pow_right₀ h1x_ge1 h5q_le
        _ = (r ^ (k - 2))⁻¹ := by rw [h1x_eq, inv_pow]
    have hrk_pos : 0 < r ^ (k - 2) := pow_pos hr_pos (k - 2)
    rw [le_div_iff₀ hu15_pos]
    have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < (1800 : ℝ) ^ 5)).mp hk2_pow
    have hcancel : (r ^ (k - 2))⁻¹ * (1800 : ℝ) ^ 5 * r ^ (k - 2) = (1800 : ℝ) ^ 5 := by
      field_simp [hrk_pos.ne']
    nlinarith

/-- Second-order divided difference bound: if `‖a₁‖, ‖a₂‖, ‖a₃‖ ≤ ρ` (`0 ≤ ρ`), then for all
`2 ≤ n`, `‖dividedDiff2 a₁ a₂ a₃ n‖ ≤ (n : ℝ) ^ 2 * ρ ^ (n - 2)`. -/
lemma norm_dividedDiff2_le_sq_mul_pow {a₁ a₂ a₃ : ℂ} {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (h1 : ‖a₁‖ ≤ ρ) (h2 : ‖a₂‖ ≤ ρ) (h3 : ‖a₃‖ ≤ ρ) :
    ∀ {n : ℕ}, 2 ≤ n → ‖dividedDiff2 a₁ a₂ a₃ n‖ ≤ (n : ℝ) ^ 2 * ρ ^ (n - 2)
  | 0, hn => by omega
  | 1, hn => by omega
  | 2, _ => by simp
  | m + 3, _ => by
      have ih := norm_dividedDiff2_le_sq_mul_pow hρ0 h1 h2 h3 (n := m + 2) (by omega)
      have hdd1 : ‖dividedDiff a₂ a₁ (m + 2)‖ ≤ ((m + 2 : ℕ) : ℝ) * ρ ^ (m + 1) := by
        simpa using norm_dividedDiff_le_mul h2 h1 (m + 2)
      rw [dividedDiff2_succ]
      calc ‖a₃ * dividedDiff2 a₁ a₂ a₃ (m + 2) + dividedDiff a₂ a₁ (m + 2)‖
          ≤ ‖a₃‖ * ‖dividedDiff2 a₁ a₂ a₃ (m + 2)‖ + ‖dividedDiff a₂ a₁ (m + 2)‖ := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_mul]
        _ ≤ ρ * (((m + 2 : ℕ) : ℝ) ^ 2 * ρ ^ m) + ((m + 2 : ℕ) : ℝ) * ρ ^ (m + 1) := by
            have hm_sub : m + 2 - 2 = m := by omega
            rw [hm_sub] at ih
            exact add_le_add (mul_le_mul h3 ih (norm_nonneg _) hρ0) hdd1
        _ = (((m + 2 : ℕ) : ℝ) ^ 2 + ((m + 2 : ℕ) : ℝ)) * ρ ^ (m + 1) := by
            rw [pow_succ ρ m]; ring
        _ ≤ ((m + 3 : ℕ) : ℝ) ^ 2 * ρ ^ (m + 3 - 2) := by
            have hm_sub3 : m + 3 - 2 = m + 1 := by omega
            rw [hm_sub3]
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hρ0 (m + 1))
            push_cast
            nlinarith

end PolynomialPowerDecay

section OuterRegionThree

private lemma outer_region3_scalar_decay {u ρ : ℝ} {k : ℕ}
    (hu80 : 80 < u) (hρ0 : 0 ≤ ρ) (hdecay : ρ ^ (k - 2) ≤ (1800 : ℝ) ^ 5 / u ^ 15) :
    3993 * (1 + 22 * u + 121 * u ^ 2) * ρ ^ (k - 2) ≤ 6749 / 1000 := by
  have hu_pos : 0 < u := by linarith
  have hpoly_u : 1 + 22 * u + 121 * u ^ 2 ≤ 144 * u ^ 2 := by
    nlinarith [hu80]
  have hu13 : (80 : ℝ) ^ 13 ≤ u ^ 13 :=
    pow_le_pow_left₀ (by norm_num) hu80.le 13
  calc 3993 * (1 + 22 * u + 121 * u ^ 2) * ρ ^ (k - 2)
      ≤ (3993 * (144 * u ^ 2)) * ((1800 : ℝ) ^ 5 / u ^ 15) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpoly_u (by norm_num))
          hdecay (pow_nonneg hρ0 _) (by positivity)
    _ = (3993 * 144 * (1800 : ℝ) ^ 5) / u ^ 13 := by
        have hu2_ne : u ^ 2 ≠ 0 := pow_ne_zero 2 hu_pos.ne'
        have hu13_ne : u ^ 13 ≠ 0 := pow_ne_zero 13 hu_pos.ne'
        have hsplit : u ^ 15 = u ^ 2 * u ^ 13 := by ring
        rw [hsplit]
        field_simp [hu2_ne, hu13_ne]
    _ ≤ (3993 * 144 * (1800 : ℝ) ^ 5) / (80 : ℝ) ^ 13 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hu13
    _ ≤ 6749 / 1000 := by norm_num

/-- **Outer Region 3 (`x₁ > 380`, `d₁₂ < 40`, `d₁₃ < 300`)**: when all three cubic roots sit deep
inside the unit disk near `r₁`, probing `norm_pow_le_three_point_banach` at
`w₁ = 1 + t`, `w₂ = 1 + t + i t`, `w₃ = 1 + t - i t` (`t = (x₁ - 300) / k`) yields
`‖A ^ k‖ ≤ K ≤ (6749 / 1000) * K`. -/
theorem norm_pow_le_of_outer_region_three
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {A : E →L[ℂ] E} {K : ℝ} (hK : 0 ≤ K) (hA : IsKreissBounded A K)
    {r₁ : ℝ} {b₂ b₃ : ℂ}
    (hfac : (A - (r₁ : ℂ) • (1 : E →L[ℂ] E)) * (A - b₂ • (1 : E →L[ℂ] E)) *
      (A - b₃ • (1 : E →L[ℂ] E)) = 0)
    (hr₁0 : 0 ≤ r₁) (hr₁1 : r₁ ≤ 1)
    (hb₂ : ‖b₂‖ ≤ r₁)
    {k : ℕ}
    (hd12 : (k : ℝ) * ‖(r₁ : ℂ) - b₂‖ < 40)
    (hd13 : (k : ℝ) * ‖(r₁ : ℂ) - b₃‖ < 300)
    (hx1 : 380 < (k : ℝ) * (1 - r₁)) :
    ‖A ^ k‖ ≤ (6749 / 1000) * K := by
  have hk_gt : (380 : ℝ) < (k : ℝ) := by
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have h1r : 1 - r₁ ≤ 1 := by linarith
    linarith [mul_le_of_le_one_right hk_nn h1r]
  have hk381 : 381 ≤ k := by
    have hlt : 380 < k := by exact_mod_cast hk_gt
    omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  set x₁ : ℝ := (k : ℝ) * (1 - r₁)
  set u : ℝ := x₁ - 300
  have hu80 : 80 < u := by dsimp [u]; linarith
  have hu_pos : 0 < u := by linarith
  have hx₁_le_k : x₁ ≤ (k : ℝ) := by
    dsimp [x₁]; nlinarith
  set t : ℝ := u / (k : ℝ)
  have ht_pos : 0 < t := div_pos hu_pos hk_pos
  have ht_lt1 : t < 1 := (div_lt_one hk_pos).mpr (by dsimp [u]; linarith)
  set ρ : ℝ := 1 - t
  have hρ0 : 0 ≤ ρ := by dsimp [ρ]; linarith
  have hρ1 : ρ ≤ 1 := by dsimp [ρ]; linarith
  have hu_eq_kρ : u = (k : ℝ) * (1 - ρ) := by
    dsimp [ρ, t]; field_simp [hk_pos.ne']; ring
  have hdecay : ρ ^ (k - 2) ≤ (1800 : ℝ) ^ 5 / u ^ 15 :=
    pow_le_of_one_sub_ge (by omega) hρ0 hρ1 hu_eq_kρ.le (by linarith)
  -- Root norm bounds ≤ ρ:
  have hr₁_eq : r₁ = 1 - x₁ / (k : ℝ) := by
    dsimp [x₁]; field_simp [hk_pos.ne']; ring
  have hr₁_le_ρ : ‖(r₁ : ℂ)‖ ≤ ρ := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr₁0, hr₁_eq]
    dsimp [ρ, t, u]
    have : (x₁ - 300) / (k : ℝ) ≤ x₁ / (k : ℝ) := by gcongr; linarith
    linarith
  have hb₂_le_ρ : ‖b₂‖ ≤ ρ := hb₂.trans (by
    rw [Complex.norm_real, Real.norm_of_nonneg hr₁0] at hr₁_le_ρ; exact hr₁_le_ρ)
  have hb₃_le_ρ : ‖b₃‖ ≤ ρ := by
    have hdiff : ‖b₃ - (r₁ : ℂ)‖ < 300 / (k : ℝ) := by
      rw [norm_sub_rev, lt_div_iff₀ hk_pos]; linarith
    calc ‖b₃‖ = ‖(r₁ : ℂ) + (b₃ - (r₁ : ℂ))‖ := by congr 1; ring
      _ ≤ ‖(r₁ : ℂ)‖ + ‖b₃ - (r₁ : ℂ)‖ := norm_add_le _ _
      _ ≤ r₁ + 300 / (k : ℝ) := by
          rw [Complex.norm_real, Real.norm_of_nonneg hr₁0]; linarith
      _ = ρ := by rw [hr₁_eq]; dsimp [ρ, t, u]; ring
  -- Root distances from 1 are ≤ 9 * t:
  have h1_r1 : ‖(1 : ℂ) - (r₁ : ℂ)‖ ≤ 9 * t := by
    have heq : (1 : ℂ) - (r₁ : ℂ) = ((1 - r₁ : ℝ) : ℂ) := by push_cast; ring
    rw [heq, Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ 1 - r₁)]
    have h1r_eq : 1 - r₁ = x₁ / (k : ℝ) := by linarith [hr₁_eq]
    rw [h1r_eq]; dsimp [t]
    rw [ ← mul_div_assoc]
    gcongr
    dsimp [u] at hu80 ⊢; linarith
  have h1_b2 : ‖(1 : ℂ) - b₂‖ ≤ 9 * t := by
    have hd : ‖(r₁ : ℂ) - b₂‖ ≤ 40 / (k : ℝ) := (le_div_iff₀ hk_pos).mpr (by linarith)
    have h1r_eq : ‖(1 : ℂ) - (r₁ : ℂ)‖ = x₁ / (k : ℝ) := by
      have heq : (1 : ℂ) - (r₁ : ℂ) = ((1 - r₁ : ℝ) : ℂ) := by push_cast; ring
      rw [heq, Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ 1 - r₁)]
      linarith [hr₁_eq]
    calc ‖(1 : ℂ) - b₂‖ = ‖((1 : ℂ) - (r₁ : ℂ)) + ((r₁ : ℂ) - b₂)‖ := by congr 1; ring
      _ ≤ ‖(1 : ℂ) - (r₁ : ℂ)‖ + ‖(r₁ : ℂ) - b₂‖ := norm_add_le _ _
      _ ≤ x₁ / (k : ℝ) + 40 / (k : ℝ) := by linarith
      _ = (x₁ + 40) / (k : ℝ) := by ring
      _ ≤ (9 * u) / (k : ℝ) := by gcongr; dsimp [u] at hu80 ⊢; linarith
      _ = 9 * t := by dsimp [t]; ring
  have h1_b3 : ‖(1 : ℂ) - b₃‖ ≤ 9 * t := by
    have hd : ‖(r₁ : ℂ) - b₃‖ ≤ 300 / (k : ℝ) := (le_div_iff₀ hk_pos).mpr (by linarith)
    have h1r_eq : ‖(1 : ℂ) - (r₁ : ℂ)‖ = x₁ / (k : ℝ) := by
      have heq : (1 : ℂ) - (r₁ : ℂ) = ((1 - r₁ : ℝ) : ℂ) := by push_cast; ring
      rw [heq, Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ 1 - r₁)]
      linarith [hr₁_eq]
    calc ‖(1 : ℂ) - b₃‖ = ‖((1 : ℂ) - (r₁ : ℂ)) + ((r₁ : ℂ) - b₃)‖ := by congr 1; ring
      _ ≤ ‖(1 : ℂ) - (r₁ : ℂ)‖ + ‖(r₁ : ℂ) - b₃‖ := norm_add_le _ _
      _ ≤ x₁ / (k : ℝ) + 300 / (k : ℝ) := by linarith
      _ = (x₁ + 300) / (k : ℝ) := by ring
      _ ≤ (9 * u) / (k : ℝ) := by gcongr; dsimp [u] at hu80 ⊢; linarith
      _ = 9 * t := by dsimp [t]; ring
  -- Three exterior probes:
  let w₁ : ℂ := 1 + (t : ℂ)
  let w₂ : ℂ := 1 + (t : ℂ) + (t : ℂ) * Complex.I
  let w₃ : ℂ := 1 + (t : ℂ) - (t : ℂ) * Complex.I
  have hw₁_ge : 1 + t ≤ ‖w₁‖ := by
    have hre : w₁.re = 1 + t := by simp [w₁]
    linarith [Complex.re_le_norm w₁, hre]
  have hw₂_ge : 1 + t ≤ ‖w₂‖ := by
    have hre : w₂.re = 1 + t := by simp [w₂]
    linarith [Complex.re_le_norm w₂, hre]
  have hw₃_ge : 1 + t ≤ ‖w₃‖ := by
    have hre : w₃.re = 1 + t := by simp [w₃]
    linarith [Complex.re_le_norm w₃, hre]
  have hw₁_gt1 : 1 < ‖w₁‖ := by linarith
  have hw₂_gt1 : 1 < ‖w₂‖ := by linarith
  have hw₃_gt1 : 1 < ‖w₃‖ := by linarith
  have htc_norm : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
  have hw12_norm : ‖w₁ - w₂‖ = t := by
    have h : w₁ - w₂ = -((t : ℂ) * Complex.I) := by dsimp [w₁, w₂]; ring
    rw [h, norm_neg, norm_mul, htc_norm, Complex.norm_I, mul_one]
  have hw13_norm : ‖w₁ - w₃‖ = t := by
    have h : w₁ - w₃ = (t : ℂ) * Complex.I := by dsimp [w₁, w₃]; ring
    rw [h, norm_mul, htc_norm, Complex.norm_I, mul_one]
  have hw23_norm : ‖w₂ - w₃‖ = 2 * t := by
    have h : w₂ - w₃ = (2 : ℂ) * (t : ℂ) * Complex.I := by dsimp [w₂, w₃]; ring
    rw [h, norm_mul, norm_mul, Complex.norm_ofNat, htc_norm, Complex.norm_I, mul_one]
  have hw12_ne : w₁ ≠ w₂ := fun heq => by rw [heq, sub_self, norm_zero] at hw12_norm; linarith
  have hw13_ne : w₁ ≠ w₃ := fun heq => by rw [heq, sub_self, norm_zero] at hw13_norm; linarith
  have hw23_ne : w₂ ≠ w₃ := fun heq => by rw [heq, sub_self, norm_zero] at hw23_norm; linarith
  -- Probe-to-1 distances ≤ 2 * t:
  have hw_one : ∀ w ∈ ({w₁, w₂, w₃} : Set ℂ), ‖w - 1‖ ≤ 2 * t := by
    intro w hw
    rcases hw with rfl | rfl | rfl
    · have : w₁ - 1 = (t : ℂ) := by dsimp [w₁]; ring
      rw [this, htc_norm]; linarith
    · have : w₂ - 1 = (t : ℂ) + (t : ℂ) * Complex.I := by dsimp [w₂]; ring
      rw [this]
      calc ‖(t : ℂ) + (t : ℂ) * Complex.I‖
          ≤ ‖(t : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = 2 * t := by rw [norm_mul, htc_norm, Complex.norm_I]; ring
    · have : w₃ - 1 = (t : ℂ) - (t : ℂ) * Complex.I := by dsimp [w₃]; ring
      rw [this]
      calc ‖(t : ℂ) - (t : ℂ) * Complex.I‖
          ≤ ‖(t : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := norm_sub_le _ _
        _ = 2 * t := by rw [norm_mul, htc_norm, Complex.norm_I]; ring
  have hw_root : ∀ w ∈ ({w₁, w₂, w₃} : Set ℂ),
      ‖w - (r₁ : ℂ)‖ ≤ 11 * t ∧ ‖w - b₂‖ ≤ 11 * t ∧ ‖w - b₃‖ ≤ 11 * t := by
    intro w hw
    have hw1 := hw_one w hw
    refine ⟨?_, ?_, ?_⟩
    · calc ‖w - (r₁ : ℂ)‖ = ‖(w - 1) + ((1 : ℂ) - (r₁ : ℂ))‖ := by congr 1; ring
        _ ≤ ‖w - 1‖ + ‖(1 : ℂ) - (r₁ : ℂ)‖ := norm_add_le _ _
        _ ≤ 11 * t := by linarith
    · calc ‖w - b₂‖ = ‖(w - 1) + ((1 : ℂ) - b₂)‖ := by congr 1; ring
        _ ≤ ‖w - 1‖ + ‖(1 : ℂ) - b₂‖ := norm_add_le _ _
        _ ≤ 11 * t := by linarith
    · calc ‖w - b₃‖ = ‖(w - 1) + ((1 : ℂ) - b₃)‖ := by congr 1; ring
        _ ≤ ‖w - 1‖ + ‖(1 : ℂ) - b₃‖ := norm_add_le _ _
        _ ≤ 11 * t := by linarith
  -- Bound cubicPairMoment for any two probes in {w₁, w₂, w₃}:
  have hdd0 : ‖(r₁ : ℂ) ^ k‖ ≤ ρ ^ (k - 2) := by
    rw [norm_pow]
    calc ‖(r₁ : ℂ)‖ ^ k ≤ ρ ^ k := pow_le_pow_left₀ (norm_nonneg _) hr₁_le_ρ k
      _ ≤ ρ ^ (k - 2) := pow_le_pow_of_le_one hρ0 hρ1 (by omega)
  have hdd1 : ‖dividedDiff b₂ (r₁ : ℂ) k‖ ≤ (k : ℝ) * ρ ^ (k - 2) := by
    calc ‖dividedDiff b₂ (r₁ : ℂ) k‖
        ≤ (k : ℝ) * ρ ^ (k - 1) := norm_dividedDiff_le_mul hb₂_le_ρ hr₁_le_ρ k
      _ ≤ (k : ℝ) * ρ ^ (k - 2) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ0 hρ1 (by omega)) hk_pos.le
  have hdd2 : ‖dividedDiff2 (r₁ : ℂ) b₂ b₃ k‖ ≤ (k : ℝ) ^ 2 * ρ ^ (k - 2) :=
    norm_dividedDiff2_le_sq_mul_pow hρ0 hr₁_le_ρ hb₂_le_ρ hb₃_le_ρ (by omega)
  have hkt : (k : ℝ) * t = u := by dsimp [t]; exact mul_div_cancel₀ u hk_pos.ne'
  have hmom_le : ∀ wb ∈ ({w₁, w₂, w₃} : Set ℂ), ∀ wc ∈ ({w₁, w₂, w₃} : Set ℂ),
      ‖cubicPairMoment (r₁ : ℂ) b₂ b₃ k wb wc‖ ≤ (1 + 22 * u + 121 * u ^ 2) * ρ ^ (k - 2) := by
    intro wb hwb wc hwc
    have hrb := hw_root wb hwb
    have hrc := hw_root wc hwc
    have hlin_le : ‖wb + wc - b₂ - b₃‖ ≤ 22 * t := by
      calc ‖wb + wc - b₂ - b₃‖ = ‖(wb - b₂) + (wc - b₃)‖ := by congr 1; ring
        _ ≤ ‖wb - b₂‖ + ‖wc - b₃‖ := norm_add_le _ _
        _ ≤ 22 * t := by linarith [hrb.2.1, hrc.2.2]
    have hquad_le : ‖(wb - b₃) * (wc - b₃)‖ ≤ 121 * t ^ 2 := by
      rw [norm_mul]
      calc ‖wb - b₃‖ * ‖wc - b₃‖ ≤ (11 * t) * (11 * t) :=
            mul_le_mul hrb.2.2 hrc.2.2 (norm_nonneg _) (by positivity)
        _ = 121 * t ^ 2 := by ring
    unfold cubicPairMoment
    calc ‖(r₁ : ℂ) ^ k - dividedDiff b₂ (r₁ : ℂ) k * (wb + wc - b₂ - b₃) +
            dividedDiff2 (r₁ : ℂ) b₂ b₃ k * ((wb - b₃) * (wc - b₃))‖
        ≤ ‖(r₁ : ℂ) ^ k - dividedDiff b₂ (r₁ : ℂ) k * (wb + wc - b₂ - b₃)‖ +
            ‖dividedDiff2 (r₁ : ℂ) b₂ b₃ k * ((wb - b₃) * (wc - b₃))‖ := norm_add_le _ _
      _ ≤ ‖(r₁ : ℂ) ^ k‖ + ‖dividedDiff b₂ (r₁ : ℂ) k‖ * ‖wb + wc - b₂ - b₃‖ +
            ‖dividedDiff2 (r₁ : ℂ) b₂ b₃ k‖ * ‖(wb - b₃) * (wc - b₃)‖ := by
          have hsub := norm_sub_le ((r₁ : ℂ) ^ k)
            (dividedDiff b₂ (r₁ : ℂ) k * (wb + wc - b₂ - b₃))
          rw [norm_mul] at hsub
          rw [norm_mul]
          exact add_le_add hsub le_rfl
      _ ≤ ρ ^ (k - 2) + ((k : ℝ) * ρ ^ (k - 2)) * (22 * t) +
            ((k : ℝ) ^ 2 * ρ ^ (k - 2)) * (121 * t ^ 2) := by
          gcongr
      _ = (1 + 22 * ((k : ℝ) * t) + 121 * ((k : ℝ) * t) ^ 2) * ρ ^ (k - 2) := by ring
      _ = (1 + 22 * u + 121 * u ^ 2) * ρ ^ (k - 2) := by rw [hkt]
  have hprod_root : ∀ wa ∈ ({w₁, w₂, w₃} : Set ℂ),
      ‖(wa - (r₁ : ℂ)) * (wa - b₂) * (wa - b₃)‖ ≤ 1331 * t ^ 3 := by
    intro wa hwa
    obtain ⟨h1, h2, h3⟩ := hw_root wa hwa
    rw [norm_mul, norm_mul]
    have h12 : ‖wa - (r₁ : ℂ)‖ * ‖wa - b₂‖ ≤ (11 * t) * (11 * t) :=
      mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    calc ‖wa - (r₁ : ℂ)‖ * ‖wa - b₂‖ * ‖wa - b₃‖
        ≤ ((11 * t) * (11 * t)) * (11 * t) :=
          mul_le_mul h12 h3 (norm_nonneg _) (by positivity)
      _ = 1331 * t ^ 3 := by ring
  have ht3_pos : 0 < t ^ 3 := pow_pos ht_pos 3
  have hterm_bound : ∀ {wa wb wc : ℂ},
      wa ∈ ({w₁, w₂, w₃} : Set ℂ) → wb ∈ ({w₁, w₂, w₃} : Set ℂ) → wc ∈ ({w₁, w₂, w₃} : Set ℂ) →
      t ^ 3 ≤ ‖(wa - wb) * (wa - wc)‖ * (‖wa‖ - 1) →
      ‖cubicPairMoment (r₁ : ℂ) b₂ b₃ k wb wc * ((wa - (r₁ : ℂ)) * (wa - b₂) * (wa - b₃))‖ /
          (‖(wa - wb) * (wa - wc)‖ * (‖wa‖ - 1)) ≤
        1331 * (1 + 22 * u + 121 * u ^ 2) * ρ ^ (k - 2) := by
    intro wa wb wc hwa hwb hwc hden
    have hnum : ‖cubicPairMoment (r₁ : ℂ) b₂ b₃ k wb wc *
        ((wa - (r₁ : ℂ)) * (wa - b₂) * (wa - b₃))‖ ≤
        ((1 + 22 * u + 121 * u ^ 2) * ρ ^ (k - 2)) * (1331 * t ^ 3) := by
      rw [norm_mul]
      exact mul_le_mul (hmom_le wb hwb wc hwc) (hprod_root wa hwa) (norm_nonneg _) (by positivity)
    calc ‖cubicPairMoment (r₁ : ℂ) b₂ b₃ k wb wc * ((wa - (r₁ : ℂ)) * (wa - b₂) * (wa - b₃))‖ /
            (‖(wa - wb) * (wa - wc)‖ * (‖wa‖ - 1))
        ≤ (((1 + 22 * u + 121 * u ^ 2) * ρ ^ (k - 2)) * (1331 * t ^ 3)) / t ^ 3 :=
          div_le_div₀ (by positivity) hnum ht3_pos hden
      _ = 1331 * (1 + 22 * u + 121 * u ^ 2) * ρ ^ (k - 2) := by
          field_simp [ht3_pos.ne']
  have hden1 : t ^ 3 ≤ ‖(w₁ - w₂) * (w₁ - w₃)‖ * (‖w₁‖ - 1) := by
    rw [norm_mul, hw12_norm, hw13_norm]
    calc t ^ 3 = (t * t) * t := by ring
      _ ≤ (t * t) * (‖w₁‖ - 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hden2 : t ^ 3 ≤ ‖(w₂ - w₁) * (w₂ - w₃)‖ * (‖w₂‖ - 1) := by
    rw [norm_mul, norm_sub_rev w₂ w₁, hw12_norm, hw23_norm]
    have h2 : t * t ≤ t * (2 * t) :=
      mul_le_mul_of_nonneg_left (by linarith : t ≤ 2 * t) ht_pos.le
    calc t ^ 3 = (t * t) * t := by ring
      _ ≤ (t * (2 * t)) * (‖w₂‖ - 1) :=
          mul_le_mul h2 (by linarith : t ≤ ‖w₂‖ - 1) ht_pos.le (by positivity)
  have hden3 : t ^ 3 ≤ ‖(w₃ - w₁) * (w₃ - w₂)‖ * (‖w₃‖ - 1) := by
    rw [norm_mul, norm_sub_rev w₃ w₁, hw13_norm, norm_sub_rev w₃ w₂, hw23_norm]
    have h2 : t * t ≤ t * (2 * t) :=
      mul_le_mul_of_nonneg_left (by linarith : t ≤ 2 * t) ht_pos.le
    calc t ^ 3 = (t * t) * t := by ring
      _ ≤ (t * (2 * t)) * (‖w₃‖ - 1) :=
          mul_le_mul h2 (by linarith : t ≤ ‖w₃‖ - 1) ht_pos.le (by positivity)
  have hmain := norm_pow_le_three_point_banach hA hfac hw₁_gt1 hw₂_gt1 hw₃_gt1
    hw12_ne hw13_ne hw23_ne k
  have hm1 : w₁ ∈ ({w₁, w₂, w₃} : Set ℂ) := by simp
  have hm2 : w₂ ∈ ({w₁, w₂, w₃} : Set ℂ) := by simp
  have hm3 : w₃ ∈ ({w₁, w₂, w₃} : Set ℂ) := by simp
  have ht1 := hterm_bound hm1 hm2 hm3 hden1
  have ht2 := hterm_bound hm2 hm1 hm3 hden2
  have ht3 := hterm_bound hm3 hm1 hm2 hden3
  have htot_le : 3993 * (1 + 22 * u + 121 * u ^ 2) * ρ ^ (k - 2) ≤ 6749 / 1000 :=
    outer_region3_scalar_decay hu80 hρ0 hdecay
  refine hmain.trans ?_
  refine mul_le_mul_of_nonneg_right ?_ hK
  refine (add_le_add (add_le_add ht1 ht2) ht3).trans ?_
  have hsum3 :
      1331 * (1 + 22 * u + 121 * u ^ 2) * ρ ^ (k - 2) +
        1331 * (1 + 22 * u + 121 * u ^ 2) * ρ ^ (k - 2) +
        1331 * (1 + 22 * u + 121 * u ^ 2) * ρ ^ (k - 2) =
      3993 * (1 + 22 * u + 121 * u ^ 2) * ρ ^ (k - 2) := by ring
  rw [hsum3]
  exact htot_le

end OuterRegionThree

end TruthMines.CubicKreissPowerBounds
