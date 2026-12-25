module

public import TruthMines.Results.DujellaPellianUnicity.ThreePrimeUnicity

/-!
# Dominant Prime-Power Dujella Unicity Across Even Multi-Prime and Double-Square Families

This module develops two elementary pure-integer Pell norm-shift exclusions in `ℤ[√(k^2 + 1)]`
avoiding `p`-adic completions and Baker's linear forms in logarithms:

1. **The Full-Period `E`-Shift (`e_shift_exclusion`)**: Multiplying a reduced primitive solution
   `(u, v)` of `u^2 - (k^2 + 1) * v^2 = k₁^2` by `ε + √(k^2 + 1)` (norm `-k^2`) yields a pair
   `(X_E, Y_E)` of norm `-k^2 * k₁^2` with `0 < Y_E < k * k₁`. Any factor `D` dividing both
   `u + ε * v` and `k^2` divides `gcd(X_E, Y_E)`; whenever `k^2 * k₁^2 < 2 * k * D^2`, the reduced
   quotient violates `no_coprime_pell_of_abs_lt_two_mul`.
2. **The Half-Period `H`-Shift (`h_shift_exclusion`)**: Multiplying `(u, v)` by
   `(k - ε) + √(k^2 + 1)` (norm `-2 * ε * k`) yields `(X_H, Y_H)` of norm `(-2 * ε * k) * k₁^2`.
   Any factor `D` dividing both `u - ε * v` and `k` divides `gcd(X_H, Y_H)`; whenever `k₁ < D`
   and `2 * k < k₁^2`, the fundamental unit classification `pell_neg_one_unique_small` rules out
   `|N_H| = 1` and `no_coprime_pell_of_abs_lt_two_mul` rules out `1 < |N_H| < 2 * k`.

Combining these two shifts yields unconditional Dujella unicity across previously open regimes:

* **Universal Large-Prime-Factor Unicity for Arbitrary `ω(k)` (`dujella_unicity_of_large_odd_prime_factor`)**:
  For every positive integer `P₀ ≥ 1` (with arbitrarily many prime divisors) and every odd prime `q`
  coprime to `P₀` with `P₀^3 < 2 * q`, `k = P₀ * q` admits no exceptional solution in `0 < y < k - 1`,
  establishing infinite families of Dujella unicity for every `ω(k) ≥ 1`.
* **General Even Dominant Prime-Power Unicity Including Double-Squares `k = 2 * s^2`
  (`dujella_unicity_even_dominant_prime_pow`)**: For every `a ≥ 1`, odd `P₀ ≥ 1`, odd prime `q`
  coprime to `P₀`, and `n ≥ 1` with `2^(3*(a-1)) * P₀^3 < q^n` and `(2 ≤ n → 2^(a-1) * P₀ < q)`,
  every exceptional solution at `k = 2^a * P₀ * q^n` satisfies `k = 2 * y^2 ∧ x = y * (k + 1)`.
  This unconditionally settles infinite families of:
  - two-prime double-squares `k = 2^(2a'+1) * q^(2n')` (`2k` a square, left open in
    `yachi/lean-playground#64`),
  - three-prime double-squares `k = 2 * p^(2m') * q^(2n')` and `k = 2^(2a'+1) * p^(2m') * q^(2n')`,
  - higher 2-adic three-prime parameters `k = 2^a * p^m * q^n` (`a ≥ 2`), and
  - even parameters `k = 2^a * P₀ * q^n` with arbitrarily many distinct prime divisors.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.DujellaPellianUnicity

/-! ## Fundamental Unit Thresholds and Pure-Integer `E`-Shift / `H`-Shift Exclusions -/

/-- Every reduced primitive solution `(u, v)` attached to an exceptional Dujella solution
(`0 < y < k - 1`) satisfies `u + v < k * k₁`. -/
theorem uv_add_lt_mul_level {k x y : ℤ} (hk : 2 ≤ k)
    (hexc : IsExceptionalDujellaSolution k x y)
    (R : ReducedDujellaSolution k x y) :
    R.u + R.v < k * R.k₁ := by
  have hs_ge1 : 1 ≤ R.s := R.hs_pos
  rcases eq_or_lt_of_le hs_ge1 with hs1 | hs_gt1
  · have hk1_eq : R.k₁ = k := by
      have h := R.hk_eq
      rw [← hs1, one_mul] at h
      exact h.symm
    have hy_eq : y = R.v := by
      have h := R.hy_eq
      rw [← hs1, one_mul] at h
      exact h
    have hv_le : R.v ≤ k - 2 := by
      have hlt := hexc.2.2.2
      omega
    have hv_pos : 1 ≤ R.v := R.hv_pos
    have hk_ge3 : 3 ≤ k := by omega
    have hu_lt : R.u < k * k - R.v := by
      apply lt_of_sq_lt_sq_nonneg' (by nlinarith)
      have hsol_k : R.u ^ 2 = k ^ 2 + (k ^ 2 + 1) * R.v ^ 2 := by
        have h := R.hsol
        rw [hk1_eq] at h
        linarith
      have hrv_prod : R.v * (R.v + 2) ≤ (k - 2) * k := by
        have h1 : R.v + 2 ≤ k := by omega
        exact mul_le_mul hv_le h1 (by omega) (by omega)
      have hgap : (k * k - R.v) ^ 2 - R.u ^ 2 =
          k ^ 2 * (k ^ 2 - 1 - R.v * (R.v + 2)) := by
        rw [hsol_k]
        ring
      have hinner : 0 < k ^ 2 - 1 - R.v * (R.v + 2) := by
        nlinarith [hrv_prod, hk_ge3]
      have hk2_pos : 0 < k ^ 2 := by positivity
      have hprod_pos : 0 < k ^ 2 * (k ^ 2 - 1 - R.v * (R.v + 2)) :=
        mul_pos hk2_pos hinner
      linarith
    rw [hk1_eq]
    linarith
  · have hs_ge2 : 2 ≤ R.s := by omega
    have hk1_ge2 : 2 ≤ R.k₁ := R.hk₁_ge
    have hk_ge_2k1 : 2 * R.k₁ ≤ k := by
      calc 2 * R.k₁ ≤ R.s * R.k₁ := mul_le_mul_of_nonneg_right hs_ge2 (by omega)
        _ = k := R.hk_eq.symm
    have hv_le : R.v ≤ R.k₁ - 1 := by
      have hlt := R.hv_lt
      omega
    have hv_nn : 0 ≤ R.v := le_of_lt R.hv_pos
    have hv2_le : R.v ^ 2 ≤ (R.k₁ - 1) ^ 2 := by
      nlinarith only [hv_le, hv_nn]
    have hu2_le : R.u ^ 2 ≤ R.k₁ ^ 2 + (k ^ 2 + 1) * (R.k₁ - 1) ^ 2 := by
      have hsol := R.hsol
      have hm : (k ^ 2 + 1) * R.v ^ 2 ≤ (k ^ 2 + 1) * (R.k₁ - 1) ^ 2 :=
        mul_le_mul_of_nonneg_left hv2_le (by positivity)
      linarith only [hsol, hm]
    have hu_lt : R.u < k * R.k₁ - R.k₁ + 1 := by
      have hnn_rhs : 0 ≤ k * R.k₁ - R.k₁ + 1 := by
        have h1 : 1 * R.k₁ ≤ k * R.k₁ := mul_le_mul_of_nonneg_right (by omega) (by omega)
        linarith only [h1]
      apply lt_of_sq_lt_sq_nonneg' hnn_rhs
      have hgap : (k * R.k₁ - R.k₁ + 1) ^ 2 - (R.k₁ ^ 2 + (k ^ 2 + 1) * (R.k₁ - 1) ^ 2) =
          (k - R.k₁) * ((2 * R.k₁ - 1) * k + R.k₁) := by
        ring
      have hkm : 0 < k - R.k₁ := by omega
      have hkp : 0 < (2 * R.k₁ - 1) * k + R.k₁ := by
        have h2r : 0 < 2 * R.k₁ - 1 := by omega
        have hk_p : 0 < k := by omega
        have hr_p : 0 < R.k₁ := by omega
        positivity
      have hpos : 0 < (k - R.k₁) * ((2 * R.k₁ - 1) * k + R.k₁) := mul_pos hkm hkp
      linarith only [hu2_le, hgap, hpos]
    linarith only [hv_le, hu_lt]

/-- Any positive solution `V > 0` to the positive unit Pell equation `U^2 - (k^2 + 1) * V^2 = 1`
satisfies `2 * k ≤ V`. -/
theorem pell_pos_one_ge_two_mul {k U V : ℤ} (hk : 1 ≤ k) (hV : 0 < V)
    (hpell : U ^ 2 - (k ^ 2 + 1) * V ^ 2 = 1) :
    2 * k ≤ V := by
  have hUa_sq : |U| ^ 2 - (k ^ 2 + 1) * V ^ 2 = 1 := by
    rw [sq_abs]
    exact hpell
  have hUa_gt : k * V < |U| := by
    apply lt_of_sq_lt_sq_nonneg' (abs_nonneg U)
    have hid : |U| ^ 2 - (k * V) ^ 2 = 1 + V ^ 2 := by linear_combination hUa_sq
    have hpos : 0 < 1 + V ^ 2 := by positivity
    linarith
  have hUa_ge : k * V + 1 ≤ |U| := by omega
  have hsq : (k * V + 1) ^ 2 ≤ |U| ^ 2 := by
    have hnn : 0 ≤ k * V + 1 := by nlinarith
    nlinarith
  nlinarith

/-- Below `Y < 2 * k`, the unique positive solution `(X, Y)` to the negative unit Pell equation
`X^2 - (k^2 + 1) * Y^2 = -1` (`k ≥ 2`) is the fundamental unit `(k, 1)`. -/
theorem pell_neg_one_unique_small {k X Y : ℤ} (hk : 2 ≤ k) (hX : 0 < X)
    (hY : 0 < Y) (hY_lt : Y < 2 * k)
    (hpell : X ^ 2 - (k ^ 2 + 1) * Y ^ 2 = -1) :
    X = k ∧ Y = 1 := by
  rcases eq_or_lt_of_le (show 1 ≤ Y by omega) with hY1 | hY_gt1
  · subst hY1
    have hX2 : X ^ 2 = k ^ 2 := by linarith
    have hX_eq : X = k := by
      have hfac : (X - k) * (X + k) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h1 | h2 <;> omega
    exact ⟨hX_eq, rfl⟩
  · exfalso
    have hY_ge2 : 2 ≤ Y := by omega
    have hX_gt : k * Y < X := by
      apply lt_of_sq_lt_sq_nonneg' (le_of_lt hX)
      have hid : X ^ 2 - (k * Y) ^ 2 = Y ^ 2 - 1 := by linear_combination hpell
      have hpos : 0 < Y ^ 2 - 1 := by nlinarith
      linarith
    let V : ℤ := X - k * Y
    let U : ℤ := (k ^ 2 + 1) * Y - k * X
    have hV_pos : 0 < V := by dsimp [V]; omega
    have hUV_pell : U ^ 2 - (k ^ 2 + 1) * V ^ 2 = 1 := by
      dsimp [U, V]
      linear_combination -hpell
    have hV_ge : 2 * k ≤ V := pell_pos_one_ge_two_mul (by omega) hV_pos hUV_pell
    have hprod_id : V * (X + k * Y) = Y ^ 2 - 1 := by
      dsimp [V]
      linear_combination hpell
    have hsum_gt : 4 * k < X + k * Y := by nlinarith only [hk, hY_ge2, hX_gt]
    have hprod_gt : 8 * k ^ 2 < V * (X + k * Y) := by
      nlinarith only [hk, hV_ge, hsum_gt]
    have hY2_lt : Y ^ 2 - 1 < 4 * k ^ 2 := by
      nlinarith only [hY, hY_lt]
    have hk2_nn : 0 ≤ k ^ 2 := sq_nonneg k
    linarith only [hprod_id, hprod_gt, hY2_lt, hk2_nn]

/-- **Full-Period `E`-Shift Exclusion**:
If `D > 0` divides both `R.u + ε * R.v` and `ε * R.u + (k^2 + 1) * R.v` (`ε ∈ {1, -1}`), then
`2 * k * D^2 ≤ k^2 * R.k₁^2`. -/
theorem e_shift_exclusion {k D x y : ℤ} (hk : 2 ≤ k)
    (hexc : IsExceptionalDujellaSolution k x y)
    (R : ReducedDujellaSolution k x y)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hD_pos : 0 < D)
    (hD_Y : D ∣ (R.u + ε * R.v))
    (hD_X : D ∣ (ε * R.u + (k ^ 2 + 1) * R.v))
    (hbound : k ^ 2 * R.k₁ ^ 2 < 2 * k * D ^ 2) :
    False := by
  have hu_gt_kv : k * R.v < R.u := by
    apply lt_of_sq_lt_sq_nonneg' (le_of_lt R.hu_pos)
    have hid : R.u ^ 2 - (k * R.v) ^ 2 = R.k₁ ^ 2 + R.v ^ 2 := by linear_combination R.hsol
    have hk1_pos : 0 < R.k₁ := by linarith [R.hk₁_ge]
    have hpos : 0 < R.k₁ ^ 2 + R.v ^ 2 := by positivity
    linarith only [hid, hpos]
  have hrv_pos : 0 < R.v := R.hv_pos
  have hu_gt_v : R.v < R.u := by nlinarith only [hk, hu_gt_kv, hrv_pos]
  let X : ℤ := ε * R.u + (k ^ 2 + 1) * R.v
  let Y : ℤ := R.u + ε * R.v
  have hY_pos : 0 < Y := by
    dsimp [Y]
    rcases hε with rfl | rfl <;> linarith only [hu_gt_v, hrv_pos]
  have hY_le_sum : Y ≤ R.u + R.v := by
    dsimp [Y]
    rcases hε with rfl | rfl <;> linarith only [hrv_pos]
  have hY_lt : Y < k * R.k₁ := lt_of_le_of_lt hY_le_sum (uv_add_lt_mul_level hk hexc R)
  have hgcd := div_gcd_coprime (x := X) (y := Y) (Or.inr (ne_of_gt hY_pos))
  dsimp only at hgcd
  have hD_dvd_gcd : D ∣ (Int.gcd X Y : ℤ) := Int.dvd_coe_gcd hD_X hD_Y
  generalize hG_def : (Int.gcd X Y : ℤ) = G at hgcd hD_dvd_gcd
  clear hG_def
  rcases hgcd with ⟨hG_X, hG_Y, hG_pos, hcop₀⟩
  generalize hX₀_def : X / G = X₀ at hcop₀
  generalize hY₀_def : Y / G = Y₀ at hcop₀
  have hX_eq : X = X₀ * G := by rw [← hX₀_def]; exact (Int.ediv_mul_cancel hG_X).symm
  have hY_eq : Y = Y₀ * G := by rw [← hY₀_def]; exact (Int.ediv_mul_cancel hG_Y).symm
  clear hX₀_def hY₀_def
  have hD_le_G : D ≤ G := Int.le_of_dvd hG_pos hD_dvd_gcd
  have hD2_le_G2 : D ^ 2 ≤ G ^ 2 := by nlinarith only [hD_pos, hD_le_G]
  have hG_le_Y : G ≤ Y := Int.le_of_dvd hY_pos hG_Y
  have hG_lt : G < k * R.k₁ := lt_of_le_of_lt hG_le_Y hY_lt
  have hG2_lt : G ^ 2 < k ^ 2 * R.k₁ ^ 2 := by
    have hnn : 0 ≤ G := le_of_lt hG_pos
    have hsq : G ^ 2 < (k * R.k₁) ^ 2 := by nlinarith only [hnn, hG_lt]
    have he : (k * R.k₁) ^ 2 = k ^ 2 * R.k₁ ^ 2 := by ring
    linarith only [hsq, he]
  have hXY_norm : X ^ 2 - (k ^ 2 + 1) * Y ^ 2 = -(k ^ 2 * R.k₁ ^ 2) := by
    dsimp [X, Y]
    rcases hε with rfl | rfl <;> linear_combination -(k ^ 2) * R.hsol
  let N : ℤ := X₀ ^ 2 - (k ^ 2 + 1) * Y₀ ^ 2
  have hG2_N : G ^ 2 * (-N) = k ^ 2 * R.k₁ ^ 2 := by
    dsimp [N]
    have h1 : X ^ 2 - (k ^ 2 + 1) * Y ^ 2 = G ^ 2 * (X₀ ^ 2 - (k ^ 2 + 1) * Y₀ ^ 2) := by
      rw [hX_eq, hY_eq]
      ring
    linarith only [hXY_norm, h1]
  have hnegN_pos : 0 < -N := by
    have hrhs_pos : 0 < k ^ 2 * R.k₁ ^ 2 := by
      have hk1_pos : 0 < R.k₁ := by linarith [R.hk₁_ge]
      positivity
    rw [← hG2_N] at hrhs_pos
    by_contra hle
    have : G ^ 2 * (-N) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)
    linarith only [hrhs_pos, this]
  have habsN : |N| = -N := by
    rw [abs_of_neg (by omega)]
  have hN_gt1 : 1 < |N| := by
    rw [habsN]
    by_contra hle1
    have h1 : -N = 1 := by omega
    rw [h1, mul_one] at hG2_N
    linarith only [hG2_lt, hG2_N]
  have hN_lt2k : |N| < 2 * k := by
    rw [habsN]
    by_contra hge
    have hge' : 2 * k ≤ -N := by omega
    have h1 : 2 * k * D ^ 2 ≤ 2 * k * G ^ 2 :=
      mul_le_mul_of_nonneg_left hD2_le_G2 (by omega)
    have h2 : 2 * k * G ^ 2 ≤ (-N) * G ^ 2 :=
      mul_le_mul_of_nonneg_right hge' (by positivity)
    have h3 : (-N) * G ^ 2 = G ^ 2 * (-N) := by ring
    linarith only [hbound, h1, h2, h3, hG2_N]
  exact no_coprime_pell_of_abs_lt_two_mul Y₀.natAbs (by omega) rfl hcop₀ rfl hN_gt1 hN_lt2k

/-- **Half-Period `H`-Shift Exclusion**:
For any non-double-square reduced solution (`2 * k < R.k₁^2`) and `ε ∈ {1, -1}`, no integer
`D > R.k₁` can divide both `(R.u - ε * R.v) + k * R.v` and
`(k - ε) * (R.u - ε * R.v) + k * (k + ε) * R.v`. -/
theorem h_shift_exclusion {k D x y : ℤ} (hk : 2 ≤ k)
    (R : ReducedDujellaSolution k x y)
    (hgt_2k : 2 * k < R.k₁ ^ 2)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hD_Y : D ∣ ((R.u - ε * R.v) + k * R.v))
    (hD_X : D ∣ ((k - ε) * (R.u - ε * R.v) + k * (k + ε) * R.v))
    (hbound : R.k₁ < D) :
    False := by
  have hk1_ge2 : 2 ≤ R.k₁ := R.hk₁_ge
  let X : ℤ := (k - ε) * R.u + (k ^ 2 + 1) * R.v
  let Y : ℤ := R.u + (k - ε) * R.v
  have hX_alt : X = (k - ε) * (R.u - ε * R.v) + k * (k + ε) * R.v := by
    dsimp [X]
    rcases hε with rfl | rfl <;> ring
  have hY_alt : Y = (R.u - ε * R.v) + k * R.v := by
    dsimp [Y]
    ring
  have hkm_pos : 0 < k - ε := by rcases hε with rfl | rfl <;> omega
  have hX_pos : 0 < X := by
    dsimp [X]
    have h1 : 0 < (k - ε) * R.u := mul_pos hkm_pos R.hu_pos
    have h2 : 0 < (k ^ 2 + 1) * R.v := mul_pos (by positivity) R.hv_pos
    linarith only [h1, h2]
  have hY_pos : 0 < Y := by
    dsimp [Y]
    have h1 : 0 < (k - ε) * R.v := mul_pos hkm_pos R.hv_pos
    have h2 : 0 < R.u := R.hu_pos
    linarith only [h1, h2]
  have hgcd := div_gcd_coprime (x := X) (y := Y) (Or.inr (ne_of_gt hY_pos))
  dsimp only at hgcd
  have hD_dvd_gcd : D ∣ (Int.gcd X Y : ℤ) :=
    Int.dvd_coe_gcd (hX_alt ▸ hD_X) (hY_alt ▸ hD_Y)
  generalize hG_def : (Int.gcd X Y : ℤ) = G at hgcd hD_dvd_gcd
  clear hG_def
  rcases hgcd with ⟨hG_X, hG_Y, hG_pos, hcop₀⟩
  generalize hX₀_def : X / G = X₀ at hcop₀
  generalize hY₀_def : Y / G = Y₀ at hcop₀
  have hX_eq : X = X₀ * G := by rw [← hX₀_def]; exact (Int.ediv_mul_cancel hG_X).symm
  have hY_eq : Y = Y₀ * G := by rw [← hY₀_def]; exact (Int.ediv_mul_cancel hG_Y).symm
  clear hX₀_def hY₀_def
  have hX₀_pos : 0 < X₀ := by
    by_contra hle
    have : X₀ * G ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hle) (le_of_lt hG_pos)
    linarith only [hX_pos, hX_eq, this]
  have hY₀_pos : 0 < Y₀ := by
    by_contra hle
    have : Y₀ * G ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hle) (le_of_lt hG_pos)
    linarith only [hY_pos, hY_eq, this]
  have hD_le_G : D ≤ G := Int.le_of_dvd hG_pos hD_dvd_gcd
  have hk1_lt_G : R.k₁ < G := lt_of_lt_of_le hbound hD_le_G
  have hk1_sq_lt_G2 : R.k₁ ^ 2 < G ^ 2 := by nlinarith only [hk1_ge2, hk1_lt_G]
  have hXY_norm : X ^ 2 - (k ^ 2 + 1) * Y ^ 2 = (-2 * ε * k) * R.k₁ ^ 2 := by
    dsimp [X, Y]
    rcases hε with rfl | rfl
    · linear_combination (-2 * k) * R.hsol
    · linear_combination (2 * k) * R.hsol
  let N : ℤ := X₀ ^ 2 - (k ^ 2 + 1) * Y₀ ^ 2
  have hG2_N : G ^ 2 * N = (-2 * ε * k) * R.k₁ ^ 2 := by
    dsimp [N]
    have h1 : X ^ 2 - (k ^ 2 + 1) * Y ^ 2 = G ^ 2 * (X₀ ^ 2 - (k ^ 2 + 1) * Y₀ ^ 2) := by
      rw [hX_eq, hY_eq]
      ring
    linarith only [hXY_norm, h1]
  have habs_G2_N : G ^ 2 * |N| = 2 * k * R.k₁ ^ 2 := by
    have h1 : |G ^ 2 * N| = |(-2 * ε * k) * R.k₁ ^ 2| := congrArg abs hG2_N
    rw [abs_mul, abs_of_pos (by positivity : 0 < G ^ 2)] at h1
    have hk12_pos : 0 < R.k₁ ^ 2 := by positivity
    have hrhs : |(-2 * ε * k) * R.k₁ ^ 2| = 2 * k * R.k₁ ^ 2 := by
      rcases hε with rfl | rfl
      · have hneg : (-2 * 1 * k) * R.k₁ ^ 2 < 0 := by nlinarith only [hk, hk12_pos]
        rw [abs_of_neg hneg]
        ring
      · have hpos : 0 < (-2 * -1 * k) * R.k₁ ^ 2 := by nlinarith only [hk, hk12_pos]
        rw [abs_of_pos hpos]
        ring
    linarith only [h1, hrhs]
  have habsN_pos : 0 < |N| := by
    have hrhs : 0 < 2 * k * R.k₁ ^ 2 := by positivity
    rw [← habs_G2_N] at hrhs
    by_contra hle
    have : G ^ 2 * |N| ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)
    linarith only [hrhs, this]
  have hN_lt2k : |N| < 2 * k := by
    by_contra hge
    have hge' : 2 * k ≤ |N| := by omega
    have h1 : G ^ 2 * (2 * k) ≤ G ^ 2 * |N| :=
      mul_le_mul_of_nonneg_left hge' (by positivity)
    have h2 : R.k₁ ^ 2 * (2 * k) < G ^ 2 * (2 * k) :=
      mul_lt_mul_of_pos_right hk1_sq_lt_G2 (by omega)
    have h3 : R.k₁ ^ 2 * (2 * k) = 2 * k * R.k₁ ^ 2 := by ring
    linarith only [habs_G2_N, h1, h2, h3]
  rcases eq_or_lt_of_le (show 1 ≤ |N| by omega) with habs1 | hN_gt1
  · have hG2_eq : G ^ 2 = 2 * k * R.k₁ ^ 2 := by
      rw [← habs1, mul_one] at habs_G2_N
      exact habs_G2_N
    have hG_ge_2k1 : 2 * R.k₁ ≤ G := by
      have h4 : (2 * R.k₁) ^ 2 ≤ G ^ 2 := by
        have h1 : 4 * R.k₁ ^ 2 ≤ 2 * k * R.k₁ ^ 2 :=
          mul_le_mul_of_nonneg_right (by omega) (by positivity)
        have he : (2 * R.k₁) ^ 2 = 4 * R.k₁ ^ 2 := by ring
        linarith only [h1, he, hG2_eq]
      by_contra hlt
      have : G ^ 2 < (2 * R.k₁) ^ 2 := by nlinarith only [hG_pos, hk1_ge2, hlt]
      linarith only [h4, this]
    have hu_lt_lin : R.u < R.k₁ + (k + 1) * R.v := by
      have hrv_pos : 0 < R.v := R.hv_pos
      apply lt_of_sq_lt_sq_nonneg' (by positivity)
      have hgap : (R.k₁ + (k + 1) * R.v) ^ 2 - R.u ^ 2 =
          2 * (k + 1) * R.k₁ * R.v + 2 * k * R.v ^ 2 := by
        linear_combination -R.hsol
      have hpos : 0 < 2 * (k + 1) * R.k₁ * R.v + 2 * k * R.v ^ 2 := by positivity
      linarith only [hgap, hpos]
    have hY_lt_2kG : Y < (2 * k) * G := by
      have hrv_pos : 0 < R.v := R.hv_pos
      have hY_le : Y ≤ R.u + (k + 1) * R.v := by
        dsimp [Y]
        rcases hε with rfl | rfl <;> linarith only [hrv_pos]
      have hv_le : R.v ≤ R.k₁ - 1 := by linarith [R.hv_lt]
      have hm1 : 2 * (k + 1) * R.v ≤ 2 * (k + 1) * (R.k₁ - 1) :=
        mul_le_mul_of_nonneg_left hv_le (by omega)
      have he1 : R.k₁ + 2 * (k + 1) * (R.k₁ - 1) = (2 * k + 3) * R.k₁ - 2 * k - 2 := by ring
      have hY_lt1 : Y < (2 * k + 3) * R.k₁ := by
        linarith only [hY_le, hu_lt_lin, hm1, he1, hk]
      have h2k3 : (2 * k + 3) * R.k₁ < 4 * k * R.k₁ :=
        mul_lt_mul_of_pos_right (by omega) (by omega)
      have h4k : 4 * k * R.k₁ ≤ (2 * k) * G := by
        have h1 := mul_le_mul_of_nonneg_left hG_ge_2k1 (show 0 ≤ 2 * k by omega)
        have he2 : (2 * k) * (2 * R.k₁) = 4 * k * R.k₁ := by ring
        linarith only [h1, he2]
      linarith only [hY_lt1, h2k3, h4k]
    have hY₀_lt_2k : Y₀ < 2 * k := by
      by_contra hge
      have h1 : (2 * k) * G ≤ Y₀ * G :=
        mul_le_mul_of_nonneg_right (by omega) (le_of_lt hG_pos)
      linarith only [hY_eq, hY_lt_2kG, h1]
    have hN_cases : N = 1 ∨ N = -1 := by
      rcases le_or_gt 0 N with hnn | hneg
      · rw [abs_of_nonneg hnn] at habs1
        exact Or.inl habs1.symm
      · rw [abs_of_neg hneg] at habs1
        exact Or.inr (by omega)
    rcases hN_cases with hN1 | hNm1
    · have hge := pell_pos_one_ge_two_mul (by omega) hY₀_pos hN1
      omega
    · rcases pell_neg_one_unique_small hk hX₀_pos hY₀_pos hY₀_lt_2k hNm1 with ⟨hX₀_k, hY₀_1⟩
      have hε_eq1 : ε = 1 := by
        rcases hε with rfl | rfl
        · rfl
        · exfalso
          rw [hNm1] at hG2_N
          have hpos1 : 0 < G ^ 2 := by positivity
          have hpos2 : 0 < 2 * k * R.k₁ ^ 2 := by positivity
          have he3 : G ^ 2 * -1 = -(G ^ 2) := by ring
          have he4 : (-2 * -1 * k) * R.k₁ ^ 2 = 2 * k * R.k₁ ^ 2 := by ring
          linarith only [hG2_N, hpos1, hpos2, he3, he4]
      have hXY_rel : X = k * Y := by
        rw [hX_eq, hY_eq, hX₀_k, hY₀_1, one_mul]
      have hu_eq_kv : R.u = (k + 1) * R.v := by
        dsimp [X, Y] at hXY_rel
        rw [hε_eq1] at hXY_rel
        linarith only [hXY_rel]
      have hv_dvd_1 : R.v ∣ (1 : ℤ) := by
        rcases R.hcop_uv with ⟨ca, cb, hcab⟩
        refine ⟨ca * (k + 1) + cb, ?_⟩
        calc (1 : ℤ) = ca * R.u + cb * R.v := hcab.symm
          _ = R.v * (ca * (k + 1) + cb) := by rw [hu_eq_kv]; ring
      have hv1 : R.v = 1 := by
        have hle : R.v ≤ 1 := Int.le_of_dvd (by norm_num) hv_dvd_1
        have hge : 1 ≤ R.v := R.hv_pos
        omega
      have hu_k1 : R.u = k + 1 := by rw [hu_eq_kv, hv1, mul_one]
      have hk1_2k : R.k₁ ^ 2 = 2 * k := by
        have h := R.hsol
        rw [hu_k1, hv1] at h
        linarith only [h]
      linarith only [hgt_2k, hk1_2k]
  · exact no_coprime_pell_of_abs_lt_two_mul Y₀.natAbs (by omega) rfl hcop₀ rfl hN_gt1 hN_lt2k

/-! ## Universal Large-Prime-Factor Unicity Across Arbitrary `ω(k)` -/

/-- **Universal Large-Prime-Factor Exceptional-Solution Exclusion**:
Let `P₀ ≥ 1` be any positive integer (with arbitrarily many prime factors) and `q` an odd prime
coprime to `P₀` satisfying `P₀^3 < 2 * q`. Then `k = P₀ * q` admits NO exceptional solutions in
Dujella's strip `0 < y < k - 1`. -/
theorem no_exceptional_of_large_odd_prime_factor {P₀ : ℤ} {q : ℕ}
    (hP₀ : 1 ≤ P₀) (hq : Nat.Prime q) (hq_odd : q ≠ 2)
    (hcop : IsCoprime P₀ (q : ℤ)) (hdom : P₀ ^ 3 < 2 * (q : ℤ))
    (x y : ℤ) :
    ¬ IsExceptionalDujellaSolution (P₀ * (q : ℤ)) x y := by
  intro hexc
  let k : ℤ := P₀ * (q : ℤ)
  have hq_ge3 : 3 ≤ (q : ℤ) := by
    have := hq.two_le
    omega
  have hk_ge3 : 3 ≤ k := by
    dsimp [k]
    nlinarith only [hP₀, hq_ge3]
  generalize hR_def : canonicalReducedSolution hexc = R
  clear hR_def
  have h2le := two_mul_le_sq_reduced_level (by omega) R
  have hgt_2k : 2 * k < R.k₁ ^ 2 := by
    rcases eq_or_lt_of_le h2le.1 with heq_2k | hlt
    · exfalso
      have hk_2s2 : P₀ * (q : ℤ) = 2 * R.s ^ 2 := (h2le.2 heq_2k.symm).2.2.1
      have hcop_q2 : IsCoprime (q : ℤ) (2 : ℤ) := by
        simpa using isCoprime_pow_of_distinct_natPrime hq Nat.prime_two hq_odd 1 1
      have hq_2s2 : (q : ℤ) ∣ 2 * R.s ^ 2 := ⟨P₀, by linarith only [hk_2s2]⟩
      have hq_s2 : (q : ℤ) ∣ R.s ^ 2 := dvd_of_isCoprime_dvd_mul hcop_q2 hq_2s2
      have hq_s : (q : ℤ) ∣ R.s := by
        rw [sq] at hq_s2
        rcases natPrime_dvd_mul hq hq_s2 with h1 | h2 <;> exact ‹_›
      rcases hq_s with ⟨s₀, hs₀⟩
      have hq_P₀ : (q : ℤ) ∣ P₀ := by
        refine ⟨2 * s₀ ^ 2, ?_⟩
        apply mul_right_cancel₀ (by omega : (q : ℤ) ≠ 0)
        calc
          P₀ * (q : ℤ) = 2 * R.s ^ 2 := hk_2s2
          _ = 2 * ((q : ℤ) * s₀) ^ 2 := by rw [hs₀]
          _ = ((q : ℤ) * (2 * s₀ ^ 2)) * (q : ℤ) := by ring
      exact not_dvd_of_isCoprime_of_ge_two (by omega) hcop.symm hq_P₀
    · exact hlt
  rcases pos_dvd_mul_coprime (a := P₀) (b := (q : ℤ)) (d := R.k₁)
    (by omega) (by omega) hcop (by linarith [R.hk₁_ge]) ⟨R.s, by linear_combination R.hk_eq⟩
    with ⟨d₁, d₂, hd₁_pos, hd₂_pos, hd₁_dvd, hd₂_dvd, hk1_eq⟩
  have hd₁_le : d₁ ≤ P₀ := Int.le_of_dvd (by omega) hd₁_dvd
  rcases pos_dvd_natPrime_pow hq 1 hd₂_pos (by simpa using hd₂_dvd) with ⟨h, hh_le, hd₂_eq⟩
  have hh_cases : h = 0 ∨ h = 1 := by omega
  rcases hh_cases with rfl | rfl
  · rw [pow_zero] at hd₂_eq
    have hk1_le : R.k₁ ≤ P₀ := by rw [hk1_eq, hd₂_eq, mul_one]; exact hd₁_le
    have hk1_pos : 0 < R.k₁ := by linarith [R.hk₁_ge]
    have hk1_sq_le : R.k₁ ^ 2 ≤ P₀ ^ 2 := by nlinarith only [hk1_pos, hk1_le]
    have hP2_le_P3 : P₀ ^ 2 ≤ P₀ ^ 3 := by nlinarith only [hP₀]
    have h2q_le_2k : 2 * (q : ℤ) ≤ 2 * k := by
      dsimp [k]
      nlinarith only [hP₀, hq_ge3]
    linarith only [hgt_2k, hk1_sq_le, hP2_le_P3, hdom, h2q_le_2k]
  · rw [pow_one] at hd₂_eq
    have hk1_dq : R.k₁ = d₁ * (q : ℤ) := by rw [hk1_eq, hd₂_eq]
    have hq_k1 : (q : ℤ) ∣ R.k₁ := ⟨d₁, by linarith only [hk1_dq]⟩
    have hcop_uq : IsCoprime R.u (q : ℤ) := isCoprime_of_dvd_right R.hcop_uk hq_k1
    have hdvd_diff : ((q : ℤ) ^ 1) ^ 2 ∣ (R.u ^ 2 - R.v ^ 2) := by
      refine ⟨d₁ ^ 2 * (1 + R.s ^ 2 * R.v ^ 2), ?_⟩
      have h1 : R.u ^ 2 - R.v ^ 2 = R.k₁ ^ 2 + (R.s * R.k₁) ^ 2 * R.v ^ 2 := by
        linear_combination R.hsol + ((k + R.s * R.k₁) * R.v ^ 2) * R.hk_eq
      rw [h1, hk1_dq]
      ring
    have hsign : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ (q : ℤ) ^ 2 ∣ (R.u + ε * R.v) := by
      rcases odd_prime_pow_sign_split hq hq_odd 1 hcop_uq hdvd_diff with hsub | hadd
      · exact ⟨-1, Or.inr rfl, by simpa [pow_one, sub_eq_add_neg] using hsub⟩
      · exact ⟨1, Or.inl rfl, by simpa [pow_one] using hadd⟩
    rcases hsign with ⟨ε, hε, hq2_Y⟩
    have hq2_X : (q : ℤ) ^ 2 ∣ (ε * R.u + (k ^ 2 + 1) * R.v) := by
      rcases hq2_Y with ⟨qY, hqY⟩
      refine ⟨ε * qY + P₀ ^ 2 * R.v, ?_⟩
      have hid : ε * R.u + (k ^ 2 + 1) * R.v = ε * (R.u + ε * R.v) + k ^ 2 * R.v := by
        rcases hε with rfl | rfl <;> ring
      rw [hid, hqY]
      dsimp [k]
      ring
    have hbound : k ^ 2 * R.k₁ ^ 2 < 2 * k * ((q : ℤ) ^ 2) ^ 2 := by
      have hd₁2_le : d₁ ^ 2 ≤ P₀ ^ 2 := by nlinarith only [hd₁_pos, hd₁_le]
      have h1 : k ^ 2 * R.k₁ ^ 2 = (P₀ ^ 2 * d₁ ^ 2) * (q : ℤ) ^ 4 := by
        dsimp [k]
        rw [hk1_dq]
        ring
      have h2 : P₀ ^ 2 * d₁ ^ 2 ≤ P₀ ^ 4 := by
        have hp2 : 0 ≤ P₀ ^ 2 := sq_nonneg P₀
        have hm := mul_le_mul_of_nonneg_left hd₁2_le hp2
        linarith [show P₀ ^ 2 * P₀ ^ 2 = P₀ ^ 4 by ring]
      have h3 : P₀ ^ 4 < 2 * P₀ * (q : ℤ) := by
        have hm := mul_lt_mul_of_pos_left hdom (show 0 < P₀ by omega)
        linarith [show P₀ * P₀ ^ 3 = P₀ ^ 4 by ring, show P₀ * (2 * (q : ℤ)) = 2 * P₀ * (q : ℤ) by ring]
      have h4 : (P₀ ^ 2 * d₁ ^ 2) * (q : ℤ) ^ 4 < (2 * P₀ * (q : ℤ)) * (q : ℤ) ^ 4 :=
        mul_lt_mul_of_pos_right (lt_of_le_of_lt h2 h3) (by positivity)
      have h5 : 2 * k * ((q : ℤ) ^ 2) ^ 2 = (2 * P₀ * (q : ℤ)) * (q : ℤ) ^ 4 := by
        dsimp [k]
        ring
      linarith only [h1, h4, h5]
    exact e_shift_exclusion (by omega) hexc R hε (by positivity) hq2_Y hq2_X hbound

/-- **Universal Large-Prime-Factor Dujella Unicity Across Arbitrary `ω(k)`**:
For every positive integer `P₀ ≥ 1` and odd prime `q` coprime to `P₀` with `P₀^3 < 2 * q`,
`DujellaUnicityHolds (P₀ * q)` holds unconditionally. -/
theorem dujella_unicity_of_large_odd_prime_factor {P₀ : ℤ} {q : ℕ}
    (hP₀ : 1 ≤ P₀) (hq : Nat.Prime q) (hq_odd : q ≠ 2)
    (hcop : IsCoprime P₀ (q : ℤ)) (hdom : P₀ ^ 3 < 2 * (q : ℤ)) :
    DujellaUnicityHolds (P₀ * (q : ℤ)) := by
  intro x₁ y₁ _x₂ _y₂ hexc₁ _hexc₂
  exact False.elim (no_exceptional_of_large_odd_prime_factor hP₀ hq hq_odd hcop hdom x₁ y₁ hexc₁)

/-- **Baker-Free Non-Existence of `D(-1)`-Quadruples `{1, b, c, (P₀ * q)^2 + 1}`**
for arbitrary `P₀ ≥ 1` and odd prime `q` coprime to `P₀` with `P₀^3 < 2 * q`. -/
theorem no_d_minus_one_quadruple_of_large_odd_prime_factor {P₀ : ℤ} {q : ℕ}
    (hP₀ : 1 ≤ P₀) (hq : Nat.Prime q) (hq_odd : q ≠ 2)
    (hcop : IsCoprime P₀ (q : ℤ)) (hdom : P₀ ^ 3 < 2 * (q : ℤ)) (b c : ℤ) :
    ¬ IsDMinusOneQuadruple 1 b c ((P₀ * (q : ℤ)) ^ 2 + 1) := by
  have hq3 : 3 ≤ (q : ℤ) := by have := hq.two_le; omega
  exact no_d_minus_one_quadruple_of_dujella_unicity (by nlinarith only [hP₀, hq3])
    (dujella_unicity_of_large_odd_prime_factor hP₀ hq hq_odd hcop hdom) b c

/-! ## General Even Dominant Prime-Power Unicity (Including All Double-Squares `k = 2 * s^2`) -/

/-- **Exact Solution Classification for Even Parameters `k = 2^a * P₀ * q^n` Under Prime-Power
Dominance**:
Let `a, n ≥ 1`, let `P₀ ≥ 1` be an odd integer, and let `q` be an odd prime coprime to `P₀`.
Assume `2^(3 * (a - 1)) * P₀^3 < q^n` and `(2 ≤ n → 2^(a - 1) * P₀ < q)`.
Then EVERY exceptional solution `(x, y)` of `x^2 - (k^2 + 1) * y^2 = k^2` in `0 < y < k - 1` at
`k = 2^a * P₀ * q^n` is the double-square solution `k = 2 * y^2 ∧ x = y * (k + 1)` (in particular,
no exceptional solution exists whenever `k ≠ 2 * s^2`, and `(s * (k + 1), s)` is the unique
exceptional solution whenever `k = 2 * s^2`). -/
theorem even_dominant_prime_pow_unique_form {a n : ℕ} {P₀ : ℤ} {q : ℕ}
    (ha : 1 ≤ a) (hn : 1 ≤ n) (hP₀ : 1 ≤ P₀)
    (hP₀_odd : IsCoprime P₀ (2 : ℤ))
    (hq : Nat.Prime q) (hq_odd : q ≠ 2)
    (hcop_Pq : IsCoprime P₀ (q : ℤ))
    (hdom_pow : (2 : ℤ) ^ (3 * (a - 1)) * P₀ ^ 3 < (q : ℤ) ^ n)
    (hdom_base : 2 ≤ n → (2 : ℤ) ^ (a - 1) * P₀ < (q : ℤ))
    {x y : ℤ}
    (hexc : IsExceptionalDujellaSolution ((2 : ℤ) ^ a * P₀ * (q : ℤ) ^ n) x y) :
    let k : ℤ := (2 : ℤ) ^ a * P₀ * (q : ℤ) ^ n
    k = 2 * y ^ 2 ∧ x = y * (k + 1) := by
  let k : ℤ := (2 : ℤ) ^ a * P₀ * (q : ℤ) ^ n
  change k = 2 * y ^ 2 ∧ x = y * (k + 1)
  have h2a_eq : (2 : ℤ) ^ a = 2 * (2 : ℤ) ^ (a - 1) := by
    rcases Nat.exists_eq_add_of_le ha with ⟨a', rfl⟩
    have hsub : 1 + a' - 1 = a' := by omega
    rw [hsub, pow_add, pow_one]
  let K : ℤ := (2 : ℤ) ^ (a - 1) * P₀
  have hK_pos : 1 ≤ K := by
    dsimp [K]
    have h1 : 1 ≤ (2 : ℤ) ^ (a - 1) := one_le_pow₀ (by norm_num)
    nlinarith only [h1, hP₀]
  have hk_2K : k = 2 * K * (q : ℤ) ^ n := by
    dsimp [k, K]
    rw [h2a_eq]
    ring
  have hdom_K3 : K ^ 3 < (q : ℤ) ^ n := by
    have hK3_eq : K ^ 3 = (2 : ℤ) ^ (3 * (a - 1)) * P₀ ^ 3 := by
      dsimp [K]
      rw [mul_pow, ← pow_mul, Nat.mul_comm (a - 1) 3]
    linarith only [hdom_pow, hK3_eq]
  have hqn_ge3 : 3 ≤ (q : ℤ) ^ n := by
    rcases Nat.exists_eq_add_of_le hn with ⟨n', rfl⟩
    rw [pow_add, pow_one]
    have hq3 : 3 ≤ (q : ℤ) := by have := hq.two_le; omega
    have hqn' : 1 ≤ (q : ℤ) ^ n' := one_le_pow₀ (by omega)
    nlinarith only [hq3, hqn']
  have hk_ge6 : 6 ≤ k := by
    have h2K_ge2 : 2 ≤ 2 * K := by omega
    have hm := mul_le_mul h2K_ge2 hqn_ge3 (by norm_num) (by omega)
    linarith only [hk_2K, hm]
  generalize hR_def : canonicalReducedSolution hexc = R
  clear hR_def
  have h2le := two_mul_le_sq_reduced_level (by omega) R
  rcases eq_or_lt_of_le h2le.1 with heq_2k | hgt_2k
  · rcases h2le.2 heq_2k.symm with ⟨hv1, hu_eq, hk_2s2, _⟩
    have hy_s : y = R.s := by have h := R.hy_eq; rw [hv1, mul_one] at h; exact h
    have hx_s : x = y * (k + 1) := by have h := R.hx_eq; rw [hu_eq, ← hy_s] at h; exact h
    have hk_y : k = 2 * y ^ 2 := by have h := hk_2s2; rw [← hy_s] at h; exact h
    exact ⟨hk_y, hx_s⟩
  · exfalso
    have hcop_2q : IsCoprime ((2 : ℤ) ^ a) ((q : ℤ) ^ n) :=
      isCoprime_pow_of_distinct_natPrime Nat.prime_two hq (Ne.symm hq_odd) a n
    have hcop_2P_q : IsCoprime ((2 : ℤ) ^ a * P₀) ((q : ℤ) ^ n) :=
      IsCoprime.mul_left hcop_2q hcop_Pq.pow_right
    have hcop_2_P : IsCoprime ((2 : ℤ) ^ a) P₀ := hP₀_odd.symm.pow_left
    have h2a_pos : 0 < (2 : ℤ) ^ a := by positivity
    have h2aP_pos : 0 < (2 : ℤ) ^ a * P₀ := mul_pos h2a_pos (by omega)
    rcases pos_dvd_mul_coprime (a := (2 : ℤ) ^ a * P₀) (b := (q : ℤ) ^ n) (d := R.k₁)
      h2aP_pos (by omega) hcop_2P_q (by linarith [R.hk₁_ge]) ⟨R.s, by linear_combination R.hk_eq⟩
      with ⟨d12, d3, hd12_pos, hd3_pos, hd12_dvd, hd3_dvd, hk1_eq1⟩
    rcases pos_dvd_mul_coprime (a := (2 : ℤ) ^ a) (b := P₀) (d := d12)
      h2a_pos (by omega) hcop_2_P hd12_pos hd12_dvd
      with ⟨d1, m₀, hd1_pos, hm₀_pos, hd1_dvd, hm₀_dvd, hd12_eq⟩
    rcases pos_dvd_natPrime_pow Nat.prime_two a hd1_pos (by push_cast; exact hd1_dvd)
      with ⟨f, hf_le, hd1_eq0⟩
    have hd1_eq : d1 = (2 : ℤ) ^ f := by push_cast at hd1_eq0; exact hd1_eq0
    rcases pos_dvd_natPrime_pow hq n hd3_pos hd3_dvd with ⟨h, hh_le, hd3_eq⟩
    have hm₀_le : m₀ ≤ P₀ := Int.le_of_dvd (by omega) hm₀_dvd
    have hk1_fac : R.k₁ = (2 : ℤ) ^ f * m₀ * (q : ℤ) ^ h := by
      rw [hk1_eq1, hd12_eq, hd1_eq, hd3_eq]
    have hd12_le_2K : (2 : ℤ) ^ f * m₀ ≤ 2 * K := by
      have h2f_le : (2 : ℤ) ^ f ≤ (2 : ℤ) ^ a := pow_le_pow_right₀ (by norm_num) hf_le
      calc
        (2 : ℤ) ^ f * m₀ ≤ (2 : ℤ) ^ a * P₀ :=
          mul_le_mul h2f_le hm₀_le (le_of_lt hm₀_pos) (by positivity)
        _ = 2 * K := by dsimp [K]; rw [h2a_eq]; ring
    have hmK : m₀ ≤ K := by
      dsimp [K]
      have h1 : 1 ≤ (2 : ℤ) ^ (a - 1) := one_le_pow₀ (by norm_num)
      calc m₀ = 1 * m₀ := (one_mul m₀).symm
        _ ≤ (2 : ℤ) ^ (a - 1) * P₀ := mul_le_mul h1 hm₀_le (le_of_lt hm₀_pos) (by positivity)
    have hK_le_K3 : K ≤ K ^ 3 := by
      have hK2 : 1 ≤ K ^ 2 := by nlinarith only [hK_pos]
      have hm := mul_le_mul_of_nonneg_left hK2 (show 0 ≤ K by omega)
      linarith [show K * 1 = K by ring, show K * K ^ 2 = K ^ 3 by ring]
    have hK_lt_qn : K < (q : ℤ) ^ n := lt_of_le_of_lt hK_le_K3 hdom_K3
    have hK4_lt : K ^ 4 < K * (q : ℤ) ^ n :=
      by simpa [show K * K ^ 3 = K ^ 4 by ring] using
        mul_lt_mul_of_pos_left hdom_K3 (show 0 < K by omega)
    rcases eq_or_lt_of_le (Nat.zero_le h) with hh0 | hh_pos
    · have hk1_le : R.k₁ ≤ 2 * K := by
        rw [hk1_fac, ← hh0, pow_zero, mul_one]
        exact hd12_le_2K
      have hk1_pos : 0 < R.k₁ := by linarith [R.hk₁_ge]
      have hk1_sq_le : R.k₁ ^ 2 ≤ 4 * K ^ 2 := by
        have hsq : R.k₁ ^ 2 ≤ (2 * K) ^ 2 := by nlinarith only [hk1_pos, hk1_le]
        linarith [show (2 * K) ^ 2 = 4 * K ^ 2 by ring]
      have h4K2_lt : 4 * K ^ 2 < 2 * k := by
        have hm := mul_lt_mul_of_pos_left hK_lt_qn (show 0 < 4 * K by omega)
        linarith [hk_2K, show 4 * K * K = 4 * K ^ 2 by ring,
          show 4 * K * (q : ℤ) ^ n = 2 * (2 * K * (q : ℤ) ^ n) by ring]
      linarith only [hgt_2k, hk1_sq_le, h4K2_lt]
    · rcases eq_or_lt_of_le hh_le with hhn | hh_lt_n
      · subst hhn
        have hq_k1 : (q : ℤ) ∣ R.k₁ := by
          rcases Nat.exists_eq_add_of_le hh_pos with ⟨h', rfl⟩
          rw [hk1_fac, pow_add, pow_one]
          exact ⟨(2 : ℤ) ^ f * m₀ * (q : ℤ) ^ h', by ring⟩
        have hcop_uq : IsCoprime R.u (q : ℤ) := isCoprime_of_dvd_right R.hcop_uk hq_k1
        have hdvd_diff : ((q : ℤ) ^ h) ^ 2 ∣ (R.u ^ 2 - R.v ^ 2) := by
          refine ⟨((2 : ℤ) ^ f * m₀) ^ 2 * (1 + R.s ^ 2 * R.v ^ 2), ?_⟩
          have h1 : R.u ^ 2 - R.v ^ 2 = R.k₁ ^ 2 + (R.s * R.k₁) ^ 2 * R.v ^ 2 := by
            linear_combination R.hsol + ((k + R.s * R.k₁) * R.v ^ 2) * R.hk_eq
          rw [h1, hk1_fac]
          ring
        have hsign : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ((q : ℤ) ^ h) ^ 2 ∣ (R.u + ε * R.v) := by
          rcases odd_prime_pow_sign_split hq hq_odd h hcop_uq hdvd_diff with hsub | hadd
          · exact ⟨-1, Or.inr rfl, by simpa [sub_eq_add_neg] using hsub⟩
          · exact ⟨1, Or.inl rfl, by simpa using hadd⟩
        rcases hsign with ⟨ε, hε, hqh2_Y⟩
        have hqh2_X : ((q : ℤ) ^ h) ^ 2 ∣ (ε * R.u + (k ^ 2 + 1) * R.v) := by
          rcases hqh2_Y with ⟨qY, hqY⟩
          refine ⟨ε * qY + (2 * K) ^ 2 * R.v, ?_⟩
          have hid : ε * R.u + (k ^ 2 + 1) * R.v = ε * (R.u + ε * R.v) + k ^ 2 * R.v := by
            rcases hε with rfl | rfl <;> ring
          rw [hid, hqY, hk_2K]
          ring
        rcases eq_or_lt_of_le (Nat.zero_le f) with hf0 | hf_pos
        · have hk1_le : R.k₁ ≤ K * (q : ℤ) ^ h := by
            rw [hk1_fac, ← hf0, pow_zero, one_mul]
            exact mul_le_mul_of_nonneg_right hmK (by positivity)
          have hk1_pos : 0 < R.k₁ := by linarith [R.hk₁_ge]
          have hk1_sq_le : R.k₁ ^ 2 ≤ (K * (q : ℤ) ^ h) ^ 2 := by
            nlinarith only [hk1_pos, hk1_le]
          have hbound : k ^ 2 * R.k₁ ^ 2 < 2 * k * (((q : ℤ) ^ h) ^ 2) ^ 2 := by
            have h1 : k ^ 2 * R.k₁ ^ 2 ≤ (4 * K ^ 4) * (((q : ℤ) ^ h) ^ 2) ^ 2 := by
              calc
                k ^ 2 * R.k₁ ^ 2 ≤ k ^ 2 * (K * (q : ℤ) ^ h) ^ 2 :=
                  mul_le_mul_of_nonneg_left hk1_sq_le (by positivity)
                _ = (4 * K ^ 4) * (((q : ℤ) ^ h) ^ 2) ^ 2 := by rw [hk_2K]; ring
            have h2 : 4 * K ^ 4 < 4 * (K * (q : ℤ) ^ h) :=
              mul_lt_mul_of_pos_left hK4_lt (by norm_num)
            have h3 : (4 * K ^ 4) * (((q : ℤ) ^ h) ^ 2) ^ 2 <
                (4 * (K * (q : ℤ) ^ h)) * (((q : ℤ) ^ h) ^ 2) ^ 2 :=
              mul_lt_mul_of_pos_right h2 (by positivity)
            have h4 : 2 * k * (((q : ℤ) ^ h) ^ 2) ^ 2 =
                (4 * (K * (q : ℤ) ^ h)) * (((q : ℤ) ^ h) ^ 2) ^ 2 := by
              rw [hk_2K]; ring
            linarith only [h1, h3, h4]
          exact e_shift_exclusion (by omega) hexc R hε (by positivity) hqh2_Y hqh2_X hbound
        · have h2_k1 : (2 : ℤ) ∣ R.k₁ := by
            rcases Nat.exists_eq_add_of_le hf_pos with ⟨f', rfl⟩
            rw [hk1_fac, pow_add, pow_one]
            exact ⟨(2 : ℤ) ^ f' * m₀ * (q : ℤ) ^ h, by ring⟩
          rcases odd_of_isCoprime_two (isCoprime_of_dvd_right R.hcop_uk h2_k1) with ⟨qu, hqu⟩
          rcases odd_of_isCoprime_two (isCoprime_of_dvd_right R.hcop_vk h2_k1) with ⟨qv, hqv⟩
          have h2_Y : (2 : ℤ) ∣ (R.u + ε * R.v) := by
            rcases hε with rfl | rfl
            · exact ⟨qu + qv + 1, by rw [hqu, hqv]; ring⟩
            · exact ⟨qu - qv, by rw [hqu, hqv]; ring⟩
          have h2_X : (2 : ℤ) ∣ (ε * R.u + (k ^ 2 + 1) * R.v) := by
            rcases h2_Y with ⟨q2Y, hq2Y⟩
            refine ⟨ε * q2Y + 2 * K ^ 2 * ((q : ℤ) ^ h) ^ 2 * R.v, ?_⟩
            have hid : ε * R.u + (k ^ 2 + 1) * R.v = ε * (R.u + ε * R.v) + k ^ 2 * R.v := by
              rcases hε with rfl | rfl <;> ring
            rw [hid, hq2Y, hk_2K]
            ring
          have hcop_2_qh2 : IsCoprime (2 : ℤ) (((q : ℤ) ^ h) ^ 2) := by
            have hc := isCoprime_pow_of_distinct_natPrime Nat.prime_two hq (Ne.symm hq_odd) 1 h
            have hc' : IsCoprime (2 : ℤ) ((q : ℤ) ^ h) := by simpa using hc
            exact hc'.pow_right
          let D : ℤ := 2 * ((q : ℤ) ^ h) ^ 2
          have hD_Y : D ∣ (R.u + ε * R.v) := mul_dvd_of_isCoprime hcop_2_qh2 h2_Y hqh2_Y
          have hD_X : D ∣ (ε * R.u + (k ^ 2 + 1) * R.v) :=
            mul_dvd_of_isCoprime hcop_2_qh2 h2_X hqh2_X
          have hk1_le : R.k₁ ≤ 2 * K * (q : ℤ) ^ h := by
            rw [hk1_fac]
            exact mul_le_mul_of_nonneg_right hd12_le_2K (by positivity)
          have hk1_pos : 0 < R.k₁ := by linarith [R.hk₁_ge]
          have hk1_sq_le : R.k₁ ^ 2 ≤ (2 * K * (q : ℤ) ^ h) ^ 2 := by
            nlinarith only [hk1_pos, hk1_le]
          have hbound : k ^ 2 * R.k₁ ^ 2 < 2 * k * D ^ 2 := by
            have h1 : k ^ 2 * R.k₁ ^ 2 ≤ (16 * K ^ 4) * (((q : ℤ) ^ h) ^ 2) ^ 2 := by
              calc
                k ^ 2 * R.k₁ ^ 2 ≤ k ^ 2 * (2 * K * (q : ℤ) ^ h) ^ 2 :=
                  mul_le_mul_of_nonneg_left hk1_sq_le (by positivity)
                _ = (16 * K ^ 4) * (((q : ℤ) ^ h) ^ 2) ^ 2 := by rw [hk_2K]; ring
            have h2 : 16 * K ^ 4 < 16 * (K * (q : ℤ) ^ h) :=
              mul_lt_mul_of_pos_left hK4_lt (by norm_num)
            have h3 : (16 * K ^ 4) * (((q : ℤ) ^ h) ^ 2) ^ 2 <
                (16 * (K * (q : ℤ) ^ h)) * (((q : ℤ) ^ h) ^ 2) ^ 2 :=
              mul_lt_mul_of_pos_right h2 (by positivity)
            have h4 : 2 * k * D ^ 2 = (16 * (K * (q : ℤ) ^ h)) * (((q : ℤ) ^ h) ^ 2) ^ 2 := by
              dsimp [D]
              rw [hk_2K]
              ring
            linarith only [h1, h3, h4]
          exact e_shift_exclusion (by omega) hexc R hε (by dsimp [D]; positivity) hD_Y hD_X hbound
      · have hn_ge2 : 2 ≤ n := by omega
        have hK_lt_q : K < (q : ℤ) := hdom_base hn_ge2
        have hq_k1 : (q : ℤ) ∣ R.k₁ := by
          rcases Nat.exists_eq_add_of_le hh_pos with ⟨h', rfl⟩
          rw [hk1_fac, pow_add, pow_one]
          exact ⟨(2 : ℤ) ^ f * m₀ * (q : ℤ) ^ h', by ring⟩
        have hcop_uq : IsCoprime R.u (q : ℤ) := isCoprime_of_dvd_right R.hcop_uk hq_k1
        have hdvd_diff : ((q : ℤ) ^ h) ^ 2 ∣ (R.u ^ 2 - R.v ^ 2) := by
          refine ⟨((2 : ℤ) ^ f * m₀) ^ 2 * (1 + R.s ^ 2 * R.v ^ 2), ?_⟩
          have h1 : R.u ^ 2 - R.v ^ 2 = R.k₁ ^ 2 + (R.s * R.k₁) ^ 2 * R.v ^ 2 := by
            linear_combination R.hsol + ((k + R.s * R.k₁) * R.v ^ 2) * R.hk_eq
          rw [h1, hk1_fac]
          ring
        have hsign : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ((q : ℤ) ^ h) ^ 2 ∣ (R.u - ε * R.v) := by
          rcases odd_prime_pow_sign_split hq hq_odd h hcop_uq hdvd_diff with hsub | hadd
          · exact ⟨1, Or.inl rfl, by simpa using hsub⟩
          · exact ⟨-1, Or.inr rfl, by simpa using hadd⟩
        rcases hsign with ⟨ε, hε, hqh2_sub⟩
        let r : ℕ := min (2 * h) n
        have hr_ge : h + 1 ≤ r := by dsimp [r]; omega
        have hr_le_2h : r ≤ 2 * h := Nat.min_le_left (2 * h) n
        have hr_le_n : r ≤ n := Nat.min_le_right (2 * h) n
        have hqr_sub : (q : ℤ) ^ r ∣ (R.u - ε * R.v) := by
          have hp1 : (q : ℤ) ^ r ∣ ((q : ℤ) ^ h) ^ 2 := by
            rw [← pow_mul, Nat.mul_comm h 2]
            exact pow_dvd_pow (q : ℤ) hr_le_2h
          exact dvd_trans hp1 hqh2_sub
        have hqr_k : (q : ℤ) ^ r ∣ k := by
          rcases pow_dvd_pow (q : ℤ) hr_le_n with ⟨qq, hqq⟩
          exact ⟨2 * K * qq, by rw [hk_2K, hqq]; ring⟩
        have hqr_Y : (q : ℤ) ^ r ∣ ((R.u - ε * R.v) + k * R.v) := by
          rcases hqr_sub with ⟨q1, hq1⟩
          rcases hqr_k with ⟨q2, hq2⟩
          exact ⟨q1 + q2 * R.v, by rw [hq1, hq2]; ring⟩
        have hqr_X : (q : ℤ) ^ r ∣ ((k - ε) * (R.u - ε * R.v) + k * (k + ε) * R.v) := by
          rcases hqr_sub with ⟨q1, hq1⟩
          rcases hqr_k with ⟨q2, hq2⟩
          exact ⟨(k - ε) * q1 + q2 * (k + ε) * R.v, by nth_rw 1 [hq1]; nth_rw 2 [hq2]; ring⟩
        have hq_ge3 : 3 ≤ (q : ℤ) := by have := hq.two_le; omega
        have hqh1_le_qr : (q : ℤ) ^ (h + 1) ≤ (q : ℤ) ^ r :=
          pow_le_pow_right₀ (by omega) hr_ge
        rcases eq_or_lt_of_le (Nat.zero_le f) with hf0 | hf_pos
        · have hk1_lt : R.k₁ < (q : ℤ) ^ r := by
            calc
              R.k₁ = m₀ * (q : ℤ) ^ h := by rw [hk1_fac, ← hf0, pow_zero, one_mul]
              _ ≤ K * (q : ℤ) ^ h := mul_le_mul_of_nonneg_right hmK (by positivity)
              _ < (q : ℤ) * (q : ℤ) ^ h := mul_lt_mul_of_pos_right hK_lt_q (by positivity)
              _ = (q : ℤ) ^ (h + 1) := by rw [pow_succ']
              _ ≤ (q : ℤ) ^ r := hqh1_le_qr
          exact h_shift_exclusion (by omega) R hgt_2k hε hqr_Y hqr_X hk1_lt
        · have h2_k1 : (2 : ℤ) ∣ R.k₁ := by
            rcases Nat.exists_eq_add_of_le hf_pos with ⟨f', rfl⟩
            rw [hk1_fac, pow_add, pow_one]
            exact ⟨(2 : ℤ) ^ f' * m₀ * (q : ℤ) ^ h, by ring⟩
          rcases odd_of_isCoprime_two (isCoprime_of_dvd_right R.hcop_uk h2_k1) with ⟨qu, hqu⟩
          rcases odd_of_isCoprime_two (isCoprime_of_dvd_right R.hcop_vk h2_k1) with ⟨qv, hqv⟩
          have h2_sub : (2 : ℤ) ∣ (R.u - ε * R.v) := by
            rcases hε with rfl | rfl
            · exact ⟨qu - qv, by rw [hqu, hqv]; ring⟩
            · exact ⟨qu + qv + 1, by rw [hqu, hqv]; ring⟩
          have h2_k : (2 : ℤ) ∣ k := ⟨K * (q : ℤ) ^ n, by rw [hk_2K]; ring⟩
          have h2_Y : (2 : ℤ) ∣ ((R.u - ε * R.v) + k * R.v) := by
            rcases h2_sub with ⟨q1, hq1⟩
            rcases h2_k with ⟨q2, hq2⟩
            exact ⟨q1 + q2 * R.v, by rw [hq1, hq2]; ring⟩
          have h2_X : (2 : ℤ) ∣ ((k - ε) * (R.u - ε * R.v) + k * (k + ε) * R.v) := by
            rcases h2_sub with ⟨q1, hq1⟩
            rcases h2_k with ⟨q2, hq2⟩
            exact ⟨(k - ε) * q1 + q2 * (k + ε) * R.v, by nth_rw 1 [hq1]; nth_rw 2 [hq2]; ring⟩
          have hcop_2_qr : IsCoprime (2 : ℤ) ((q : ℤ) ^ r) := by
            simpa using isCoprime_pow_of_distinct_natPrime Nat.prime_two hq (Ne.symm hq_odd) 1 r
          let D : ℤ := 2 * (q : ℤ) ^ r
          have hD_Y : D ∣ ((R.u - ε * R.v) + k * R.v) :=
            mul_dvd_of_isCoprime hcop_2_qr h2_Y hqr_Y
          have hD_X : D ∣ ((k - ε) * (R.u - ε * R.v) + k * (k + ε) * R.v) :=
            mul_dvd_of_isCoprime hcop_2_qr h2_X hqr_X
          have hk1_lt : R.k₁ < D := by
            dsimp [D]
            calc
              R.k₁ = ((2 : ℤ) ^ f * m₀) * (q : ℤ) ^ h := hk1_fac
              _ ≤ (2 * K) * (q : ℤ) ^ h :=
                  mul_le_mul_of_nonneg_right hd12_le_2K (by positivity)
              _ < (2 * (q : ℤ)) * (q : ℤ) ^ h :=
                  mul_lt_mul_of_pos_right (by linarith only [hK_lt_q]) (by positivity)
              _ = 2 * (q : ℤ) ^ (h + 1) := by rw [pow_succ']; ring
              _ ≤ 2 * (q : ℤ) ^ r := mul_le_mul_of_nonneg_left hqh1_le_qr (by norm_num)
          exact h_shift_exclusion (by omega) R hgt_2k hε hD_Y hD_X hk1_lt

/-- **Unconditional Dujella Unicity for General Even Dominant Prime-Power Parameters
`k = 2^a * P₀ * q^n` (Including All Double-Squares `k = 2 * s^2`)**. -/
theorem dujella_unicity_even_dominant_prime_pow {a n : ℕ} {P₀ : ℤ} {q : ℕ}
    (ha : 1 ≤ a) (hn : 1 ≤ n) (hP₀ : 1 ≤ P₀)
    (hP₀_odd : IsCoprime P₀ (2 : ℤ))
    (hq : Nat.Prime q) (hq_odd : q ≠ 2)
    (hcop_Pq : IsCoprime P₀ (q : ℤ))
    (hdom_pow : (2 : ℤ) ^ (3 * (a - 1)) * P₀ ^ 3 < (q : ℤ) ^ n)
    (hdom_base : 2 ≤ n → (2 : ℤ) ^ (a - 1) * P₀ < (q : ℤ)) :
    DujellaUnicityHolds ((2 : ℤ) ^ a * P₀ * (q : ℤ) ^ n) := by
  intro x₁ y₁ x₂ y₂ hexc₁ hexc₂
  have hf₁ := even_dominant_prime_pow_unique_form ha hn hP₀ hP₀_odd hq hq_odd hcop_Pq
    hdom_pow hdom_base hexc₁
  have hf₂ := even_dominant_prime_pow_unique_form ha hn hP₀ hP₀_odd hq hq_odd hcop_Pq
    hdom_pow hdom_base hexc₂
  dsimp only at hf₁ hf₂
  have hy_sq : y₁ ^ 2 = y₂ ^ 2 := by linarith only [hf₁.1, hf₂.1]
  have hy_eq : y₁ = y₂ := by
    have : (y₁ - y₂) * (y₁ + y₂) = 0 := by linarith only [hy_sq]
    rcases mul_eq_zero.mp this with h1 | h2 <;> linarith [hexc₁.2.2.1, hexc₂.2.2.1]
  exact ⟨by rw [hf₁.2, hf₂.2, hy_eq], hy_eq⟩

/-- **Unconditional Dujella Unicity for Two-Prime Even Parameters `k = 2^a * q^n` Including the
Open Double-Square Case `2 * k = square` (`Odd a ∧ Even n`)**:
Whenever `2^(3 * (a - 1)) < q^n` and `(2 ≤ n → 2^(a - 1) < q)`, `DujellaUnicityHolds (2^a * q^n)`
holds for ALL parities of `a, n ≥ 1` (including `k = 2^(2a'+1) * q^(2n')` where `(s*(k+1), s)` is
the unique exceptional solution). -/
theorem dujella_unicity_two_pow_mul_odd_prime_pow_dominant {q a n : ℕ}
    (hq : Nat.Prime q) (hq_odd : q ≠ 2) (ha : 1 ≤ a) (hn : 1 ≤ n)
    (hdom_pow : (2 : ℤ) ^ (3 * (a - 1)) < (q : ℤ) ^ n)
    (hdom_base : 2 ≤ n → (2 : ℤ) ^ (a - 1) < (q : ℤ)) :
    DujellaUnicityHolds ((2 : ℤ) ^ a * (q : ℤ) ^ n) := by
  have h := dujella_unicity_even_dominant_prime_pow ha hn (P₀ := 1) le_rfl
    ⟨1, 0, by norm_num⟩ hq hq_odd ⟨1, 0, by norm_num⟩
    (by simpa using hdom_pow) (fun hn2 => by simpa using hdom_base hn2)
  simpa using h

/-- **Unconditional Dujella Unicity for Even Three-Prime-Power Parameters `k = 2^a * p^m * q^n`
Including All Higher 2-Powers `a ≥ 2` and Double-Squares `k = 2 * s^2`**:
For all distinct odd primes `p, q` and all `a, m, n ≥ 1` satisfying
`2^(3 * (a - 1)) * p^(3 * m) < q^n` and `(2 ≤ n → 2^(a - 1) * p^m < q)`,
`DujellaUnicityHolds (2^a * p^m * q^n)` holds unconditionally across all parities of `(a, m, n)`. -/
theorem dujella_unicity_even_three_primes_dominant {p q a m n : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hp_odd : p ≠ 2) (hq_odd : q ≠ 2) (hpq : p ≠ q)
    (ha : 1 ≤ a) (_hm : 1 ≤ m) (hn : 1 ≤ n)
    (hdom_pow : (2 : ℤ) ^ (3 * (a - 1)) * (p : ℤ) ^ (3 * m) < (q : ℤ) ^ n)
    (hdom_base : 2 ≤ n → (2 : ℤ) ^ (a - 1) * (p : ℤ) ^ m < (q : ℤ)) :
    DujellaUnicityHolds ((2 : ℤ) ^ a * (p : ℤ) ^ m * (q : ℤ) ^ n) := by
  have hp_pos : 1 ≤ (p : ℤ) ^ m := one_le_pow₀ (by have := hp.two_le; omega)
  have hcop_pm_2 : IsCoprime ((p : ℤ) ^ m) (2 : ℤ) := by
    simpa using isCoprime_pow_of_distinct_natPrime hp Nat.prime_two hp_odd m 1
  have hcop_pm_q : IsCoprime ((p : ℤ) ^ m) (q : ℤ) := by
    simpa using isCoprime_pow_of_distinct_natPrime hp hq hpq m 1
  have hpow_pm : ((p : ℤ) ^ m) ^ 3 = (p : ℤ) ^ (3 * m) := by
    rw [← pow_mul, Nat.mul_comm m 3]
  exact dujella_unicity_even_dominant_prime_pow ha hn hp_pos hcop_pm_2 hq hq_odd hcop_pm_q
    (by rw [hpow_pm]; exact hdom_pow) hdom_base

/-- **Baker-Free Non-Existence of `D(-1)`-Quadruples `{1, b, c, (2^a * p^m * q^n)^2 + 1}`**
across the even three-prime-power dominant regime (including double-squares `k = 2 * s^2`). -/
theorem no_d_minus_one_quadruple_even_three_primes_dominant {p q a m n : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hp_odd : p ≠ 2) (hq_odd : q ≠ 2) (hpq : p ≠ q)
    (ha : 1 ≤ a) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hdom_pow : (2 : ℤ) ^ (3 * (a - 1)) * (p : ℤ) ^ (3 * m) < (q : ℤ) ^ n)
    (hdom_base : 2 ≤ n → (2 : ℤ) ^ (a - 1) * (p : ℤ) ^ m < (q : ℤ))
    (b c : ℤ) :
    ¬ IsDMinusOneQuadruple 1 b c (((2 : ℤ) ^ a * (p : ℤ) ^ m * (q : ℤ) ^ n) ^ 2 + 1) := by
  have h2 : 2 ≤ (2 : ℤ) ^ a := by
    rcases Nat.exists_eq_add_of_le ha with ⟨a', rfl⟩
    rw [pow_add, pow_one]
    have : 1 ≤ (2 : ℤ) ^ a' := one_le_pow₀ (by norm_num)
    linarith
  have hp1 : 1 ≤ (p : ℤ) ^ m := one_le_pow₀ (by have := hp.two_le; omega)
  have hq1 : 1 ≤ (q : ℤ) ^ n := one_le_pow₀ (by have := hq.two_le; omega)
  have h2p : 2 ≤ (2 : ℤ) ^ a * (p : ℤ) ^ m := by
    calc (2 : ℤ) = 2 * 1 := by ring
      _ ≤ (2 : ℤ) ^ a * (p : ℤ) ^ m := mul_le_mul h2 hp1 (by norm_num) (by omega)
  have hk2 : 2 ≤ (2 : ℤ) ^ a * (p : ℤ) ^ m * (q : ℤ) ^ n := by
    calc (2 : ℤ) = 2 * 1 := by ring
      _ ≤ ((2 : ℤ) ^ a * (p : ℤ) ^ m) * (q : ℤ) ^ n := mul_le_mul h2p hq1 (by norm_num) (by omega)
  exact no_d_minus_one_quadruple_of_dujella_unicity hk2
    (dujella_unicity_even_three_primes_dominant hp hq hp_odd hq_odd hpq ha hm hn hdom_pow hdom_base)
    b c


theorem dujellaUnicityArbitraryOmegaDominantPrime_aux :
    Claim.dujellaUnicityArbitraryOmegaDominantPrime :=
  fun _ _ hP₀ hq hq2 hcop hdom =>
    dujella_unicity_of_large_odd_prime_factor hP₀ hq hq2 hcop hdom

theorem dujellaUnicityEvenDominantPrimePowers_aux :
    Claim.dujellaUnicityEvenDominantPrimePowers :=
  fun _ _ _ _ ha hn hP₀ hP₀2 hq hq2 hPq hpow hbase =>
    dujella_unicity_even_dominant_prime_pow ha hn hP₀ hP₀2 hq hq2 hPq hpow hbase

end TruthMines.Results.DujellaPellianUnicity
