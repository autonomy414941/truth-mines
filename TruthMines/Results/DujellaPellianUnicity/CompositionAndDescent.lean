module

public import TruthMines.Results.DujellaPellianUnicity.Basic

/-!
# Primitive Level Reduction, All-Equal-Sign Exclusions, and Pell Composition Descent

This module develops the elementary algebraic engine replacing binary-quadratic-form class-group
machinery for Dujella's Pellian equation `x^2 - (k^2 + 1) * y^2 = k^2`:

1. **Primitive Level Reduction**: Dividing an exceptional solution `(x, y)` (`0 < y < k - 1`) by
   `s = gcd(x, y)` yields a divisor `s ∣ k`, a reduced level `k₁ = k / s ≥ 2`, and a coprime
   solution `(u, v)` of `u^2 - (k^2 + 1) * v^2 = k₁^2` with `0 < v < k₁` and `2 * k ≤ k₁^2`
   (with equality `k₁^2 = 2 * k` if and only if `k = 2 * s^2`, `v = 1`, `u = k + 1`).
2. **Bézout All-Equal-Sign & Half-Square Exclusions**: Direct Bézout identities combined with
   `no_coprime_pell_small_norm` prove `¬ (k₁^2 ∣ (u ± v))` universally, and
   `¬ ((k₁^2 / 2) ∣ (u ± v))` whenever `2 ∣ k₁` and `2 * k < k₁^2`.
3. **Elementary Pell Composition GCD & Fundamental Strip Descent**: Composing two coprime
   solutions of norms `k₁^2` and `k₂^2` and dividing by `G = gcd(A, B)` yields a coprime solution
   of norm `((k₁ * k₂) / G)^2`, which descends under `η = (2 * k^2 + 1) + 2 * k * √(k^2 + 1)`
   into the fundamental strip `0 < v₀ < M`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.DujellaPellianUnicity

lemma lt_of_sq_lt_sq_nonneg' {a b : ℤ} (hb : 0 ≤ b) (h : a ^ 2 < b ^ 2) : a < b := by
  by_contra hge
  have hge' : b ≤ a := le_of_not_gt hge
  have : b ^ 2 ≤ a ^ 2 := by nlinarith
  linarith

/-- Dividing integers `x, y` (not both zero) by `s = (Int.gcd x y : ℤ)` produces coprime quotients. -/
lemma div_gcd_coprime {x y : ℤ} (hne : x ≠ 0 ∨ y ≠ 0) :
    let s : ℤ := (Int.gcd x y : ℤ)
    s ∣ x ∧ s ∣ y ∧ 0 < s ∧ IsCoprime (x / s) (y / s) := by
  intro s
  have hs_dvd_x : s ∣ x := Int.gcd_dvd_left x y
  have hs_dvd_y : s ∣ y := Int.gcd_dvd_right x y
  have hs_nat_pos : 0 < Int.gcd x y := by
    apply Nat.pos_of_ne_zero
    intro h0
    have hx0 : x = 0 := Int.gcd_eq_zero_iff.mp h0 |>.1
    have hy0 : y = 0 := Int.gcd_eq_zero_iff.mp h0 |>.2
    rcases hne with hx | hy
    · exact hx hx0
    · exact hy hy0
  have hs_pos : 0 < s := Int.natCast_pos.mpr hs_nat_pos
  refine ⟨hs_dvd_x, hs_dvd_y, hs_pos, ?_⟩
  refine ⟨Int.gcdA x y, Int.gcdB x y, ?_⟩
  have hbez := Int.gcd_eq_gcd_ab x y
  have hx_eq : x = (x / s) * s := (Int.ediv_mul_cancel hs_dvd_x).symm
  have hy_eq : y = (y / s) * s := (Int.ediv_mul_cancel hs_dvd_y).symm
  have hmul : (Int.gcdA x y * (x / s) + Int.gcdB x y * (y / s)) * s = 1 * s := by
    calc
      (Int.gcdA x y * (x / s) + Int.gcdB x y * (y / s)) * s
          = (x / s) * s * Int.gcdA x y + (y / s) * s * Int.gcdB x y := by ring
      _ = x * Int.gcdA x y + y * Int.gcdB x y := by rw [← hx_eq, ← hy_eq]
      _ = s := hbez.symm
      _ = 1 * s := by ring
  exact mul_right_cancel₀ (ne_of_gt hs_pos) hmul

/-- Reduced primitive data attached to an exceptional Dujella solution `(x, y)`. -/
structure ReducedDujellaSolution (k x y : ℤ) where
  s : ℤ
  k₁ : ℤ
  u : ℤ
  v : ℤ
  hs_pos : 0 < s
  hk₁_ge : 2 ≤ k₁
  hu_pos : 0 < u
  hv_pos : 0 < v
  hv_lt : v < k₁
  hk_eq : k = s * k₁
  hx_eq : x = s * u
  hy_eq : y = s * v
  hcop_uv : IsCoprime u v
  hcop_uk : IsCoprime u k₁
  hcop_vk : IsCoprime v k₁
  hsol : u ^ 2 - (k ^ 2 + 1) * v ^ 2 = k₁ ^ 2

/-- Every exceptional Dujella solution `(x, y)` reduces by `s = gcd(x, y)` to a primitive
solution `(u, v)` at level `k₁ = k / s ≥ 2`. -/
theorem reduce_exceptional_solution {k x y : ℤ} (_hk : 2 ≤ k)
    (hexc : IsExceptionalDujellaSolution k x y) :
    Nonempty (ReducedDujellaSolution k x y) := by
  rcases hexc with ⟨hsol_xy, hx_pos, hy_pos, hy_lt⟩
  unfold IsDujellaPellSolution at hsol_xy
  have hgcd := div_gcd_coprime (x := x) (y := y) (Or.inl (ne_of_gt hx_pos))
  dsimp only at hgcd
  generalize hs_def : (Int.gcd x y : ℤ) = s at hgcd
  rcases hgcd with ⟨hs_x, hs_y, hs_pos, hcop_uv⟩
  generalize hu_def : x / s = u at hcop_uv
  generalize hv_def : y / s = v at hcop_uv
  have hx_eq : x = s * u := by
    calc x = (x / s) * s := (Int.ediv_mul_cancel hs_x).symm
      _ = u * s := by rw [hu_def]
      _ = s * u := mul_comm u s
  have hy_eq : y = s * v := by
    calc y = (y / s) * s := (Int.ediv_mul_cancel hs_y).symm
      _ = v * s := by rw [hv_def]
      _ = s * v := mul_comm v s
  have hs_sq_dvd_k_sq : s ^ 2 ∣ k ^ 2 := by
    refine ⟨u ^ 2 - (k ^ 2 + 1) * v ^ 2, ?_⟩
    calc
      k ^ 2 = x ^ 2 - (k ^ 2 + 1) * y ^ 2 := hsol_xy.symm
      _ = (s * u) ^ 2 - (k ^ 2 + 1) * (s * v) ^ 2 := by rw [hx_eq, hy_eq]
      _ = s ^ 2 * (u ^ 2 - (k ^ 2 + 1) * v ^ 2) := by ring
  have hs_dvd_k : s ∣ k := (Int.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hs_sq_dvd_k_sq
  generalize hk₁_def : k / s = k₁
  have hk_eq : k = s * k₁ := by
    calc k = (k / s) * s := (Int.ediv_mul_cancel hs_dvd_k).symm
      _ = k₁ * s := by rw [hk₁_def]
      _ = s * k₁ := mul_comm k₁ s
  have hu_pos : 0 < u := by
    by_contra hu_le
    have : x ≤ 0 := by rw [hx_eq]; nlinarith
    linarith
  have hv_pos : 0 < v := by
    by_contra hv_le
    have : y ≤ 0 := by rw [hy_eq]; nlinarith
    linarith
  have hv_lt : v < k₁ := by
    by_contra hv_ge
    have hv_ge' : k₁ ≤ v := le_of_not_gt hv_ge
    have : k ≤ y := by
      rw [hk_eq, hy_eq]
      exact mul_le_mul_of_nonneg_left hv_ge' (le_of_lt hs_pos)
    linarith
  have hk₁_ge : 2 ≤ k₁ := by omega
  have hsol_uv : u ^ 2 - (k ^ 2 + 1) * v ^ 2 = k₁ ^ 2 := by
    have hmul : s ^ 2 * (u ^ 2 - (k ^ 2 + 1) * v ^ 2) = s ^ 2 * k₁ ^ 2 := by
      calc
        s ^ 2 * (u ^ 2 - (k ^ 2 + 1) * v ^ 2)
            = (s * u) ^ 2 - (k ^ 2 + 1) * (s * v) ^ 2 := by ring
        _ = k ^ 2 := by rw [← hx_eq, ← hy_eq, hsol_xy]
        _ = (s * k₁) ^ 2 := by rw [hk_eq]
        _ = s ^ 2 * k₁ ^ 2 := by ring
    exact mul_left_cancel₀ (by positivity : s ^ 2 ≠ 0) hmul
  have hcop_vk : IsCoprime v k₁ := by
    have hu2_v : IsCoprime (u ^ 2) v := hcop_uv.pow_left
    rcases hu2_v with ⟨a, b, hab⟩
    refine ⟨a * (k ^ 2 + 1) * v + b, a * k₁, ?_⟩
    have hu2_eq : u ^ 2 = k₁ ^ 2 + (k ^ 2 + 1) * v ^ 2 := by linarith
    calc
      (a * (k ^ 2 + 1) * v + b) * v + a * k₁ * k₁
          = a * (k₁ ^ 2 + (k ^ 2 + 1) * v ^ 2) + b * v := by ring
      _ = a * u ^ 2 + b * v := by rw [← hu2_eq]
      _ = 1 := hab
  have hcop_uk : IsCoprime u k₁ := by
    have hd_k1 : IsCoprime (k ^ 2 + 1) k₁ := by
      refine ⟨1, -(s ^ 2 * k₁), ?_⟩
      rw [hk_eq]; ring
    have hdv2_k1 : IsCoprime ((k ^ 2 + 1) * v ^ 2) k₁ :=
      IsCoprime.mul_left hd_k1 hcop_vk.pow_left
    rcases hdv2_k1 with ⟨a, b, hab⟩
    refine ⟨a * u, b - a * k₁, ?_⟩
    have hdv2_eq : (k ^ 2 + 1) * v ^ 2 = u ^ 2 - k₁ ^ 2 := by linarith
    calc
      a * u * u + (b - a * k₁) * k₁
          = a * (u ^ 2 - k₁ ^ 2) + b * k₁ := by ring
      _ = a * ((k ^ 2 + 1) * v ^ 2) + b * k₁ := by rw [← hdv2_eq]
      _ = 1 := hab
  exact ⟨⟨s, k₁, u, v, hs_pos, hk₁_ge, hu_pos, hv_pos, hv_lt, hk_eq, hx_eq, hy_eq,
    hcop_uv, hcop_uk, hcop_vk, hsol_uv⟩⟩

/-- Every reduced Dujella solution satisfies `2 * k ≤ k₁^2`, with equality `k₁^2 = 2 * k` if and
only if `v = 1`, `u = k + 1`, `k = 2 * s^2`, and `k₁ = 2 * s`. -/
theorem two_mul_le_sq_reduced_level {k x y : ℤ} (hk : 2 ≤ k)
    (R : ReducedDujellaSolution k x y) :
    2 * k ≤ R.k₁ ^ 2 ∧
      (R.k₁ ^ 2 = 2 * k → R.v = 1 ∧ R.u = k + 1 ∧ k = 2 * R.s ^ 2 ∧ R.k₁ = 2 * R.s) := by
  rcases R with ⟨s, k₁, u, v, hs_pos, hk₁_ge, hu_pos, hv_pos, hv_lt, hk_eq,
    _hx_eq, _hy_eq, _hcop_uv, _hcop_uk, _hcop_vk, hsol⟩
  dsimp only
  have hu_gt : k * v < u := by
    apply lt_of_sq_lt_sq_nonneg' (le_of_lt hu_pos)
    have : u ^ 2 - (k * v) ^ 2 = k₁ ^ 2 + v ^ 2 := by linear_combination hsol
    have hk1_pos : 0 < k₁ := by omega
    have : 0 < k₁ ^ 2 + v ^ 2 := by positivity
    linarith
  have hu_ge : k * v + 1 ≤ u := by omega
  have hsq_ge : (k * v + 1) ^ 2 ≤ u ^ 2 := by
    have : 0 ≤ k * v + 1 := by nlinarith
    nlinarith
  have hquad : 2 * k * v + 1 ≤ k₁ ^ 2 + v ^ 2 := by
    have : u ^ 2 = k₁ ^ 2 + (k ^ 2 + 1) * v ^ 2 := by linarith
    nlinarith
  have hv_lt_k : v < k := by
    have hk_ge_k1 : k₁ ≤ k := by
      rw [hk_eq]
      nlinarith
    linarith
  have hgap : 2 * k + (v - 1) * (2 * k - 1 - v) ≤ k₁ ^ 2 := by nlinarith
  have hnonneg : 0 ≤ (v - 1) * (2 * k - 1 - v) := by
    apply mul_nonneg <;> omega
  refine ⟨by linarith, ?_⟩
  intro heq
  have hzero : (v - 1) * (2 * k - 1 - v) = 0 := by linarith
  have hv1 : v = 1 := by
    rcases mul_eq_zero.mp hzero with h1 | h2 <;> omega
  have hu_eq : u = k + 1 := by
    have hu2 : u ^ 2 = (k + 1) ^ 2 := by
      have hsol1 := hsol
      rw [hv1, heq] at hsol1
      linarith
    nlinarith
  have hk1_eq : k₁ = 2 * s := by
    have hmul : k₁ * k₁ = (2 * s) * k₁ := by
      calc
        k₁ * k₁ = k₁ ^ 2 := by ring
        _ = 2 * k := heq
        _ = 2 * (s * k₁) := by rw [hk_eq]
        _ = (2 * s) * k₁ := by ring
    exact mul_right_cancel₀ (by omega) hmul
  have hk_2s2 : k = 2 * s ^ 2 := by
    rw [hk_eq, hk1_eq]; ring
  exact ⟨hv1, hu_eq, hk_2s2, hk1_eq⟩

/-- Universal all-equal-sign exclusion: for every exceptional Dujella solution (`0 < y < k - 1`),
`k₁^2` divides neither `u - v` nor `u + v`. -/
theorem not_sq_dvd_sub_or_add {k x y : ℤ} (hk : 2 ≤ k)
    (hexc : IsExceptionalDujellaSolution k x y)
    (R : ReducedDujellaSolution k x y) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    ¬ (R.k₁ ^ 2 ∣ (R.u - ε * R.v)) := by
  have hk1_ge_2k : 2 * k ≤ R.k₁ ^ 2 := (two_mul_le_sq_reduced_level hk R).1
  rcases R with ⟨s, k₁, u, v, hs_pos, hk₁_ge, hu_pos, hv_pos, _hv_lt, hk_eq,
    hx_eq, hy_eq, _hcop_uv, _hcop_uk, _hcop_vk, hsol⟩
  dsimp only at hk1_ge_2k ⊢
  rintro ⟨t, ht⟩
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hk1_pos : 0 < k₁ := by omega
  have hu_gt : k * v < u := by
    apply lt_of_sq_lt_sq_nonneg' (le_of_lt hu_pos)
    have : u ^ 2 - (k * v) ^ 2 = k₁ ^ 2 + v ^ 2 := by linear_combination hsol
    have : 0 < k₁ ^ 2 + v ^ 2 := by positivity
    linarith
  have hu_gt_eps : ε * v < u := by
    rcases hε with rfl | rfl <;> nlinarith
  have ht_pos : 0 < t := by
    have : 0 < k₁ ^ 2 * t := by linarith
    have hk1_sq_pos : 0 < k₁ ^ 2 := by positivity
    by_contra hle
    have : k₁ ^ 2 * t ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt hk1_sq_pos) (le_of_not_gt hle)
    linarith
  have hu_eq : u = ε * v + k₁ ^ 2 * t := by linarith
  have hbez_unit : k₁ ^ 2 * t ^ 2 + 2 * ε * v * t - s ^ 2 * v ^ 2 = 1 := by
    have hmul : k₁ ^ 2 * (k₁ ^ 2 * t ^ 2 + 2 * ε * v * t - s ^ 2 * v ^ 2 - 1) = 0 := by
      have hsol' := hsol
      rw [hu_eq, hk_eq] at hsol'
      linear_combination hsol' - (v ^ 2) * hε2
    have hk1_ne : k₁ ^ 2 ≠ 0 := by positivity
    have := (mul_eq_zero.mp hmul).resolve_left hk1_ne
    linarith
  have hpell_neg : (s ^ 2 * v - ε * t) ^ 2 - (k ^ 2 + 1) * t ^ 2 = -(s ^ 2) := by
    rw [hk_eq]
    linear_combination -(s ^ 2) * hbez_unit + (t ^ 2) * hε2
  have hcop_neg : IsCoprime (s ^ 2 * v - ε * t) t := by
    refine ⟨-v, k₁ ^ 2 * t + ε * v, ?_⟩
    linear_combination hbez_unit
  have hs2_lt_2k : s ^ 2 < 2 * k := by
    have h1 : s ^ 2 * (2 * k) ≤ s ^ 2 * k₁ ^ 2 :=
      mul_le_mul_of_nonneg_left hk1_ge_2k (by positivity)
    have h2 : s ^ 2 * k₁ ^ 2 = k ^ 2 := by rw [hk_eq]; ring
    nlinarith
  rcases eq_or_lt_of_le (show 1 ≤ s by omega) with hs_eq1 | hs_gt1
  · have hs1 : s = 1 := hs_eq1.symm
    have hk1_k : k₁ = k := by rw [hs1, one_mul] at hk_eq; exact hk_eq.symm
    have hy_v : y = v := by rw [hs1, one_mul] at hy_eq; exact hy_eq
    have hy_le : v ≤ k - 2 := by linarith [hexc.2.2.2, hy_v]
    have hu_lt_b : u < k ^ 2 - k + 1 := by
      apply lt_of_sq_lt_sq_nonneg' (by nlinarith)
      have hsol' := hsol
      rw [hk1_k] at hsol'
      have hv2_lt : v ^ 2 < (k - 1) ^ 2 := by nlinarith
      have : (k ^ 2 - k + 1) ^ 2 - u ^ 2 = (k ^ 2 + 1) * ((k - 1) ^ 2 - v ^ 2) := by
        linear_combination -hsol'
      nlinarith
    have hdiff_lt : u - ε * v < k ^ 2 := by
      rcases hε with rfl | rfl <;> nlinarith
    have hdiff_ge : k ^ 2 ≤ u - ε * v := by
      rw [ht, hk1_k]
      nlinarith
    linarith
  · have hN1 : 1 < |-(s ^ 2)| := by
      rw [abs_neg, abs_of_nonneg (by positivity)]
      nlinarith
    have hN2 : |-(s ^ 2)| < 2 * k := by
      rw [abs_neg, abs_of_nonneg (by positivity)]
      exact hs2_lt_2k
    exact no_coprime_pell_small_norm (by omega) hcop_neg hpell_neg hN1 hN2

/-- Universal half-square all-equal-sign exclusion: whenever `k₁` is even (`k₁ = 2 * m₁`) and
`2 * k < k₁^2`, `(k₁^2 / 2) = 2 * m₁^2` divides neither `u - v` nor `u + v`. -/
theorem not_half_sq_dvd_sub_or_add {k x y m₁ : ℤ} (hk : 2 ≤ k)
    (hexc : IsExceptionalDujellaSolution k x y)
    (R : ReducedDujellaSolution k x y)
    (hm₁ : R.k₁ = 2 * m₁) (hstrict : 2 * k < R.k₁ ^ 2)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    ¬ ((2 * m₁ ^ 2) ∣ (R.u - ε * R.v)) := by
  rintro ⟨t, ht⟩
  rcases Int.even_or_odd t with ⟨t', rfl⟩ | hodd_t
  · apply not_sq_dvd_sub_or_add hk hexc R hε
    refine ⟨t', ?_⟩
    rw [ht, hm₁]; ring
  · rcases R with ⟨s, k₁, u, v, hs_pos, hk₁_ge, _hu_pos, _hv_pos, _hv_lt, hk_eq,
      _hx_eq, _hy_eq, _hcop_uv, _hcop_uk, _hcop_vk, hsol⟩
    dsimp only at hm₁ hstrict ht
    have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
    have hu_eq : u = ε * v + 2 * m₁ ^ 2 * t := by linarith
    have hm1_pos : 0 < m₁ := by omega
    have hbez_unit : m₁ ^ 2 * t ^ 2 + ε * v * t - s ^ 2 * v ^ 2 = 1 := by
      have hmul : 4 * m₁ ^ 2 * (m₁ ^ 2 * t ^ 2 + ε * v * t - s ^ 2 * v ^ 2 - 1) = 0 := by
        have hsol' := hsol
        rw [hu_eq, hk_eq, hm₁] at hsol'
        linear_combination hsol' - (v ^ 2) * hε2
      have h4m_ne : 4 * m₁ ^ 2 ≠ 0 := by positivity
      have := (mul_eq_zero.mp hmul).resolve_left h4m_ne
      linarith
    have hpell_neg : (2 * s ^ 2 * v - ε * t) ^ 2 - (k ^ 2 + 1) * t ^ 2 = -(4 * s ^ 2) := by
      rw [hk_eq, hm₁]
      linear_combination -(4 * s ^ 2) * hbez_unit + (t ^ 2) * hε2
    rcases hodd_t with ⟨q, hq⟩
    have hcop_2 : IsCoprime (2 : ℤ) t := by
      refine ⟨-q, 1, ?_⟩; rw [hq]; ring
    have hcop_sv : IsCoprime (s ^ 2 * v) t := by
      refine ⟨-v, m₁ ^ 2 * t + ε * v, ?_⟩
      linear_combination hbez_unit
    have hcop_2sv : IsCoprime (2 * (s ^ 2 * v)) t :=
      IsCoprime.mul_left hcop_2 hcop_sv
    rcases hcop_2sv with ⟨a, b, hab⟩
    have hcop_neg : IsCoprime (2 * s ^ 2 * v - ε * t) t := by
      refine ⟨a, b + a * ε, ?_⟩
      linear_combination hab
    have h4s2_lt : 4 * s ^ 2 < 2 * k := by
      have h1 : s ^ 2 * (2 * k) < s ^ 2 * k₁ ^ 2 :=
        mul_lt_mul_of_pos_left hstrict (by positivity)
      have h2 : s ^ 2 * k₁ ^ 2 = k ^ 2 := by rw [hk_eq]; ring
      nlinarith
    have hN1 : 1 < |-(4 * s ^ 2)| := by
      rw [abs_neg, abs_of_nonneg (by positivity)]
      nlinarith
    have hN2 : |-(4 * s ^ 2)| < 2 * k := by
      rw [abs_neg, abs_of_nonneg (by positivity)]
      exact h4s2_lt
    exact no_coprime_pell_small_norm (by omega) hcop_neg hpell_neg hN1 hN2

/-- **Elementary Pell Composition GCD Theorem**:
Given coprime solutions `u₁^2 - d * v₁^2 = M₁^2` and `u₂^2 - d * v₂^2 = M₂^2` (`M₁, M₂ ≥ 1`)
and `lam ∈ {1, -1}`, set `A = u₁ * u₂ - lam * d * v₁ * v₂`, `B = v₁ * u₂ - lam * u₁ * v₂`,
and `G = (Int.gcd A B : ℤ)`. Then:
1. For every integer `g`, `g ∣ A ∧ g ∣ B ↔ g ∣ M₁^2 ∧ g ∣ M₂^2 ∧ g ∣ B` (so `G = gcd(M₁^2, M₂^2, B)`).
2. `G ∣ M₁ * M₂`, `0 < G`, and `(A / G)^2 - d * (B / G)^2 = ((M₁ * M₂) / G)^2` with
   `IsCoprime (A / G) (B / G)`. -/
theorem pell_compose_coprime {d u₁ v₁ M₁ u₂ v₂ M₂ lam : ℤ}
    (_hd : 1 ≤ d) (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    (hcop₁ : IsCoprime u₁ v₁) (hcop₂ : IsCoprime u₂ v₂)
    (hsol₁ : u₁ ^ 2 - d * v₁ ^ 2 = M₁ ^ 2)
    (hsol₂ : u₂ ^ 2 - d * v₂ ^ 2 = M₂ ^ 2)
    (hlam : lam = 1 ∨ lam = -1) :
    let A := u₁ * u₂ - lam * d * v₁ * v₂
    let B := v₁ * u₂ - lam * u₁ * v₂
    let G : ℤ := (Int.gcd A B : ℤ)
    (∀ g : ℤ, (g ∣ A ∧ g ∣ B) ↔ (g ∣ M₁ ^ 2 ∧ g ∣ M₂ ^ 2 ∧ g ∣ B)) ∧
      0 < G ∧ G ∣ M₁ * M₂ ∧
      IsCoprime (A / G) (B / G) ∧
      (A / G) ^ 2 - d * (B / G) ^ 2 = ((M₁ * M₂) / G) ^ 2 := by
  intro A B G
  have hlam2 : lam ^ 2 = 1 := by rcases hlam with rfl | rfl <;> norm_num
  have hnorm : A ^ 2 - d * B ^ 2 = (M₁ * M₂) ^ 2 := by
    dsimp [A, B]
    rcases hlam with rfl | rfl <;>
      linear_combination (u₂ ^ 2 - d * v₂ ^ 2) * hsol₁ + (M₁ ^ 2) * hsol₂
  have hrel1_u : u₁ * A - d * v₁ * B = M₁ ^ 2 * u₂ := by
    dsimp [A, B]; linear_combination u₂ * hsol₁
  have hrel1_v : v₁ * A - u₁ * B = lam * M₁ ^ 2 * v₂ := by
    dsimp [A, B]; linear_combination (lam * v₂) * hsol₁
  have hrel2_u : u₂ * A + lam * d * v₂ * B = M₂ ^ 2 * u₁ := by
    dsimp [A, B]; linear_combination u₁ * hsol₂ - (d * u₁ * v₂ ^ 2) * hlam2
  have hrel2_v : lam * v₂ * A + u₂ * B = M₂ ^ 2 * v₁ := by
    dsimp [A, B]; linear_combination v₁ * hsol₂ - (d * v₁ * v₂ ^ 2) * hlam2
  have hiff : ∀ g : ℤ, (g ∣ A ∧ g ∣ B) ↔ (g ∣ M₁ ^ 2 ∧ g ∣ M₂ ^ 2 ∧ g ∣ B) := by
    intro g
    constructor
    · rintro ⟨⟨qa, hqa⟩, ⟨qb, hqb⟩⟩
      rcases hcop₂ with ⟨c₂, d₂, hcd₂⟩
      have hgM1 : g ∣ M₁ ^ 2 := by
        refine ⟨c₂ * (u₁ * qa - d * v₁ * qb) + lam * d₂ * (v₁ * qa - u₁ * qb), ?_⟩
        have h1 : M₁ ^ 2 * u₂ = g * (u₁ * qa - d * v₁ * qb) := by
          rw [← hrel1_u, hqa, hqb]; ring
        have h2 : M₁ ^ 2 * v₂ = g * (lam * (v₁ * qa - u₁ * qb)) := by
          calc
            M₁ ^ 2 * v₂ = lam * (lam * M₁ ^ 2 * v₂) := by
              linear_combination -(M₁ ^ 2 * v₂) * hlam2
            _ = lam * (v₁ * A - u₁ * B) := by rw [← hrel1_v]
            _ = lam * (v₁ * (g * qa) - u₁ * (g * qb)) := by rw [hqa, hqb]
            _ = g * (lam * (v₁ * qa - u₁ * qb)) := by ring
        calc
          M₁ ^ 2 = M₁ ^ 2 * (c₂ * u₂ + d₂ * v₂) := by rw [hcd₂]; ring
          _ = c₂ * (M₁ ^ 2 * u₂) + d₂ * (M₁ ^ 2 * v₂) := by ring
          _ = g * (c₂ * (u₁ * qa - d * v₁ * qb) + lam * d₂ * (v₁ * qa - u₁ * qb)) := by
            rw [h1, h2]; ring
      rcases hcop₁ with ⟨c₁, d₁, hcd₁⟩
      have hgM2 : g ∣ M₂ ^ 2 := by
        refine ⟨c₁ * (u₂ * qa + lam * d * v₂ * qb) + d₁ * (lam * v₂ * qa + u₂ * qb), ?_⟩
        have h1 : M₂ ^ 2 * u₁ = g * (u₂ * qa + lam * d * v₂ * qb) := by
          rw [← hrel2_u, hqa, hqb]; ring
        have h2 : M₂ ^ 2 * v₁ = g * (lam * v₂ * qa + u₂ * qb) := by
          rw [← hrel2_v, hqa, hqb]; ring
        calc
          M₂ ^ 2 = M₂ ^ 2 * (c₁ * u₁ + d₁ * v₁) := by rw [hcd₁]; ring
          _ = c₁ * (M₂ ^ 2 * u₁) + d₁ * (M₂ ^ 2 * v₁) := by ring
          _ = g * (c₁ * (u₂ * qa + lam * d * v₂ * qb) + d₁ * (lam * v₂ * qa + u₂ * qb)) := by
            rw [h1, h2]; ring
      exact ⟨hgM1, hgM2, ⟨qb, hqb⟩⟩
    · rintro ⟨⟨q1, hq1⟩, _hgM2, ⟨qb, hqb⟩⟩
      rcases hcop₁ with ⟨c₁, d₁, hcd₁⟩
      have hgA : g ∣ A := by
        refine ⟨c₁ * (q1 * u₂ + d * v₁ * qb) + d₁ * (lam * q1 * v₂ + u₁ * qb), ?_⟩
        have h1 : u₁ * A = g * (q1 * u₂ + d * v₁ * qb) := by
          have : u₁ * A = M₁ ^ 2 * u₂ + d * v₁ * B := by linarith [hrel1_u]
          rw [this, hq1, hqb]; ring
        have h2 : v₁ * A = g * (lam * q1 * v₂ + u₁ * qb) := by
          have : v₁ * A = lam * M₁ ^ 2 * v₂ + u₁ * B := by linarith [hrel1_v]
          rw [this, hq1, hqb]; ring
        calc
          A = (c₁ * u₁ + d₁ * v₁) * A := by rw [hcd₁]; ring
          _ = c₁ * (u₁ * A) + d₁ * (v₁ * A) := by ring
          _ = g * (c₁ * (q1 * u₂ + d * v₁ * qb) + d₁ * (lam * q1 * v₂ + u₁ * qb)) := by
            rw [h1, h2]; ring
      exact ⟨hgA, ⟨qb, hqb⟩⟩
  have hAB_ne : A ≠ 0 ∨ B ≠ 0 := by
    by_contra h0
    have hA0 : A = 0 := not_ne_iff.mp (not_or.mp h0).1
    have hB0 : B = 0 := not_ne_iff.mp (not_or.mp h0).2
    rw [hA0, hB0] at hnorm
    have : (M₁ * M₂) ^ 2 = 0 := by linarith
    have hM_pos : 0 < (M₁ * M₂) ^ 2 := by positivity
    linarith
  have hdiv := div_gcd_coprime hAB_ne
  dsimp only at hdiv
  change G ∣ A ∧ G ∣ B ∧ 0 < G ∧ IsCoprime (A / G) (B / G) at hdiv
  rcases hdiv with ⟨hG_A, hG_B, hG_pos, hcop_AB⟩
  generalize hAq : A / G = Aq at hcop_AB
  generalize hBq : B / G = Bq at hcop_AB
  have hA_eq : A = G * Aq := by
    calc A = (A / G) * G := (Int.ediv_mul_cancel hG_A).symm
      _ = Aq * G := by rw [hAq]
      _ = G * Aq := mul_comm Aq G
  have hB_eq : B = G * Bq := by
    calc B = (B / G) * G := (Int.ediv_mul_cancel hG_B).symm
      _ = Bq * G := by rw [hBq]
      _ = G * Bq := mul_comm Bq G
  have hG2_dvd : G ^ 2 ∣ (M₁ * M₂) ^ 2 := by
    refine ⟨Aq ^ 2 - d * Bq ^ 2, ?_⟩
    calc
      (M₁ * M₂) ^ 2 = A ^ 2 - d * B ^ 2 := hnorm.symm
      _ = (G * Aq) ^ 2 - d * (G * Bq) ^ 2 := by rw [hA_eq, hB_eq]
      _ = G ^ 2 * (Aq ^ 2 - d * Bq ^ 2) := by ring
  have hG_dvd : G ∣ M₁ * M₂ := (Int.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hG2_dvd
  generalize hMq : (M₁ * M₂) / G = Mq
  have hM_eq : M₁ * M₂ = G * Mq := by
    calc M₁ * M₂ = ((M₁ * M₂) / G) * G := (Int.ediv_mul_cancel hG_dvd).symm
      _ = Mq * G := by rw [hMq]
      _ = G * Mq := mul_comm Mq G
  have hsol_div : Aq ^ 2 - d * Bq ^ 2 = Mq ^ 2 := by
    have hmul : G ^ 2 * (Aq ^ 2 - d * Bq ^ 2) = G ^ 2 * Mq ^ 2 := by
      calc
        G ^ 2 * (Aq ^ 2 - d * Bq ^ 2)
            = (G * Aq) ^ 2 - d * (G * Bq) ^ 2 := by ring
        _ = A ^ 2 - d * B ^ 2 := by rw [← hA_eq, ← hB_eq]
        _ = (M₁ * M₂) ^ 2 := hnorm
        _ = (G * Mq) ^ 2 := by rw [hM_eq]
        _ = G ^ 2 * Mq ^ 2 := by ring
    exact mul_left_cancel₀ (by positivity : G ^ 2 ≠ 0) hmul
  exact ⟨hiff, hG_pos, hG_dvd, hcop_AB, hsol_div⟩

/-- **Fundamental Strip Descent Lemma**:
Every coprime solution `(X, Y)` of `X^2 - (k^2 + 1) * Y^2 = M^2` (`k ≥ 2`, `M ≥ 2`) descends
under `η = (2 * k^2 + 1) + 2 * k * √(k^2 + 1)` to a coprime solution `(u₀, v₀)` satisfying
`0 < u₀`, `0 < v₀ < M`, `u₀^2 - (k^2 + 1) * v₀^2 = M^2`, and
`M^2 ∣ (X * v₀ - Y * u₀) ∨ M^2 ∣ (X * v₀ + Y * u₀)`. -/
theorem pell_fundamental_descent_aux :
    ∀ (Y_nat : ℕ) {k M X Y : ℤ},
      2 ≤ k →
      2 ≤ M →
      Y.natAbs = Y_nat →
      IsCoprime X Y →
      X ^ 2 - (k ^ 2 + 1) * Y ^ 2 = M ^ 2 →
      ∃ u₀ v₀ : ℤ,
        0 < u₀ ∧ 0 < v₀ ∧ v₀ < M ∧
        IsCoprime u₀ v₀ ∧
        u₀ ^ 2 - (k ^ 2 + 1) * v₀ ^ 2 = M ^ 2 ∧
        (M ^ 2 ∣ (X * v₀ - Y * u₀) ∨ M ^ 2 ∣ (X * v₀ + Y * u₀))
  | 0, k, M, X, Y, _hk, hM, hYnat, hcop, hsol => by
      have hY0 : Y = 0 := Int.natAbs_eq_zero.mp hYnat
      subst hY0
      have hXunit : IsUnit X := by simpa [isCoprime_zero_right] using hcop
      have hXsq : X ^ 2 = 1 := by rcases Int.isUnit_iff.mp hXunit with rfl | rfl <;> norm_num
      have : M ^ 2 = 1 := by linarith
      have : 4 ≤ M ^ 2 := by nlinarith
      linarith
  | n + 1, k, M, X, Y, hk, hM, hYnat, hcop, hsol => by
      have hYa_eq : |Y| = ((n + 1 : ℕ) : ℤ) := by
        rw [← Int.natCast_natAbs, hYnat]
      have hYa_pos : 0 < |Y| := by rw [hYa_eq]; exact_mod_cast Nat.succ_pos n
      have hsol_abs : |X| ^ 2 - (k ^ 2 + 1) * |Y| ^ 2 = M ^ 2 := by
        rw [sq_abs, sq_abs]; exact hsol
      have hXa_pos : 0 < |X| := by
        have : 0 < |X| ^ 2 := by
          have : 0 < M ^ 2 + (k ^ 2 + 1) * |Y| ^ 2 := by positivity
          linarith
        by_contra hle
        have : |X| = 0 := by linarith [abs_nonneg X]
        rw [this] at hsol_abs
        nlinarith
      have hcop_abs : IsCoprime |X| |Y| := by
        rcases le_or_gt 0 X with hX0 | hX0 <;> rcases le_or_gt 0 Y with hY0 | hY0
        · simpa [abs_of_nonneg hX0, abs_of_nonneg hY0] using hcop
        · simpa [abs_of_nonneg hX0, abs_of_neg hY0] using hcop.neg_right
        · simpa [abs_of_neg hX0, abs_of_nonneg hY0] using hcop.neg_left
        · simpa [abs_of_neg hX0, abs_of_neg hY0] using hcop.neg_left.neg_right
      rcases lt_or_ge |Y| M with hlt | hge
      · refine ⟨|X|, |Y|, hXa_pos, hYa_pos, hlt, hcop_abs, hsol_abs, ?_⟩
        rcases le_or_gt 0 X with hX0 | hX0 <;> rcases le_or_gt 0 Y with hY0 | hY0
        · left; refine ⟨0, ?_⟩; simp [abs_of_nonneg hX0, abs_of_nonneg hY0]; ring
        · right; refine ⟨0, ?_⟩; simp [abs_of_nonneg hX0, abs_of_neg hY0]; ring
        · right; refine ⟨0, ?_⟩; simp [abs_of_neg hX0, abs_of_nonneg hY0]; ring
        · left; refine ⟨0, ?_⟩; simp [abs_of_neg hX0, abs_of_neg hY0]; ring
      · let X' : ℤ := (2 * k ^ 2 + 1) * |X| - 2 * k * (k ^ 2 + 1) * |Y|
        let Y' : ℤ := (2 * k ^ 2 + 1) * |Y| - 2 * k * |X|
        have hX_gt : k * |Y| < |X| := by
          apply lt_of_sq_lt_sq_nonneg' (le_of_lt hXa_pos)
          have : |X| ^ 2 - (k * |Y|) ^ 2 = M ^ 2 + |Y| ^ 2 := by linear_combination hsol_abs
          have : 0 < M ^ 2 + |Y| ^ 2 := by positivity
          linarith
        have hX_lt : k * |X| < (k ^ 2 + 1) * |Y| := by
          apply lt_of_sq_lt_sq_nonneg' (by positivity)
          have hY2_ge : M ^ 2 ≤ |Y| ^ 2 := by nlinarith
          have hid : ((k ^ 2 + 1) * |Y|) ^ 2 - (k * |X|) ^ 2 =
              (k ^ 2 + 1) * |Y| ^ 2 - k ^ 2 * M ^ 2 := by
            linear_combination -(k ^ 2) * hsol_abs
          have : 0 < (k ^ 2 + 1) * |Y| ^ 2 - k ^ 2 * M ^ 2 := by nlinarith
          linarith
        have hY'_abs : |Y'| < |Y| := by
          rw [abs_lt]
          dsimp [Y']
          have h2k_pos : 0 < 2 * k := by omega
          have hmul1 : 2 * k * (k * |Y|) < 2 * k * |X| :=
            mul_lt_mul_of_pos_left hX_gt h2k_pos
          constructor
          · linarith
          · linarith
        have hY'_nat_lt : Y'.natAbs < n + 1 := by
          have h1 : (Y'.natAbs : ℤ) < ((n + 1 : ℕ) : ℤ) := by
            rw [Int.natCast_natAbs, ← hYa_eq]; exact hY'_abs
          exact_mod_cast h1
        have hsol' : X' ^ 2 - (k ^ 2 + 1) * Y' ^ 2 = M ^ 2 := by
          dsimp [X', Y']; linear_combination hsol_abs
        have hcop' : IsCoprime X' Y' := by
          rcases hcop_abs with ⟨a, b, hab⟩
          refine ⟨a * (2 * k ^ 2 + 1) + b * (2 * k),
            a * (2 * k * (k ^ 2 + 1)) + b * (2 * k ^ 2 + 1), ?_⟩
          dsimp [X', Y']
          linear_combination hab
        rcases pell_fundamental_descent_aux Y'.natAbs hk hM rfl hcop' hsol' with
          ⟨u₀, v₀, hu₀, hv₀, hv₀_lt, hcop₀, hsol₀, hdvd₀⟩
        have htrans_abs : M ^ 2 ∣ (|X| * v₀ - |Y| * u₀) ∨ M ^ 2 ∣ (|X| * v₀ + |Y| * u₀) := by
          have hXa_inv : |X| = (2 * k ^ 2 + 1) * X' + 2 * k * (k ^ 2 + 1) * Y' := by
            dsimp [X', Y']; ring
          have hYa_inv : |Y| = 2 * k * X' + (2 * k ^ 2 + 1) * Y' := by
            dsimp [X', Y']; ring
          rcases hdvd₀ with ⟨q, hq⟩ | ⟨q, hq⟩
          · left
            have hdot_sq : M ^ 4 ∣ (X' * u₀ - (k ^ 2 + 1) * Y' * v₀) ^ 2 := by
              have hbrah : (X' * u₀ - (k ^ 2 + 1) * Y' * v₀) ^ 2 -
                  (k ^ 2 + 1) * (X' * v₀ - Y' * u₀) ^ 2 = M ^ 4 := by
                calc
                  (X' * u₀ - (k ^ 2 + 1) * Y' * v₀) ^ 2 - (k ^ 2 + 1) * (X' * v₀ - Y' * u₀) ^ 2
                      = (X' ^ 2 - (k ^ 2 + 1) * Y' ^ 2) * (u₀ ^ 2 - (k ^ 2 + 1) * v₀ ^ 2) := by ring
                  _ = M ^ 2 * M ^ 2 := by rw [hsol', hsol₀]
                  _ = M ^ 4 := by ring
              refine ⟨1 + (k ^ 2 + 1) * q ^ 2, ?_⟩
              calc
                (X' * u₀ - (k ^ 2 + 1) * Y' * v₀) ^ 2
                    = M ^ 4 + (k ^ 2 + 1) * (X' * v₀ - Y' * u₀) ^ 2 := by linarith
                _ = M ^ 4 + (k ^ 2 + 1) * (M ^ 2 * q) ^ 2 := by rw [hq]
                _ = M ^ 4 * (1 + (k ^ 2 + 1) * q ^ 2) := by ring
            have hdot_dvd : M ^ 2 ∣ (X' * u₀ - (k ^ 2 + 1) * Y' * v₀) := by
              have hpow : (M ^ 2) ^ 2 ∣ (X' * u₀ - (k ^ 2 + 1) * Y' * v₀) ^ 2 := by
                simpa [(by ring : (M ^ 2) ^ 2 = M ^ 4)] using hdot_sq
              exact (Int.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hpow
            rcases hdot_dvd with ⟨r, hr⟩
            refine ⟨(2 * k ^ 2 + 1) * q - 2 * k * r, ?_⟩
            rw [hXa_inv, hYa_inv]
            calc
              ((2 * k ^ 2 + 1) * X' + 2 * k * (k ^ 2 + 1) * Y') * v₀ -
                  (2 * k * X' + (2 * k ^ 2 + 1) * Y') * u₀
                  = (2 * k ^ 2 + 1) * (X' * v₀ - Y' * u₀) -
                      2 * k * (X' * u₀ - (k ^ 2 + 1) * Y' * v₀) := by ring
              _ = (2 * k ^ 2 + 1) * (M ^ 2 * q) - 2 * k * (M ^ 2 * r) := by rw [hq, hr]
              _ = M ^ 2 * ((2 * k ^ 2 + 1) * q - 2 * k * r) := by ring
          · right
            have hdot_sq : M ^ 4 ∣ (X' * u₀ + (k ^ 2 + 1) * Y' * v₀) ^ 2 := by
              have hbrah : (X' * u₀ + (k ^ 2 + 1) * Y' * v₀) ^ 2 -
                  (k ^ 2 + 1) * (X' * v₀ + Y' * u₀) ^ 2 = M ^ 4 := by
                calc
                  (X' * u₀ + (k ^ 2 + 1) * Y' * v₀) ^ 2 - (k ^ 2 + 1) * (X' * v₀ + Y' * u₀) ^ 2
                      = (X' ^ 2 - (k ^ 2 + 1) * Y' ^ 2) * (u₀ ^ 2 - (k ^ 2 + 1) * v₀ ^ 2) := by ring
                  _ = M ^ 2 * M ^ 2 := by rw [hsol', hsol₀]
                  _ = M ^ 4 := by ring
              refine ⟨1 + (k ^ 2 + 1) * q ^ 2, ?_⟩
              calc
                (X' * u₀ + (k ^ 2 + 1) * Y' * v₀) ^ 2
                    = M ^ 4 + (k ^ 2 + 1) * (X' * v₀ + Y' * u₀) ^ 2 := by linarith
                _ = M ^ 4 + (k ^ 2 + 1) * (M ^ 2 * q) ^ 2 := by rw [hq]
                _ = M ^ 4 * (1 + (k ^ 2 + 1) * q ^ 2) := by ring
            have hdot_dvd : M ^ 2 ∣ (X' * u₀ + (k ^ 2 + 1) * Y' * v₀) := by
              have hpow : (M ^ 2) ^ 2 ∣ (X' * u₀ + (k ^ 2 + 1) * Y' * v₀) ^ 2 := by
                simpa [(by ring : (M ^ 2) ^ 2 = M ^ 4)] using hdot_sq
              exact (Int.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hpow
            rcases hdot_dvd with ⟨r, hr⟩
            refine ⟨(2 * k ^ 2 + 1) * q + 2 * k * r, ?_⟩
            rw [hXa_inv, hYa_inv]
            calc
              ((2 * k ^ 2 + 1) * X' + 2 * k * (k ^ 2 + 1) * Y') * v₀ +
                  (2 * k * X' + (2 * k ^ 2 + 1) * Y') * u₀
                  = (2 * k ^ 2 + 1) * (X' * v₀ + Y' * u₀) +
                      2 * k * (X' * u₀ + (k ^ 2 + 1) * Y' * v₀) := by ring
              _ = (2 * k ^ 2 + 1) * (M ^ 2 * q) + 2 * k * (M ^ 2 * r) := by rw [hq, hr]
              _ = M ^ 2 * ((2 * k ^ 2 + 1) * q + 2 * k * r) := by ring
        refine ⟨u₀, v₀, hu₀, hv₀, hv₀_lt, hcop₀, hsol₀, ?_⟩
        rcases le_or_gt 0 X with hX0 | hX0 <;> rcases le_or_gt 0 Y with hY0 | hY0
        · simpa [abs_of_nonneg hX0, abs_of_nonneg hY0] using htrans_abs
        · rcases htrans_abs with ⟨q, hq⟩ | ⟨q, hq⟩
          · right; refine ⟨q, ?_⟩; simp [abs_of_nonneg hX0, abs_of_neg hY0] at hq; linarith
          · left; refine ⟨q, ?_⟩; simp [abs_of_nonneg hX0, abs_of_neg hY0] at hq; linarith
        · rcases htrans_abs with ⟨q, hq⟩ | ⟨q, hq⟩
          · right; refine ⟨-q, ?_⟩; simp [abs_of_neg hX0, abs_of_nonneg hY0] at hq; linarith
          · left; refine ⟨-q, ?_⟩; simp [abs_of_neg hX0, abs_of_nonneg hY0] at hq; linarith
        · rcases htrans_abs with ⟨q, hq⟩ | ⟨q, hq⟩
          · left; refine ⟨-q, ?_⟩; simp [abs_of_neg hX0, abs_of_neg hY0] at hq; linarith
          · right; refine ⟨-q, ?_⟩; simp [abs_of_neg hX0, abs_of_neg hY0] at hq; linarith
termination_by Y_nat => Y_nat
decreasing_by exact hY'_nat_lt

/-- Convenient wrapper for `pell_fundamental_descent_aux`. -/
theorem pell_fundamental_descent {k M X Y : ℤ} (hk : 2 ≤ k) (hM : 2 ≤ M)
    (hcop : IsCoprime X Y) (hsol : X ^ 2 - (k ^ 2 + 1) * Y ^ 2 = M ^ 2) :
    ∃ u₀ v₀ : ℤ,
      0 < u₀ ∧ 0 < v₀ ∧ v₀ < M ∧
      IsCoprime u₀ v₀ ∧
      u₀ ^ 2 - (k ^ 2 + 1) * v₀ ^ 2 = M ^ 2 ∧
      (M ^ 2 ∣ (X * v₀ - Y * u₀) ∨ M ^ 2 ∣ (X * v₀ + Y * u₀)) :=
  pell_fundamental_descent_aux Y.natAbs hk hM rfl hcop hsol

/-- Moreover, if `M ∣ k` (`k = s * M`, `s ≥ 1`) and `(u₀, v₀)` is a fundamental solution of
`u₀^2 - (k^2 + 1) * v₀^2 = M^2` (`0 < u₀`, `0 < v₀ < M`), then either:
- `s = 1`, `M = k`, `v₀ = k - 1`, and `u₀ = k^2 - k + 1` (the boundary solution), OR
- `(s * u₀, s * v₀)` is an exceptional Dujella solution (`0 < s * v₀ < k - 1`). -/
theorem exceptional_or_boundary_of_fundamental_divisor {k s M u₀ v₀ : ℤ}
    (_hk : 2 ≤ k) (hs : 1 ≤ s) (_hM : 2 ≤ M) (hk_eq : k = s * M)
    (hu₀ : 0 < u₀) (hv₀ : 0 < v₀) (hv₀_lt : v₀ < M)
    (hsol₀ : u₀ ^ 2 - (k ^ 2 + 1) * v₀ ^ 2 = M ^ 2) :
    (s = 1 ∧ M = k ∧ v₀ = k - 1 ∧ u₀ = k ^ 2 - k + 1) ∨
      IsExceptionalDujellaSolution k (s * u₀) (s * v₀) := by
  have hy_lt_k : s * v₀ < k := by
    rw [hk_eq]
    exact mul_lt_mul_of_pos_left hv₀_lt (by omega)
  rcases eq_or_lt_of_le (show s * v₀ ≤ k - 1 by omega) with h_eq_km1 | h_lt_km1
  · left
    have hs_eq1 : s = 1 := by
      have : s * (M - v₀) = 1 := by
        calc s * (M - v₀) = s * M - s * v₀ := by ring
          _ = k - (k - 1) := by rw [← hk_eq, h_eq_km1]
          _ = 1 := by ring
      have hMv_pos : 1 ≤ M - v₀ := by omega
      nlinarith
    have hM_k : M = k := by rw [hs_eq1, one_mul] at hk_eq; exact hk_eq.symm
    have hv_km1 : v₀ = k - 1 := by rw [hs_eq1, one_mul] at h_eq_km1; exact h_eq_km1
    have hu_eq : u₀ = k ^ 2 - k + 1 := by
      have hu2 : u₀ ^ 2 = (k ^ 2 - k + 1) ^ 2 := by
        rw [hM_k, hv_km1] at hsol₀
        linarith
      have hpos2 : 0 ≤ k ^ 2 - k + 1 := by nlinarith
      nlinarith
    exact ⟨hs_eq1, hM_k, hv_km1, hu_eq⟩
  · right
    refine ⟨?_, mul_pos (by omega) hu₀, mul_pos (by omega) hv₀, h_lt_km1⟩
    unfold IsDujellaPellSolution
    rw [hk_eq] at hsol₀ ⊢
    linear_combination (s ^ 2) * hsol₀

/-- No two positive exceptional solutions `(x₁, y₁)` and `(x₂, y₂)` (`0 < y₁, y₂ < k - 1`) can
satisfy `k^2 ∣ (x₁ * y₂ + y₁ * x₂)` (conjugate Pell equivalence is impossible in `0 < y < k - 1`). -/
theorem not_dvd_cross_add_of_exceptional {k x₁ y₁ x₂ y₂ : ℤ} (hk : 2 ≤ k)
    (hexc₁ : IsExceptionalDujellaSolution k x₁ y₁)
    (hexc₂ : IsExceptionalDujellaSolution k x₂ y₂) :
    ¬ ((k ^ 2 : ℤ) ∣ (x₁ * y₂ + y₁ * x₂)) := by
  rintro ⟨V, hV⟩
  rcases hexc₁ with ⟨hsol₁, hx₁, hy₁, hy₁_lt⟩
  rcases hexc₂ with ⟨hsol₂, hx₂, hy₂, hy₂_lt⟩
  unfold IsDujellaPellSolution at hsol₁ hsol₂
  have hV_pos : 0 < V := by
    have hsum_pos : 0 < x₁ * y₂ + y₁ * x₂ := by positivity
    rw [hV] at hsum_pos
    have hk2_pos : 0 < k ^ 2 := by positivity
    by_contra hle
    have : k ^ 2 * V ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hk2_pos) (le_of_not_gt hle)
    linarith
  have hU2_dvd : (k ^ 2) ^ 2 ∣ (x₁ * x₂ + (k ^ 2 + 1) * y₁ * y₂) ^ 2 := by
    refine ⟨1 + (k ^ 2 + 1) * V ^ 2, ?_⟩
    have hbrah : (x₁ * x₂ + (k ^ 2 + 1) * y₁ * y₂) ^ 2 -
        (k ^ 2 + 1) * (x₁ * y₂ + y₁ * x₂) ^ 2 = k ^ 4 := by
      calc
        (x₁ * x₂ + (k ^ 2 + 1) * y₁ * y₂) ^ 2 - (k ^ 2 + 1) * (x₁ * y₂ + y₁ * x₂) ^ 2
            = (x₁ ^ 2 - (k ^ 2 + 1) * y₁ ^ 2) * (x₂ ^ 2 - (k ^ 2 + 1) * y₂ ^ 2) := by ring
        _ = k ^ 2 * k ^ 2 := by rw [hsol₁, hsol₂]
        _ = k ^ 4 := by ring
    calc
      (x₁ * x₂ + (k ^ 2 + 1) * y₁ * y₂) ^ 2
          = k ^ 4 + (k ^ 2 + 1) * (x₁ * y₂ + y₁ * x₂) ^ 2 := by linarith
      _ = k ^ 4 + (k ^ 2 + 1) * (k ^ 2 * V) ^ 2 := by rw [hV]
      _ = (k ^ 2) ^ 2 * (1 + (k ^ 2 + 1) * V ^ 2) := by ring
  have hU_dvd : k ^ 2 ∣ (x₁ * x₂ + (k ^ 2 + 1) * y₁ * y₂) :=
    (Int.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hU2_dvd
  rcases hU_dvd with ⟨U, hU⟩
  have hU_pos : 0 < U := by
    have : 0 < x₁ * x₂ + (k ^ 2 + 1) * y₁ * y₂ := by positivity
    rw [hU] at this
    by_contra hle
    have hk2_pos : 0 < k ^ 2 := by positivity
    have : k ^ 2 * U ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hk2_pos) (le_of_not_gt hle)
    linarith
  have hUV_pell : U ^ 2 - (k ^ 2 + 1) * V ^ 2 = 1 := by
    have hmul : k ^ 4 * (U ^ 2 - (k ^ 2 + 1) * V ^ 2) = k ^ 4 * 1 := by
      calc
        k ^ 4 * (U ^ 2 - (k ^ 2 + 1) * V ^ 2)
            = (k ^ 2 * U) ^ 2 - (k ^ 2 + 1) * (k ^ 2 * V) ^ 2 := by ring
        _ = (x₁ * x₂ + (k ^ 2 + 1) * y₁ * y₂) ^ 2 - (k ^ 2 + 1) * (x₁ * y₂ + y₁ * x₂) ^ 2 := by
            rw [← hU, ← hV]
        _ = (x₁ ^ 2 - (k ^ 2 + 1) * y₁ ^ 2) * (x₂ ^ 2 - (k ^ 2 + 1) * y₂ ^ 2) := by ring
        _ = k ^ 4 * 1 := by rw [hsol₁, hsol₂]; ring
    exact mul_left_cancel₀ (by positivity : k ^ 4 ≠ 0) hmul
  have hV_ge_2k : 2 * k ≤ V := by
    have hU_gt : k * V < U := by
      apply lt_of_sq_lt_sq_nonneg' (le_of_lt hU_pos)
      have : U ^ 2 - (k * V) ^ 2 = 1 + V ^ 2 := by linear_combination hUV_pell
      have : 0 < 1 + V ^ 2 := by positivity
      linarith
    have hU_ge : k * V + 1 ≤ U := by omega
    have : (k * V + 1) ^ 2 ≤ U ^ 2 := by nlinarith
    have : 2 * k * V + 1 ≤ 1 + V ^ 2 := by nlinarith [hUV_pell]
    nlinarith
  have hx₁_lt : x₁ < k ^ 2 - k + 1 := by
    apply lt_of_sq_lt_sq_nonneg' (by nlinarith)
    have : y₁ ^ 2 < (k - 1) ^ 2 := by nlinarith
    have hid : (k ^ 2 - k + 1) ^ 2 - x₁ ^ 2 = (k ^ 2 + 1) * ((k - 1) ^ 2 - y₁ ^ 2) := by
      linear_combination -hsol₁
    nlinarith
  have hx₂_lt : x₂ < k ^ 2 - k + 1 := by
    apply lt_of_sq_lt_sq_nonneg' (by nlinarith)
    have : y₂ ^ 2 < (k - 1) ^ 2 := by nlinarith
    have hid : (k ^ 2 - k + 1) ^ 2 - x₂ ^ 2 = (k ^ 2 + 1) * ((k - 1) ^ 2 - y₂ ^ 2) := by
      linear_combination -hsol₂
    nlinarith
  have hsum_lt : x₁ * y₂ + y₁ * x₂ < 2 * k ^ 3 := by
    have hy₁_le : y₁ ≤ k - 2 := by omega
    have hy₂_le : y₂ ≤ k - 2 := by omega
    have hx₁_le : x₁ ≤ k ^ 2 - k := by omega
    have hx₂_le : x₂ ≤ k ^ 2 - k := by omega
    have h1 : x₁ * y₂ ≤ (k ^ 2 - k) * (k - 2) :=
      mul_le_mul hx₁_le hy₂_le (by omega) (by nlinarith)
    have h2 : y₁ * x₂ ≤ (k - 2) * (k ^ 2 - k) :=
      mul_le_mul hy₁_le hx₂_le (by omega) (by omega)
    have hpoly : 2 * ((k ^ 2 - k) * (k - 2)) < 2 * k ^ 3 := by
      have : 2 * k ^ 3 - 2 * ((k ^ 2 - k) * (k - 2)) = 2 * k * (3 * k - 2) := by ring
      nlinarith
    linarith
  have hsum_ge : 2 * k ^ 3 ≤ x₁ * y₂ + y₁ * x₂ := by
    rw [hV]
    have hk2_nonneg : 0 ≤ k ^ 2 := by positivity
    calc
      2 * k ^ 3 = k ^ 2 * (2 * k) := by ring
      _ ≤ k ^ 2 * V := mul_le_mul_of_nonneg_left hV_ge_2k hk2_nonneg
  linarith

end TruthMines.Results.DujellaPellianUnicity
