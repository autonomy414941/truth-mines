module

public import TruthMines.Results.DujellaPellianUnicity.ThreeSplitUnicity

/-!
# Full Unconditional Dujella Unicity for `2 * p^m * q^n` and Baker-Free `D(-1)`-Quadruple Exclusion

This module establishes full unconditional unicity (`DujellaUnicityHolds k`, without any
coprimality hypothesis on `(x, y)`) for:

1. `k = 2^a` (`a ≥ 1`),
2. `k = p^m` (`p` odd prime, `m ≥ 1` — where in fact no exceptional solution exists),
3. `k = 2 * p^m` (`p` odd prime, `m ≥ 1`, both odd and even `m`),
4. `k = p^m * q^n` (`p, q` distinct odd primes, `m, n ≥ 1`), and
5. **The open three-prime even family `k = 2 * p^m * q^n`** (`p, q` distinct odd primes,
   `m, n ≥ 1` not both even, i.e. `k ≠ 2 * s^2`),

together with the purely elementary, Baker-free non-existence theorem for `D(-1)`-quadruples of
the form `{1, b, c, k^2 + 1}` whenever `DujellaUnicityHolds k`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.DujellaPellianUnicity

/-! ## Elementary Positive Divisor Factorization and Prime-Power Injectivity over `ℤ` -/

lemma pos_dvd_mul_coprime {a b d : ℤ} (ha : 0 < a) (_hb : 0 < b) (hcop : IsCoprime a b)
    (hd : 0 < d) (hdvd : d ∣ a * b) :
    ∃ d₁ d₂ : ℤ, 0 < d₁ ∧ 0 < d₂ ∧ d₁ ∣ a ∧ d₂ ∣ b ∧ d = d₁ * d₂ := by
  have hgcd := div_gcd_coprime (x := d) (y := a) (Or.inl (ne_of_gt hd))
  dsimp only at hgcd
  generalize hd₁_def : (Int.gcd d a : ℤ) = d₁ at hgcd
  rcases hgcd with ⟨hd₁_d, hd₁_a, hd₁_pos, hcop_quot⟩
  generalize hd₂_def : d / d₁ = d₂ at hcop_quot
  generalize ha'_def : a / d₁ = a' at hcop_quot
  have hd_eq : d = d₁ * d₂ := by
    calc d = (d / d₁) * d₁ := (Int.ediv_mul_cancel hd₁_d).symm
      _ = d₂ * d₁ := by rw [hd₂_def]
      _ = d₁ * d₂ := mul_comm d₂ d₁
  have ha_eq : a = d₁ * a' := by
    calc a = (a / d₁) * d₁ := (Int.ediv_mul_cancel hd₁_a).symm
      _ = a' * d₁ := by rw [ha'_def]
      _ = d₁ * a' := mul_comm a' d₁
  have hd₂_pos : 0 < d₂ := by
    rw [hd_eq] at hd
    by_contra hle
    have : d₁ * d₂ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hd₁_pos) (le_of_not_gt hle)
    linarith only [hd, this]
  rcases hdvd with ⟨q, hq⟩
  have hd₂_ab : d₂ ∣ a' * b := by
    refine ⟨q, ?_⟩
    apply mul_left_cancel₀ (ne_of_gt hd₁_pos)
    calc
      d₁ * (a' * b) = (d₁ * a') * b := by ring
      _ = a * b := by rw [← ha_eq]
      _ = d * q := hq
      _ = (d₁ * d₂) * q := by rw [hd_eq]
      _ = d₁ * (d₂ * q) := by ring
  have hd₂_b : d₂ ∣ b := dvd_of_isCoprime_dvd_mul hcop_quot hd₂_ab
  have h_unused : 0 < a := ha
  have h_unused2 : IsCoprime a b := hcop
  clear h_unused h_unused2
  exact ⟨d₁, d₂, hd₁_pos, hd₂_pos, hd₁_a, hd₂_b, hd_eq⟩

lemma pos_dvd_natPrime_pow {p : ℕ} (hp : Nat.Prime p) :
    ∀ (m : ℕ) {d : ℤ}, 0 < d → d ∣ (p : ℤ) ^ m → ∃ g : ℕ, g ≤ m ∧ d = (p : ℤ) ^ g
  | 0, d, hd, hdvd => by
      rw [pow_zero] at hdvd
      have hle : d ≤ 1 := Int.le_of_dvd (by norm_num) hdvd
      exact ⟨0, le_rfl, by rw [pow_zero]; omega⟩
  | m + 1, d, hd, hdvd => by
      have hp2 : 2 ≤ (p : ℤ) := by exact_mod_cast hp.two_le
      by_cases hpd : (p : ℤ) ∣ d
      · rcases hpd with ⟨d', hd'⟩
        have hd'_pos : 0 < d' := by
          rw [hd'] at hd
          by_contra hle
          have : (p : ℤ) * d' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (le_of_not_gt hle)
          linarith only [hd, this]
        rcases hdvd with ⟨q, hq⟩
        have hd'_dvd : d' ∣ (p : ℤ) ^ m := by
          refine ⟨q, ?_⟩
          apply mul_left_cancel₀ (by omega : (p : ℤ) ≠ 0)
          calc
            (p : ℤ) * (p : ℤ) ^ m = (p : ℤ) ^ (m + 1) := by rw [pow_succ']
            _ = d * q := hq
            _ = (p : ℤ) * (d' * q) := by rw [hd']; ring
        rcases pos_dvd_natPrime_pow hp m hd'_pos hd'_dvd with ⟨g, hg_le, hd'_eq⟩
        exact ⟨g + 1, Nat.succ_le_succ hg_le, by rw [hd', hd'_eq, pow_succ']⟩
      · have hcop : IsCoprime d ((p : ℤ) ^ (m + 1)) :=
          (isCoprime_natPrime_of_not_dvd hp hpd).symm.pow_right
        have hd1 : d ∣ (1 : ℤ) :=
          dvd_of_isCoprime_dvd_mul hcop (by simpa only [mul_one] using hdvd)
        have hle : d ≤ 1 := Int.le_of_dvd (by norm_num) hd1
        exact ⟨0, Nat.zero_le _, by rw [pow_zero]; omega⟩

lemma natPrime_pow_inj {p a b : ℕ} (hp : Nat.Prime p) (h : (p : ℤ) ^ a = (p : ℤ) ^ b) :
    a = b := by
  have hp1 : 1 < (p : ℤ) := by
    have : 2 ≤ (p : ℤ) := by exact_mod_cast hp.two_le
    omega
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · have := pow_lt_pow_right₀ hp1 hlt
    linarith
  · rfl
  · have := pow_lt_pow_right₀ hp1 hgt
    linarith

lemma eq_pow_of_coprime_mul_eq {p a b : ℕ} {A B : ℤ} (hp : Nat.Prime p)
    (hA : IsCoprime (p : ℤ) A) (hB : IsCoprime (p : ℤ) B)
    (_hA_pos : 0 < A) (_hB_pos : 0 < B)
    (heq : (p : ℤ) ^ a * A = (p : ℤ) ^ b * B) :
    a = b ∧ A = B := by
  have hp_pos : 0 < (p : ℤ) := by
    have : 2 ≤ (p : ℤ) := by exact_mod_cast hp.two_le
    omega
  have hdvd1 : (p : ℤ) ^ a ∣ (p : ℤ) ^ b :=
    dvd_of_isCoprime_dvd_mul hB.pow_left ⟨A, by linarith⟩
  have hdvd2 : (p : ℤ) ^ b ∣ (p : ℤ) ^ a :=
    dvd_of_isCoprime_dvd_mul hA.pow_left ⟨B, by linarith⟩
  have hle1 : (p : ℤ) ^ a ≤ (p : ℤ) ^ b := Int.le_of_dvd (by positivity) hdvd1
  have hle2 : (p : ℤ) ^ b ≤ (p : ℤ) ^ a := Int.le_of_dvd (by positivity) hdvd2
  have hpow_eq : (p : ℤ) ^ a = (p : ℤ) ^ b := le_antisymm hle1 hle2
  have hab : a = b := natPrime_pow_inj hp hpow_eq
  subst hab
  have hAB : A = B := mul_left_cancel₀ (by positivity : (p : ℤ) ^ a ≠ 0) heq
  exact ⟨rfl, hAB⟩

/-- Canonical reduced primitive solution attached to an exceptional Dujella solution `(x, y)` via
`s = (Int.gcd x y : ℤ)`. -/
def canonicalReducedSolution {k x y : ℤ}
    (hexc : IsExceptionalDujellaSolution k x y) : ReducedDujellaSolution k x y := by
  have hsol_xy := hexc.1
  have hx_pos := hexc.2.1
  have hy_pos := hexc.2.2.1
  have hy_lt := hexc.2.2.2
  unfold IsDujellaPellSolution at hsol_xy
  let s : ℤ := (Int.gcd x y : ℤ)
  have hgcd := div_gcd_coprime (x := x) (y := y) (Or.inl (ne_of_gt hx_pos))
  dsimp only at hgcd
  change s ∣ x ∧ s ∣ y ∧ 0 < s ∧ IsCoprime (x / s) (y / s) at hgcd
  rcases hgcd with ⟨hs_x, hs_y, hs_pos, hcop_uv⟩
  let u : ℤ := x / s
  let v : ℤ := y / s
  have hx_eq : x = s * u := by
    dsimp [u]; rw [mul_comm]; exact (Int.ediv_mul_cancel hs_x).symm
  have hy_eq : y = s * v := by
    dsimp [v]; rw [mul_comm]; exact (Int.ediv_mul_cancel hs_y).symm
  have hs_sq_dvd : s ^ 2 ∣ k ^ 2 := ⟨u ^ 2 - (k ^ 2 + 1) * v ^ 2, by
    calc k ^ 2 = x ^ 2 - (k ^ 2 + 1) * y ^ 2 := hsol_xy.symm
      _ = (s * u) ^ 2 - (k ^ 2 + 1) * (s * v) ^ 2 := by rw [hx_eq, hy_eq]
      _ = s ^ 2 * (u ^ 2 - (k ^ 2 + 1) * v ^ 2) := by ring⟩
  have hs_dvd_k : s ∣ k := (Int.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hs_sq_dvd
  let k₁ : ℤ := k / s
  have hk_eq : k = s * k₁ := by
    dsimp [k₁]; rw [mul_comm]; exact (Int.ediv_mul_cancel hs_dvd_k).symm
  have hu_pos : 0 < u := by
    by_contra hle
    have : x ≤ 0 := by rw [hx_eq]; exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hs_pos) (by omega)
    linarith only [hx_pos, this]
  have hv_pos : 0 < v := by
    by_contra hle
    have : y ≤ 0 := by rw [hy_eq]; exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hs_pos) (by omega)
    linarith only [hy_pos, this]
  have hv_lt : v < k₁ := by
    by_contra hge
    have : k ≤ y := by
      rw [hk_eq, hy_eq]
      exact mul_le_mul_of_nonneg_left (le_of_not_gt hge) (le_of_lt hs_pos)
    omega
  have hsol_uv : u ^ 2 - (k ^ 2 + 1) * v ^ 2 = k₁ ^ 2 := by
    apply mul_left_cancel₀ (by positivity : s ^ 2 ≠ 0)
    calc
      s ^ 2 * (u ^ 2 - (k ^ 2 + 1) * v ^ 2) = x ^ 2 - (k ^ 2 + 1) * y ^ 2 := by
        rw [hx_eq, hy_eq]; ring
      _ = k ^ 2 := hsol_xy
      _ = s ^ 2 * k₁ ^ 2 := by rw [hk_eq]; ring
  have hcop_vk : IsCoprime v k₁ := by
    rcases (hcop_uv.pow_left : IsCoprime (u ^ 2) v) with ⟨a, b, hab⟩
    refine ⟨a * (k ^ 2 + 1) * v + b, a * k₁, ?_⟩
    have hu2 : u ^ 2 = k₁ ^ 2 + (k ^ 2 + 1) * v ^ 2 := by linarith only [hsol_uv]
    calc
      (a * (k ^ 2 + 1) * v + b) * v + a * k₁ * k₁
          = a * (k₁ ^ 2 + (k ^ 2 + 1) * v ^ 2) + b * v := by ring
      _ = a * u ^ 2 + b * v := by rw [← hu2]
      _ = 1 := hab
  have hcop_uk : IsCoprime u k₁ := by
    have hd_k1 : IsCoprime (k ^ 2 + 1) k₁ := ⟨1, -(s ^ 2 * k₁), by rw [hk_eq]; ring⟩
    have hdv_k1 : IsCoprime ((k ^ 2 + 1) * v ^ 2) k₁ :=
      IsCoprime.mul_left hd_k1 hcop_vk.pow_left
    rcases hdv_k1 with ⟨a, b, hab⟩
    refine ⟨a * u, b - a * k₁, ?_⟩
    have hdv : (k ^ 2 + 1) * v ^ 2 = u ^ 2 - k₁ ^ 2 := by linarith only [hsol_uv]
    calc
      a * u * u + (b - a * k₁) * k₁ = a * (u ^ 2 - k₁ ^ 2) + b * k₁ := by ring
      _ = a * ((k ^ 2 + 1) * v ^ 2) + b * k₁ := by rw [← hdv]
      _ = 1 := hab
  exact
    { s := s
      k₁ := k₁
      u := u
      v := v
      hs_pos := hs_pos
      hk₁_ge := by omega
      hu_pos := hu_pos
      hv_pos := hv_pos
      hv_lt := hv_lt
      hk_eq := hk_eq
      hx_eq := hx_eq
      hy_eq := hy_eq
      hcop_uv := hcop_uv
      hcop_uk := hcop_uk
      hcop_vk := hcop_vk
      hsol := hsol_uv }

/-! ## Complete Unicity for `k = 2^a`, `k = p^m`, and `k = 2 * p^m` -/

private lemma eq_of_two_mul_sq_form {k x₁ y₁ x₂ y₂ : ℤ}
    (hy₁ : 0 < y₁) (hy₂ : 0 < y₂)
    (hf₁ : k = 2 * y₁ ^ 2 ∧ x₁ = y₁ * (k + 1))
    (hf₂ : k = 2 * y₂ ^ 2 ∧ x₂ = y₂ * (k + 1)) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have hy_sq : y₁ ^ 2 = y₂ ^ 2 := by linarith only [hf₁.1, hf₂.1]
  have hy_eq : y₁ = y₂ := by
    have : (y₁ - y₂) * (y₁ + y₂) = 0 := by linarith only [hy_sq]
    rcases mul_eq_zero.mp this with h1 | h2 <;> omega
  exact ⟨by rw [hf₁.2, hf₂.2, hy_eq], hy_eq⟩

/-- **Full Unicity for `k = 2^a` (`a ≥ 1`)**:
Every power of two `k = 2^a` (`a ≥ 1`) satisfies `DujellaUnicityHolds (2^a)`. -/
theorem dujella_unicity_two_pow {a : ℕ} (ha : 1 ≤ a) :
    DujellaUnicityHolds ((2 : ℤ) ^ a) := by
  let k : ℤ := (2 : ℤ) ^ a
  have hk_ge2 : 2 ≤ k := by
    rcases Nat.exists_eq_add_of_le ha with ⟨a', rfl⟩
    dsimp [k]; rw [pow_add, pow_one]
    have : 1 ≤ (2 : ℤ) ^ a' := one_le_pow₀ (by norm_num)
    linarith
  have unique_form : ∀ {x y : ℤ}, IsExceptionalDujellaSolution k x y →
      k = 2 * y ^ 2 ∧ x = y * (k + 1) := by
    intro x y hexc
    let R := canonicalReducedSolution hexc
    have h2le := two_mul_le_sq_reduced_level hk_ge2 R
    rcases eq_or_lt_of_le h2le.1 with heq_2k | hgt_2k
    · rcases h2le.2 heq_2k.symm with ⟨hv1, hu_eq, hk_2s2, _⟩
      have hy_s : y = R.s := by have h := R.hy_eq; rw [hv1, mul_one] at h; exact h
      have hx_s : x = y * (k + 1) := by have h := R.hx_eq; rw [hu_eq, ← hy_s] at h; exact h
      have hk_y : k = 2 * y ^ 2 := by have h := hk_2s2; rw [← hy_s] at h; exact h
      exact ⟨hk_y, hx_s⟩
    · exfalso
      rcases pos_dvd_natPrime_pow Nat.prime_two a (d := R.k₁) (by linarith [R.hk₁_ge])
        ⟨R.s, by linear_combination R.hk_eq⟩ with ⟨f, hf_le, hk1_eq0⟩
      have hk1_eq : R.k₁ = (2 : ℤ) ^ f := by push_cast at hk1_eq0; exact hk1_eq0
      have hf_ge1 : 1 ≤ f := by
        by_contra h0
        have hf0 : f = 0 := by omega
        have : R.k₁ = 1 := by rw [hk1_eq, hf0, pow_zero]
        linarith [R.hk₁_ge]
      have h2_k1 : (2 : ℤ) ∣ R.k₁ := by
        rcases Nat.exists_eq_add_of_le hf_ge1 with ⟨f', rfl⟩
        rw [hk1_eq, pow_add, pow_one]; exact ⟨(2 : ℤ) ^ f', rfl⟩
      have hu_odd : IsCoprime R.u (2 : ℤ) := isCoprime_of_dvd_right R.hcop_uk h2_k1
      have hv_odd : IsCoprime R.v (2 : ℤ) := isCoprime_of_dvd_right R.hcop_vk h2_k1
      rcases eq_or_lt_of_le hf_le with rfl | hf_lt
      · have hs1 : R.s = 1 := by
          apply mul_right_cancel₀ (by linarith [R.hk₁_ge] : R.k₁ ≠ 0)
          have h1 : R.s * R.k₁ = (2 : ℤ) ^ f := R.hk_eq.symm
          linarith [hk1_eq]
        have hs_odd : IsCoprime R.s (2 : ℤ) := by rw [hs1]; exact ⟨1, 0, by norm_num⟩
        have hm_odd : IsCoprime (1 : ℤ) (2 : ℤ) := ⟨1, 0, by norm_num⟩
        rcases two_pow_sign_split hf_ge1 hs_odd hm_odd
          (by rw [hk1_eq, mul_one]) R.hk_eq hu_odd hv_odd R.hsol with hsub | hadd
        · rw [← hk1_eq] at hsub
          exact not_sq_dvd_sub_or_add hk_ge2 hexc R (Or.inl rfl) (by simpa using hsub)
        · rw [← hk1_eq] at hadd
          exact not_sq_dvd_sub_or_add hk_ge2 hexc R (Or.inr rfl)
            (by simpa [sub_eq_add_neg] using hadd)
      · have hf_ge2 : 2 ≤ f := by
          by_contra hlt2
          have hf1 : f = 1 := by omega
          have hk1_2 : R.k₁ = 2 := by rw [hk1_eq, hf1, pow_one]
          rw [hk1_2] at hgt_2k
          omega
        rcases Nat.exists_eq_add_of_le hf_ge2 with ⟨f', rfl⟩
        let m₁ : ℤ := (2 : ℤ) ^ (1 + f')
        have hk1_2m : R.k₁ = 2 * m₁ := by
          dsimp [m₁]; rw [hk1_eq, show 2 + f' = 1 + (1 + f') by omega, pow_add, pow_one]
        rcases odd_of_isCoprime_two hu_odd with ⟨qu, hqu⟩
        rcases odd_of_isCoprime_two hv_odd with ⟨qv, hqv⟩
        let ah : ℤ := qu - qv
        let bh : ℤ := qu + qv + 1
        have huv_sub : R.u - R.v = 2 * ah := by dsimp [ah]; rw [hqu, hqv]; ring
        have huv_add : R.u + R.v = 2 * bh := by dsimp [bh]; rw [hqu, hqv]; ring
        have hdvd_m1 : m₁ ^ 2 ∣ ah * bh := by
          refine ⟨1 + R.s ^ 2 * R.v ^ 2, ?_⟩
          have hmul : 4 * (ah * bh) = 4 * (m₁ ^ 2 * (1 + R.s ^ 2 * R.v ^ 2)) := by
            calc
              4 * (ah * bh) = (2 * ah) * (2 * bh) := by ring
              _ = (R.u - R.v) * (R.u + R.v) := by rw [← huv_sub, ← huv_add]
              _ = R.u ^ 2 - R.v ^ 2 := by ring
              _ = R.k₁ ^ 2 + (R.s * R.k₁) ^ 2 * R.v ^ 2 := by
                  have h1 := R.hsol; have h2 := R.hk_eq
                  linear_combination h1 + ((k + R.s * R.k₁) * R.v ^ 2) * h2
              _ = 4 * (m₁ ^ 2 * (1 + R.s ^ 2 * R.v ^ 2)) := by rw [hk1_2m]; ring
          exact mul_left_cancel₀ (by norm_num) hmul
        rcases Int.even_or_odd ah with ⟨r, hr⟩ | ⟨r, hr⟩
        · have hbh_odd : bh = 2 * (qu - r) + 1 := by
            have : ah + bh = 2 * qu + 1 := by dsimp [ah, bh]; ring
            linarith
          have hcop_bh : IsCoprime (m₁ ^ 2) bh := by
            dsimp [m₁]
            have h2_bh : IsCoprime (2 : ℤ) bh := ⟨-(qu - r), 1, by rw [hbh_odd]; ring⟩
            exact h2_bh.pow_left.pow_left
          rcases dvd_of_isCoprime_dvd_mul hcop_bh (by simpa [mul_comm] using hdvd_m1) with ⟨qa, hqa⟩
          exact not_half_sq_dvd_sub_or_add hk_ge2 hexc R hk1_2m hgt_2k (Or.inl rfl)
            ⟨qa, by rw [one_mul, huv_sub, hqa]; ring⟩
        · have hcop_ah : IsCoprime (m₁ ^ 2) ah := by
            dsimp [m₁]
            have h2_ah : IsCoprime (2 : ℤ) ah := ⟨-r, 1, by rw [hr]; ring⟩
            exact h2_ah.pow_left.pow_left
          rcases dvd_of_isCoprime_dvd_mul hcop_ah hdvd_m1 with ⟨qb, hqb⟩
          exact not_half_sq_dvd_sub_or_add hk_ge2 hexc R hk1_2m hgt_2k (Or.inr rfl)
            ⟨qb, by rw [neg_one_mul, sub_neg_eq_add, huv_add, hqb]; ring⟩
  intro x₁ y₁ x₂ y₂ hexc₁ hexc₂
  exact eq_of_two_mul_sq_form hexc₁.2.2.1 hexc₂.2.2.1 (unique_form hexc₁) (unique_form hexc₂)

/-- **Non-Existence of Exceptional Solutions for `k = p^m` (`p` Odd Prime, `m ≥ 1`)**:
When `k = p^m` is an odd prime power, `x^2 - (k^2 + 1) * y^2 = k^2` has NO integer solutions in
Dujella's strip `0 < y < k - 1`. -/
theorem no_exceptional_dujella_odd_prime_pow {p m : ℕ}
    (hp : Nat.Prime p) (hp_odd : p ≠ 2) (hm : 1 ≤ m) (x y : ℤ) :
    ¬ IsExceptionalDujellaSolution ((p : ℤ) ^ m) x y := by
  intro hexc
  let k : ℤ := (p : ℤ) ^ m
  have hk_ge2 : 2 ≤ k :=
    two_le_of_isPrimePowerFactor ⟨p, m, hp, hm, rfl⟩
  let R := canonicalReducedSolution hexc
  rcases pos_dvd_natPrime_pow hp m (d := R.k₁) (by linarith [R.hk₁_ge])
    ⟨R.s, by linear_combination R.hk_eq⟩ with ⟨g, _hg_le, hk1_eq⟩
  have hg_ge1 : 1 ≤ g := by
    by_contra h0
    have hg0 : g = 0 := by omega
    have : R.k₁ = 1 := by rw [hk1_eq, hg0, pow_zero]
    linarith [R.hk₁_ge]
  have hp_k1 : (p : ℤ) ∣ R.k₁ := by
    rcases Nat.exists_eq_add_of_le hg_ge1 with ⟨g', rfl⟩
    rw [hk1_eq, pow_add, pow_one]; exact ⟨(p : ℤ) ^ g', rfl⟩
  have hcop_up : IsCoprime R.u (p : ℤ) := isCoprime_of_dvd_right R.hcop_uk hp_k1
  have hdvd_diff : ((p : ℤ) ^ g) ^ 2 ∣ (R.u ^ 2 - R.v ^ 2) := by
    refine ⟨1 + R.s ^ 2 * R.v ^ 2, ?_⟩
    have h1 : R.u ^ 2 - R.v ^ 2 = R.k₁ ^ 2 + (R.s * R.k₁) ^ 2 * R.v ^ 2 := by
      linear_combination R.hsol + ((k + R.s * R.k₁) * R.v ^ 2) * R.hk_eq
    rw [h1, hk1_eq]; ring
  rcases odd_prime_pow_sign_split hp hp_odd g hcop_up hdvd_diff with hsub | hadd
  · rw [← hk1_eq] at hsub
    exact not_sq_dvd_sub_or_add hk_ge2 hexc R (Or.inl rfl) (by simpa using hsub)
  · rw [← hk1_eq] at hadd
    exact not_sq_dvd_sub_or_add hk_ge2 hexc R (Or.inr rfl)
      (by simpa [sub_eq_add_neg] using hadd)

/-- **Full Unicity for `k = p^m` (`p` Odd Prime, `m ≥ 1`)**. -/
theorem dujella_unicity_odd_prime_pow {p m : ℕ}
    (hp : Nat.Prime p) (hp_odd : p ≠ 2) (hm : 1 ≤ m) :
    DujellaUnicityHolds ((p : ℤ) ^ m) := by
  intro x₁ y₁ _x₂ _y₂ hexc₁ _hexc₂
  exact False.elim (no_exceptional_dujella_odd_prime_pow hp hp_odd hm x₁ y₁ hexc₁)

/-- **Full Unicity for `k = 2 * p^m` (`p` Odd Prime, `m ≥ 1`, Both Odd and Even `m`)**
(elementary Baker-free proof of Filipin–Fujita–Mignotte 2012 Theorem 1.2 for `k = 2 * p^m`). -/
theorem dujella_unicity_two_mul_odd_prime_pow {p m : ℕ}
    (hp : Nat.Prime p) (hp_odd : p ≠ 2) (hm : 1 ≤ m) :
    DujellaUnicityHolds (2 * (p : ℤ) ^ m) := by
  let k : ℤ := 2 * (p : ℤ) ^ m
  have hpm_ge3 : 3 ≤ (p : ℤ) ^ m := by
    rcases Nat.exists_eq_add_of_le hm with ⟨m', rfl⟩
    rw [pow_add, pow_one]
    have hp3 : 3 ≤ (p : ℤ) := by
      have := hp.two_le; omega
    have hpm' : 1 ≤ (p : ℤ) ^ m' := one_le_pow₀ (by omega)
    nlinarith
  have hk_ge6 : 6 ≤ k := by dsimp [k]; omega
  have unique_form : ∀ {x y : ℤ}, IsExceptionalDujellaSolution k x y →
      k = 2 * y ^ 2 ∧ x = y * (k + 1) := by
    intro x y hexc
    let R := canonicalReducedSolution hexc
    have h2le := two_mul_le_sq_reduced_level (by omega) R
    rcases eq_or_lt_of_le h2le.1 with heq_2k | hgt_2k
    · rcases h2le.2 heq_2k.symm with ⟨hv1, hu_eq, hk_2s2, _⟩
      have hy_s : y = R.s := by have h := R.hy_eq; rw [hv1, mul_one] at h; exact h
      have hx_s : x = y * (k + 1) := by have h := R.hx_eq; rw [hu_eq, ← hy_s] at h; exact h
      have hk_y : k = 2 * y ^ 2 := by have h := hk_2s2; rw [← hy_s] at h; exact h
      exact ⟨hk_y, hx_s⟩
    · exfalso
      have hcop_2p : IsCoprime (2 : ℤ) ((p : ℤ) ^ m) := by
        simpa using isCoprime_pow_of_distinct_natPrime Nat.prime_two hp (Ne.symm hp_odd) 1 m
      rcases pos_dvd_mul_coprime (a := 2) (b := (p : ℤ) ^ m) (d := R.k₁)
        (by norm_num) (by omega) hcop_2p (by linarith [R.hk₁_ge])
        ⟨R.s, by linear_combination R.hk_eq⟩ with ⟨d₁, d₂, hd₁_p, hd₂_p, hd₁_2, hd₂_pm, hk1_d⟩
      rcases pos_dvd_natPrime_pow Nat.prime_two 1 (d := d₁) hd₁_p (by simpa using hd₁_2) with ⟨f, hf_le, hd₁_eq0⟩
      have hd₁_eq : d₁ = (2 : ℤ) ^ f := by push_cast at hd₁_eq0; exact hd₁_eq0
      rcases pos_dvd_natPrime_pow hp m hd₂_p hd₂_pm with ⟨g, _hg_le, hd₂_eq⟩
      have hg_ge1 : 1 ≤ g := by
        by_contra hg0
        have : g = 0 := by omega
        have hk1_le2 : R.k₁ ≤ 2 := by
          rw [hk1_d, hd₁_eq, hd₂_eq, this, pow_zero, mul_one]
          have : f = 0 ∨ f = 1 := by omega
          rcases this with rfl | rfl <;> norm_num
        have : R.k₁ ^ 2 ≤ 4 := by nlinarith [R.hk₁_ge]
        linarith
      have hp_k1 : (p : ℤ) ∣ R.k₁ := by
        rcases Nat.exists_eq_add_of_le hg_ge1 with ⟨g', rfl⟩
        rw [hk1_d, hd₂_eq, pow_add, pow_one]
        exact ⟨d₁ * (p : ℤ) ^ g', by ring⟩
      have hcop_up : IsCoprime R.u (p : ℤ) := isCoprime_of_dvd_right R.hcop_uk hp_k1
      have hdvd_pg : ((p : ℤ) ^ g) ^ 2 ∣ (R.u ^ 2 - R.v ^ 2) := by
        refine ⟨d₁ ^ 2 * (1 + R.s ^ 2 * R.v ^ 2), ?_⟩
        have h1 : R.u ^ 2 - R.v ^ 2 = R.k₁ ^ 2 + (R.s * R.k₁) ^ 2 * R.v ^ 2 := by
          linear_combination R.hsol + ((k + R.s * R.k₁) * R.v ^ 2) * R.hk_eq
        rw [h1, hk1_d, hd₂_eq]; ring
      have hsplit_p : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ((p : ℤ) ^ g) ^ 2 ∣ (R.u - ε * R.v) := by
        rcases odd_prime_pow_sign_split hp hp_odd g hcop_up hdvd_pg with hsub | hadd
        · exact ⟨1, Or.inl rfl, by simpa using hsub⟩
        · exact ⟨-1, Or.inr rfl, by simpa using hadd⟩
      rcases hsplit_p with ⟨ε, hε, hd_eps⟩
      have hf_cases : f = 0 ∨ f = 1 := by omega
      rcases hf_cases with rfl | rfl
      · have hk1_pg : R.k₁ = (p : ℤ) ^ g := by rw [hk1_d, hd₁_eq, hd₂_eq, pow_zero, one_mul]
        exact not_sq_dvd_sub_or_add (by omega) hexc R hε (by simpa [hk1_pg] using hd_eps)
      · have hk1_2pg : R.k₁ = 2 * (p : ℤ) ^ g := by rw [hk1_d, hd₁_eq, hd₂_eq, pow_one]
        have h2_k1 : (2 : ℤ) ∣ R.k₁ := ⟨(p : ℤ) ^ g, hk1_2pg⟩
        have hu_odd : IsCoprime R.u (2 : ℤ) := isCoprime_of_dvd_right R.hcop_uk h2_k1
        have hv_odd : IsCoprime R.v (2 : ℤ) := isCoprime_of_dvd_right R.hcop_vk h2_k1
        rcases odd_of_isCoprime_two hu_odd with ⟨qu, hqu⟩
        rcases odd_of_isCoprime_two hv_odd with ⟨qv, hqv⟩
        have h2_eps : (2 : ℤ) ∣ (R.u - ε * R.v) := by
          rcases hε with rfl | rfl
          · exact ⟨qu - qv, by rw [hqu, hqv]; ring⟩
          · exact ⟨qu + qv + 1, by rw [hqu, hqv]; ring⟩
        have hcop_2pg2 : IsCoprime (2 : ℤ) (((p : ℤ) ^ g) ^ 2) := by
          have h := isCoprime_pow_of_distinct_natPrime Nat.prime_two hp (Ne.symm hp_odd) 1 g
          have h' : IsCoprime (2 : ℤ) ((p : ℤ) ^ g) := by simpa using h
          exact h'.pow_right
        have h2pg2_dvd := mul_dvd_of_isCoprime hcop_2pg2 h2_eps hd_eps
        exact not_half_sq_dvd_sub_or_add (by omega) hexc R hk1_2pg hgt_2k hε h2pg2_dvd
  intro x₁ y₁ x₂ y₂ hexc₁ hexc₂
  exact eq_of_two_mul_sq_form hexc₁.2.2.1 hexc₂.2.2.1 (unique_form hexc₁) (unique_form hexc₂)

/-! ## Unified Full Unicity for `k = p^m * q^n` and `k = 2 * p^m * q^n` (`¬(Even m ∧ Even n)`) -/

private lemma pos_dvd_two_odd_primes {p q f_max m n : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hp_odd : p ≠ 2) (hq_odd : q ≠ 2) (hpq : p ≠ q)
    {d : ℤ} (hd : 0 < d) (hdvd : d ∣ (2 : ℤ) ^ f_max * (p : ℤ) ^ m * (q : ℤ) ^ n) :
    ∃ f g h : ℕ, f ≤ f_max ∧ g ≤ m ∧ h ≤ n ∧
      d = (2 : ℤ) ^ f * (p : ℤ) ^ g * (q : ℤ) ^ h := by
  have hp_pos : 0 < (p : ℤ) ^ m := by
    have : 2 ≤ (p : ℤ) := by exact_mod_cast hp.two_le
    positivity
  have hq_pos : 0 < (q : ℤ) ^ n := by
    have : 2 ≤ (q : ℤ) := by exact_mod_cast hq.two_le
    positivity
  have hcop_2p := isCoprime_pow_of_distinct_natPrime Nat.prime_two hp (Ne.symm hp_odd) f_max m
  have hcop_2q := isCoprime_pow_of_distinct_natPrime Nat.prime_two hq (Ne.symm hq_odd) f_max n
  have hcop_pq := isCoprime_pow_of_distinct_natPrime hp hq hpq m n
  have hcop_2p_q : IsCoprime ((2 : ℤ) ^ f_max * (p : ℤ) ^ m) ((q : ℤ) ^ n) :=
    IsCoprime.mul_left hcop_2q hcop_pq
  rcases pos_dvd_mul_coprime (by positivity) hq_pos hcop_2p_q hd hdvd with
    ⟨d12, d3, hd12_p, hd3_p, hd12_dvd, hd3_dvd, hd_eq1⟩
  rcases pos_dvd_mul_coprime (by positivity) hp_pos hcop_2p hd12_p hd12_dvd with
    ⟨d1, d2, hd1_p, hd2_p, hd1_dvd, hd2_dvd, hd12_eq⟩
  rcases pos_dvd_natPrime_pow Nat.prime_two f_max (d := d1) hd1_p
    (by push_cast; exact hd1_dvd) with ⟨f, hf, hd1_eq⟩
  rcases pos_dvd_natPrime_pow hp m (d := d2) hd2_p hd2_dvd with ⟨g, hg, rfl⟩
  rcases pos_dvd_natPrime_pow hq n (d := d3) hd3_p hd3_dvd with ⟨h, hh, rfl⟩
  push_cast at hd1_eq
  exact ⟨f, g, h, hf, hg, hh, by rw [hd_eq1, hd12_eq, hd1_eq]⟩

private lemma two_odd_primes_triple_inj {p q f₁ g₁ h₁ f₂ g₂ h₂ : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hp_odd : p ≠ 2) (hq_odd : q ≠ 2) (hpq : p ≠ q)
    (heq : (2 : ℤ) ^ f₁ * (p : ℤ) ^ g₁ * (q : ℤ) ^ h₁ =
           (2 : ℤ) ^ f₂ * (p : ℤ) ^ g₂ * (q : ℤ) ^ h₂) :
    f₁ = f₂ ∧ g₁ = g₂ ∧ h₁ = h₂ := by
  have hp_ge2 : 2 ≤ (p : ℤ) := by exact_mod_cast hp.two_le
  have hq_ge2 : 2 ≤ (q : ℤ) := by exact_mod_cast hq.two_le
  have hcop2_1 : IsCoprime (2 : ℤ) ((p : ℤ) ^ g₁ * (q : ℤ) ^ h₁) :=
    IsCoprime.mul_right
      (by simpa using isCoprime_pow_of_distinct_natPrime Nat.prime_two hp (Ne.symm hp_odd) 1 g₁)
      (by simpa using isCoprime_pow_of_distinct_natPrime Nat.prime_two hq (Ne.symm hq_odd) 1 h₁)
  have hcop2_2 : IsCoprime (2 : ℤ) ((p : ℤ) ^ g₂ * (q : ℤ) ^ h₂) :=
    IsCoprime.mul_right
      (by simpa using isCoprime_pow_of_distinct_natPrime Nat.prime_two hp (Ne.symm hp_odd) 1 g₂)
      (by simpa using isCoprime_pow_of_distinct_natPrime Nat.prime_two hq (Ne.symm hq_odd) 1 h₂)
  rcases eq_pow_of_coprime_mul_eq (a := f₁) (b := f₂) Nat.prime_two hcop2_1 hcop2_2
    (by positivity) (by positivity) (by push_cast; linear_combination heq) with ⟨hf, h_pq⟩
  have hcopp_1 : IsCoprime (p : ℤ) ((q : ℤ) ^ h₁) := by
    simpa using isCoprime_pow_of_distinct_natPrime hp hq hpq 1 h₁
  have hcopp_2 : IsCoprime (p : ℤ) ((q : ℤ) ^ h₂) := by
    simpa using isCoprime_pow_of_distinct_natPrime hp hq hpq 1 h₂
  rcases eq_pow_of_coprime_mul_eq hp hcopp_1 hcopp_2 (by positivity) (by positivity) h_pq
    with ⟨hg, h_q⟩
  exact ⟨hf, hg, natPrime_pow_inj hq h_q⟩

private lemma not_two_mul_sq_two_odd_primes {p q f_max m n : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hp_odd : p ≠ 2) (hq_odd : q ≠ 2) (hpq : p ≠ q)
    (hf_max : f_max ≤ 1)
    (hnot_even : ¬ (f_max = 1 ∧ Even m ∧ Even n))
    (s : ℤ) (hs : 0 < s) :
    (2 : ℤ) ^ f_max * (p : ℤ) ^ m * (q : ℤ) ^ n ≠ 2 * s ^ 2 := by
  intro heq
  have hf_cases : f_max = 0 ∨ f_max = 1 := by omega
  rcases hf_cases with rfl | rfl
  · rw [pow_zero, one_mul] at heq
    have hcop2 : IsCoprime (2 : ℤ) ((p : ℤ) ^ m * (q : ℤ) ^ n) :=
      IsCoprime.mul_right
        (by simpa using isCoprime_pow_of_distinct_natPrime Nat.prime_two hp (Ne.symm hp_odd) 1 m)
        (by simpa using isCoprime_pow_of_distinct_natPrime Nat.prime_two hq (Ne.symm hq_odd) 1 n)
    exact not_dvd_of_isCoprime_of_ge_two (by norm_num) hcop2 ⟨s ^ 2, heq⟩
  · rw [pow_one, mul_assoc] at heq
    have hs2_eq : (p : ℤ) ^ m * (q : ℤ) ^ n = s ^ 2 :=
      mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) heq
    have hs_dvd : s ∣ (2 : ℤ) ^ 0 * (p : ℤ) ^ m * (q : ℤ) ^ n :=
      ⟨s, by rw [pow_zero, one_mul, hs2_eq]; ring⟩
    rcases pos_dvd_two_odd_primes hp hq hp_odd hq_odd hpq hs hs_dvd with
      ⟨f, g, h, hf0, _hg, _hh, hs_eq⟩
    have hf_z : f = 0 := by omega
    subst hf_z
    have hpow_eq : (2 : ℤ) ^ 0 * (p : ℤ) ^ m * (q : ℤ) ^ n =
        (2 : ℤ) ^ 0 * (p : ℤ) ^ (2 * g) * (q : ℤ) ^ (2 * h) := by
      rw [pow_zero, one_mul, one_mul, hs2_eq, hs_eq, pow_zero, one_mul]
      simp only [pow_mul]
      ring
    rcases two_odd_primes_triple_inj hp hq hp_odd hq_odd hpq hpow_eq with ⟨_, hm_eq, hn_eq⟩
    exact hnot_even ⟨rfl, ⟨g, by omega⟩, ⟨h, by omega⟩⟩

private lemma classify_level_two_odd_primes {p q f_max m n : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hp_odd : p ≠ 2) (hq_odd : q ≠ 2) (hpq : p ≠ q)
    (hf_max : f_max ≤ 1) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hnot_even : ¬ (f_max = 1 ∧ Even m ∧ Even n))
    {x y : ℤ}
    (hexc : IsExceptionalDujellaSolution ((2 : ℤ) ^ f_max * (p : ℤ) ^ m * (q : ℤ) ^ n) x y)
    (R : ReducedDujellaSolution ((2 : ℤ) ^ f_max * (p : ℤ) ^ m * (q : ℤ) ^ n) x y) :
    ∃ (f g h : ℕ) (ε : ℤ),
      f ≤ f_max ∧ 1 ≤ g ∧ g ≤ m ∧ 1 ≤ h ∧ h ≤ n ∧
      ¬ (2 * g ≤ m ∧ 2 * h ≤ n) ∧
      R.k₁ = (2 : ℤ) ^ f * (p : ℤ) ^ g * (q : ℤ) ^ h ∧
      (ε = 1 ∨ ε = -1) ∧
      ((p : ℤ) ^ g) ^ 2 ∣ (R.u - ε * R.v) ∧
      ((q : ℤ) ^ h) ^ 2 ∣ (R.u + ε * R.v) := by
  let k : ℤ := (2 : ℤ) ^ f_max * (p : ℤ) ^ m * (q : ℤ) ^ n
  have hp_ge3 : 3 ≤ (p : ℤ) := by have := hp.two_le; omega
  have hq_ge3 : 3 ≤ (q : ℤ) := by have := hq.two_le; omega
  have hk_ge9 : 9 ≤ k := by
    dsimp [k]
    have h2f : 1 ≤ (2 : ℤ) ^ f_max := one_le_pow₀ (by norm_num)
    have hpm : 3 ≤ (p : ℤ) ^ m := by
      rcases Nat.exists_eq_add_of_le hm with ⟨m', rfl⟩
      rw [pow_add, pow_one]; have : 1 ≤ (p : ℤ) ^ m' := one_le_pow₀ (by omega); nlinarith
    have hqn : 3 ≤ (q : ℤ) ^ n := by
      rcases Nat.exists_eq_add_of_le hn with ⟨n', rfl⟩
      rw [pow_add, pow_one]; have : 1 ≤ (q : ℤ) ^ n' := one_le_pow₀ (by omega); nlinarith
    have hpq9 : 9 ≤ (p : ℤ) ^ m * (q : ℤ) ^ n := by nlinarith
    calc (9 : ℤ) = 1 * 9 := by ring
      _ ≤ (2 : ℤ) ^ f_max * ((p : ℤ) ^ m * (q : ℤ) ^ n) := mul_le_mul h2f hpq9 (by norm_num) (by omega)
      _ = (2 : ℤ) ^ f_max * (p : ℤ) ^ m * (q : ℤ) ^ n := by ring
  have h2le := two_mul_le_sq_reduced_level (by omega : 2 ≤ k) R
  have hgt_2k : 2 * k < R.k₁ ^ 2 := by
    rcases eq_or_lt_of_le h2le.1 with heq_2k | hlt
    · exfalso
      have hk_2s2 := (h2le.2 heq_2k.symm).2.2.1
      exact not_two_mul_sq_two_odd_primes hp hq hp_odd hq_odd hpq hf_max hnot_even
        R.s R.hs_pos hk_2s2
    · exact hlt
  rcases pos_dvd_two_odd_primes (f_max := f_max) (m := m) (n := n) hp hq hp_odd hq_odd hpq
    (d := R.k₁) (by linarith [R.hk₁_ge]) ⟨R.s, by linear_combination R.hk_eq⟩
    with ⟨f, g, h, hf_le, hg_le, hh_le, hk1_eq⟩
  have kill_full_odd_part : ∀ (M_odd ε : ℤ), (ε = 1 ∨ ε = -1) →
      IsCoprime (2 : ℤ) M_odd → R.k₁ = (2 : ℤ) ^ f * M_odd →
      M_odd ^ 2 ∣ (R.u - ε * R.v) → False := by
    intro M_odd ε hε hcop2M hk1_M hd_M
    have hf_c : f = 0 ∨ f = 1 := by omega
    rcases hf_c with rfl | rfl
    · rw [pow_zero, one_mul] at hk1_M
      exact not_sq_dvd_sub_or_add (by omega) hexc R hε (by simpa [hk1_M] using hd_M)
    · rw [pow_one] at hk1_M
      have h2_k1 : (2 : ℤ) ∣ R.k₁ := ⟨M_odd, hk1_M⟩
      rcases odd_of_isCoprime_two (isCoprime_of_dvd_right R.hcop_uk h2_k1) with ⟨qu, hqu⟩
      rcases odd_of_isCoprime_two (isCoprime_of_dvd_right R.hcop_vk h2_k1) with ⟨qv, hqv⟩
      have h2_eps : (2 : ℤ) ∣ (R.u - ε * R.v) := by
        rcases hε with rfl | rfl
        · exact ⟨qu - qv, by rw [hqu, hqv]; ring⟩
        · exact ⟨qu + qv + 1, by rw [hqu, hqv]; ring⟩
      have h2M_dvd := mul_dvd_of_isCoprime hcop2M.pow_right h2_eps hd_M
      exact not_half_sq_dvd_sub_or_add (by omega) hexc R hk1_M hgt_2k hε h2M_dvd
  have local_odd_sign : ∀ (r l : ℕ) (cof : ℤ), Nat.Prime r → r ≠ 2 → 1 ≤ l →
      R.k₁ = ((r : ℤ) ^ l) * cof →
      ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ((r : ℤ) ^ l) ^ 2 ∣ (R.u - ε * R.v) := by
    intro r l cof hr hr_odd hl hk1_r
    have hr_k1 : (r : ℤ) ∣ R.k₁ := by
      rcases Nat.exists_eq_add_of_le hl with ⟨l', rfl⟩
      rw [hk1_r, pow_add, pow_one]; exact ⟨(r : ℤ) ^ l' * cof, by ring⟩
    have hcop_ur : IsCoprime R.u (r : ℤ) := isCoprime_of_dvd_right R.hcop_uk hr_k1
    have hdvd_diff : ((r : ℤ) ^ l) ^ 2 ∣ (R.u ^ 2 - R.v ^ 2) := by
      refine ⟨cof ^ 2 * (1 + R.s ^ 2 * R.v ^ 2), ?_⟩
      have h1 : R.u ^ 2 - R.v ^ 2 = R.k₁ ^ 2 + (R.s * R.k₁) ^ 2 * R.v ^ 2 := by
        linear_combination R.hsol + ((k + R.s * R.k₁) * R.v ^ 2) * R.hk_eq
      rw [h1, hk1_r]; ring
    rcases odd_prime_pow_sign_split hr hr_odd l hcop_ur hdvd_diff with hsub | hadd
    · exact ⟨1, Or.inl rfl, by simpa using hsub⟩
    · exact ⟨-1, Or.inr rfl, by simpa using hadd⟩
  have hg_ge1 : 1 ≤ g := by
    by_contra hg0
    have hg_z : g = 0 := by omega
    rcases eq_or_lt_of_le (Nat.zero_le h) with hh_z | hh_pos
    · have hk1_le2 : R.k₁ ≤ 2 := by
        rw [hk1_eq, hg_z, ← hh_z, pow_zero, pow_zero, mul_one, mul_one]
        have : f = 0 ∨ f = 1 := by omega
        rcases this with rfl | rfl <;> norm_num
      have : R.k₁ ^ 2 ≤ 4 := by nlinarith [R.hk₁_ge]
      linarith
    · rcases local_odd_sign q h ((2 : ℤ) ^ f) hq hq_odd hh_pos
        (by rw [hk1_eq, hg_z, pow_zero, mul_one, mul_comm]) with ⟨εq, hεq, hd_q⟩
      have hcop2q : IsCoprime (2 : ℤ) ((q : ℤ) ^ h) := by
        simpa using isCoprime_pow_of_distinct_natPrime Nat.prime_two hq (Ne.symm hq_odd) 1 h
      exact kill_full_odd_part ((q : ℤ) ^ h) εq hεq hcop2q
        (by rw [hk1_eq, hg_z, pow_zero, mul_one]) hd_q
  have hh_ge1 : 1 ≤ h := by
    by_contra hh0
    have hh_z : h = 0 := by omega
    rcases local_odd_sign p g ((2 : ℤ) ^ f) hp hp_odd hg_ge1
      (by rw [hk1_eq, hh_z, pow_zero, mul_one, mul_comm]) with ⟨εp, hεp, hd_p⟩
    have hcop2p : IsCoprime (2 : ℤ) ((p : ℤ) ^ g) := by
      simpa using isCoprime_pow_of_distinct_natPrime Nat.prime_two hp (Ne.symm hp_odd) 1 g
    exact kill_full_odd_part ((p : ℤ) ^ g) εp hεp hcop2p
      (by rw [hk1_eq, hh_z, pow_zero, mul_one]) hd_p
  rcases local_odd_sign p g ((2 : ℤ) ^ f * (q : ℤ) ^ h) hp hp_odd hg_ge1
    (by rw [hk1_eq]; ring) with ⟨εp, hεp, hd_p⟩
  rcases local_odd_sign q h ((2 : ℤ) ^ f * (p : ℤ) ^ g) hq hq_odd hh_ge1
    (by rw [hk1_eq]; ring) with ⟨εq, hεq, hd_q⟩
  have hε_opp : εq = -εp := by
    by_contra hne_opp
    have heq_sign : εq = εp := by
      rcases hεp with rfl | rfl <;> rcases hεq with rfl | rfl <;> omega
    rw [heq_sign] at hd_q
    have hcop_pq_gh := isCoprime_pow_of_distinct_natPrime hp hq hpq g h
    have hd_pq := mul_dvd_of_isCoprime hcop_pq_gh.pow_left.pow_right hd_p hd_q
    have hcop2_pq : IsCoprime (2 : ℤ) ((p : ℤ) ^ g * (q : ℤ) ^ h) :=
      IsCoprime.mul_right
        (by simpa using isCoprime_pow_of_distinct_natPrime Nat.prime_two hp (Ne.symm hp_odd) 1 g)
        (by simpa using isCoprime_pow_of_distinct_natPrime Nat.prime_two hq (Ne.symm hq_odd) 1 h)
    exact kill_full_odd_part ((p : ℤ) ^ g * (q : ℤ) ^ h) εp hεp hcop2_pq
      (by rw [hk1_eq]; ring) (by simpa only [mul_pow] using hd_pq)
  have hnot_half_exp : ¬ (2 * g ≤ m ∧ 2 * h ≤ n) := by
    rintro ⟨h2g, h2h⟩
    have hp_le : (p : ℤ) ^ (2 * g) ≤ (p : ℤ) ^ m :=
      pow_le_pow_right₀ (by omega) h2g
    have hq_le : (q : ℤ) ^ (2 * h) ≤ (q : ℤ) ^ n :=
      pow_le_pow_right₀ (by omega) h2h
    have hf_m_c : f_max = 0 ∨ f_max = 1 := by omega
    rcases hf_m_c with rfl | rfl
    · have hf0 : f = 0 := by omega
      have hk1_sq_le : R.k₁ ^ 2 ≤ k := by
        have e : R.k₁ ^ 2 = (p : ℤ) ^ (2 * g) * (q : ℤ) ^ (2 * h) := by
          rw [Nat.mul_comm 2 g, Nat.mul_comm 2 h, pow_mul, pow_mul, hk1_eq, hf0]
          ring
        have hk_val : k = (p : ℤ) ^ m * (q : ℤ) ^ n := by dsimp [k]; ring
        have hprod_le : (p : ℤ) ^ (2 * g) * (q : ℤ) ^ (2 * h) ≤ (p : ℤ) ^ m * (q : ℤ) ^ n :=
          mul_le_mul hp_le hq_le (by positivity) (by positivity)
        linarith
      linarith
    · have hstrict_exp : 2 * g + 1 ≤ m ∨ 2 * h + 1 ≤ n := by
        by_contra hboth_eq
        have hgm : m = 2 * g := by omega
        have hhn : n = 2 * h := by omega
        exact hnot_even ⟨rfl, ⟨g, by omega⟩, ⟨h, by omega⟩⟩
      have h3_prod : 3 * ((p : ℤ) ^ (2 * g) * (q : ℤ) ^ (2 * h)) ≤ (p : ℤ) ^ m * (q : ℤ) ^ n := by
        rcases hstrict_exp with hgm1 | hhn1
        · have hp3 : 3 * (p : ℤ) ^ (2 * g) ≤ (p : ℤ) ^ m := by
            calc 3 * (p : ℤ) ^ (2 * g) ≤ (p : ℤ) * (p : ℤ) ^ (2 * g) :=
                  mul_le_mul_of_nonneg_right hp_ge3 (by positivity)
              _ = (p : ℤ) ^ (2 * g + 1) := by rw [pow_succ']
              _ ≤ (p : ℤ) ^ m := pow_le_pow_right₀ (by omega) hgm1
          calc 3 * ((p : ℤ) ^ (2 * g) * (q : ℤ) ^ (2 * h))
                = (3 * (p : ℤ) ^ (2 * g)) * (q : ℤ) ^ (2 * h) := by ring
            _ ≤ (p : ℤ) ^ m * (q : ℤ) ^ n := mul_le_mul hp3 hq_le (by positivity) (by positivity)
        · have hq3 : 3 * (q : ℤ) ^ (2 * h) ≤ (q : ℤ) ^ n := by
            calc 3 * (q : ℤ) ^ (2 * h) ≤ (q : ℤ) * (q : ℤ) ^ (2 * h) :=
                  mul_le_mul_of_nonneg_right hq_ge3 (by positivity)
              _ = (q : ℤ) ^ (2 * h + 1) := by rw [pow_succ']
              _ ≤ (q : ℤ) ^ n := pow_le_pow_right₀ (by omega) hhn1
          calc 3 * ((p : ℤ) ^ (2 * g) * (q : ℤ) ^ (2 * h))
                = (p : ℤ) ^ (2 * g) * (3 * (q : ℤ) ^ (2 * h)) := by ring
            _ ≤ (p : ℤ) ^ m * (q : ℤ) ^ n := mul_le_mul hp_le hq3 (by positivity) (by positivity)
      have h2f_le4 : ((2 : ℤ) ^ f) ^ 2 ≤ 4 := by
        have : f = 0 ∨ f = 1 := by omega
        rcases this with rfl | rfl <;> norm_num
      have h3k1_le : 3 * R.k₁ ^ 2 ≤ 2 * k := by
        have h1 : R.k₁ ^ 2 ≤ 4 * ((p : ℤ) ^ (2 * g) * (q : ℤ) ^ (2 * h)) := by
          have e : R.k₁ ^ 2 = ((2 : ℤ) ^ f) ^ 2 * ((p : ℤ) ^ (2 * g) * (q : ℤ) ^ (2 * h)) := by
            rw [Nat.mul_comm 2 g, Nat.mul_comm 2 h, pow_mul, pow_mul, hk1_eq]
            ring
          rw [e]
          exact mul_le_mul_of_nonneg_right h2f_le4 (by positivity)
        have hk_val : k = 2 * ((p : ℤ) ^ m * (q : ℤ) ^ n) := by dsimp [k]; ring
        linarith
      linarith
  refine ⟨f, g, h, εp, hf_le, hg_ge1, hg_le, hh_ge1, hh_le, hnot_half_exp, hk1_eq, hεp, hd_p, ?_⟩
  rw [hε_opp] at hd_q
  convert hd_q using 1
  ring

private lemma compose_step_two_odd_primes {p q f_max m n : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hp_odd : p ≠ 2) (hq_odd : q ≠ 2) (hpq : p ≠ q)
    (hf_max : f_max ≤ 1) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hnot_even : ¬ (f_max = 1 ∧ Even m ∧ Even n))
    {x₁ y₁ x₂ y₂ : ℤ}
    (hexc₁ : IsExceptionalDujellaSolution ((2 : ℤ) ^ f_max * (p : ℤ) ^ m * (q : ℤ) ^ n) x₁ y₁)
    (hexc₂ : IsExceptionalDujellaSolution ((2 : ℤ) ^ f_max * (p : ℤ) ^ m * (q : ℤ) ^ n) x₂ y₂)
    {f₁ g₁ h₁ f₂ g₂ h₂ : ℕ} {ε₁ ε₂ : ℤ}
    (hf₁ : f₁ ≤ f_max) (hg₁_lo : 1 ≤ g₁) (hg₁_hi : g₁ ≤ m) (_hh₁_lo : 1 ≤ h₁) (hh₁_hi : h₁ ≤ n)
    (hk1_1 : (canonicalReducedSolution hexc₁).k₁ = (2 : ℤ) ^ f₁ * (p : ℤ) ^ g₁ * (q : ℤ) ^ h₁)
    (hε₁ : ε₁ = 1 ∨ ε₁ = -1)
    (hdp₁ : ((p : ℤ) ^ g₁) ^ 2 ∣ ((canonicalReducedSolution hexc₁).u - ε₁ * (canonicalReducedSolution hexc₁).v))
    (hdq₁ : ((q : ℤ) ^ h₁) ^ 2 ∣ ((canonicalReducedSolution hexc₁).u + ε₁ * (canonicalReducedSolution hexc₁).v))
    (hf₂ : f₂ ≤ f_max) (_hg₂_lo : 1 ≤ g₂) (hg₂_hi : g₂ ≤ m) (_hh₂_lo : 1 ≤ h₂) (hh₂_hi : h₂ ≤ n)
    (hk1_2 : (canonicalReducedSolution hexc₂).k₁ = (2 : ℤ) ^ f₂ * (p : ℤ) ^ g₂ * (q : ℤ) ^ h₂)
    (hε₂ : ε₂ = 1 ∨ ε₂ = -1)
    (hdp₂ : ((p : ℤ) ^ g₂) ^ 2 ∣ ((canonicalReducedSolution hexc₂).u - ε₂ * (canonicalReducedSolution hexc₂).v))
    (hdq₂ : ((q : ℤ) ^ h₂) ^ 2 ∣ ((canonicalReducedSolution hexc₂).u + ε₂ * (canonicalReducedSolution hexc₂).v)) :
    (x₁ = x₂ ∧ y₁ = y₂) ∨
      ∃ (x₃ y₃ : ℤ)
        (hexc₃ : IsExceptionalDujellaSolution ((2 : ℤ) ^ f_max * (p : ℤ) ^ m * (q : ℤ) ^ n) x₃ y₃)
        (f₃ g₃ h₃ : ℕ),
        (canonicalReducedSolution hexc₃).k₁ = (2 : ℤ) ^ f₃ * (p : ℤ) ^ g₃ * (q : ℤ) ^ h₃ ∧
        1 ≤ g₃ ∧ g₃ ≤ max g₁ g₂ - min g₁ g₂ ∧
        1 ≤ h₃ ∧ h₃ ≤ max h₁ h₂ - min h₁ h₂ := by
  let k : ℤ := (2 : ℤ) ^ f_max * (p : ℤ) ^ m * (q : ℤ) ^ n
  let R₁ := canonicalReducedSolution hexc₁
  let R₂ := canonicalReducedSolution hexc₂
  have hk_ge9 : 9 ≤ k := by
    have hp3 : 3 ≤ (p : ℤ) ^ m := by
      rcases Nat.exists_eq_add_of_le hm with ⟨m', rfl⟩
      rw [pow_add, pow_one]
      have h1 : 3 ≤ (p : ℤ) := by have := hp.two_le; omega
      have h2 : 1 ≤ (p : ℤ) ^ m' := one_le_pow₀ (by omega)
      nlinarith
    have hq3 : 3 ≤ (q : ℤ) ^ n := by
      rcases Nat.exists_eq_add_of_le hn with ⟨n', rfl⟩
      rw [pow_add, pow_one]
      have h1 : 3 ≤ (q : ℤ) := by have := hq.two_le; omega
      have h2 : 1 ≤ (q : ℤ) ^ n' := one_le_pow₀ (by omega)
      nlinarith
    have h2f : 1 ≤ (2 : ℤ) ^ f_max := one_le_pow₀ (by norm_num)
    have hpq9 : 9 ≤ (p : ℤ) ^ m * (q : ℤ) ^ n := by nlinarith
    dsimp [k]
    calc (9 : ℤ) = 1 * 9 := by ring
      _ ≤ (2 : ℤ) ^ f_max * ((p : ℤ) ^ m * (q : ℤ) ^ n) := mul_le_mul h2f hpq9 (by norm_num) (by omega)
      _ = _ := by ring
  let lam : ℤ := ε₁ * ε₂
  have hlam : lam = 1 ∨ lam = -1 := by
    dsimp [lam]; rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl <;> simp
  have hε₂_eq : ε₂ = lam * ε₁ := by
    dsimp [lam]; rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl <;> norm_num
  have hcomp := pell_compose_coprime (d := k ^ 2 + 1) (by have : 0 ≤ k ^ 2 := sq_nonneg k; omega)
    (by linarith [R₁.hk₁_ge]) (by linarith [R₂.hk₁_ge])
    R₁.hcop_uv R₂.hcop_uv R₁.hsol R₂.hsol hlam
  dsimp only at hcomp
  let A : ℤ := R₁.u * R₂.u - lam * (k ^ 2 + 1) * R₁.v * R₂.v
  let B : ℤ := R₁.v * R₂.u - lam * R₁.u * R₂.v
  let G : ℤ := (Int.gcd A B : ℤ)
  change (∀ g : ℤ, (g ∣ A ∧ g ∣ B) ↔ (g ∣ R₁.k₁ ^ 2 ∧ g ∣ R₂.k₁ ^ 2 ∧ g ∣ B)) ∧
    0 < G ∧ G ∣ R₁.k₁ * R₂.k₁ ∧ IsCoprime (A / G) (B / G) ∧
    (A / G) ^ 2 - (k ^ 2 + 1) * (B / G) ^ 2 = ((R₁.k₁ * R₂.k₁) / G) ^ 2 at hcomp
  rcases hcomp with ⟨hiff_G, hG_pos, hG_dvd, hcop_AB, hsol_AB⟩
  let f₀ : ℕ := if f₁ = 1 ∧ f₂ = 1 then 1 else 0
  let g₀ : ℕ := min g₁ g₂
  let h₀ : ℕ := min h₁ h₂
  have hdvd_G_of_common : ∀ d : ℤ, d ∣ R₁.k₁ ^ 2 → d ∣ R₂.k₁ ^ 2 → d ∣ B → d ∣ G := by
    intro d hd1 hd2 hdB
    have hAB := (hiff_G d).mpr ⟨hd1, hd2, hdB⟩
    exact Int.dvd_coe_gcd hAB.1 hAB.2
  have hp_G : (p : ℤ) ^ (2 * g₀) ∣ G := by
    have hg0_1 : g₀ ≤ g₁ := Nat.min_le_left g₁ g₂
    have hg0_2 : g₀ ≤ g₂ := Nat.min_le_right g₁ g₂
    have hpow1 : (p : ℤ) ^ (2 * g₀) ∣ ((p : ℤ) ^ g₁) ^ 2 := by
      rw [← pow_mul]; exact pow_dvd_pow (p : ℤ) (by omega)
    have hpow2 : (p : ℤ) ^ (2 * g₀) ∣ ((p : ℤ) ^ g₂) ^ 2 := by
      rw [← pow_mul]; exact pow_dvd_pow (p : ℤ) (by omega)
    have hk1_p1 : ((p : ℤ) ^ g₁) ^ 2 ∣ R₁.k₁ ^ 2 :=
      ⟨((2 : ℤ) ^ f₁ * (q : ℤ) ^ h₁) ^ 2, by change R₁.k₁ = _ at hk1_1; rw [hk1_1]; ring⟩
    have hk1_p2 : ((p : ℤ) ^ g₂) ^ 2 ∣ R₂.k₁ ^ 2 :=
      ⟨((2 : ℤ) ^ f₂ * (q : ℤ) ^ h₂) ^ 2, by change R₂.k₁ = _ at hk1_2; rw [hk1_2]; ring⟩
    rcases dvd_trans hpow1 hdp₁ with ⟨q1, hq1⟩
    rcases dvd_trans hpow2 hdp₂ with ⟨q2, hq2⟩
    have hp_B : (p : ℤ) ^ (2 * g₀) ∣ B := by
      refine ⟨R₁.v * q2 - lam * R₂.v * q1, ?_⟩
      have hid : B = R₁.v * (R₂.u - ε₂ * R₂.v) - lam * R₂.v * (R₁.u - ε₁ * R₁.v) := by
        dsimp [B]; rw [hε₂_eq]; ring
      change R₁.u - ε₁ * R₁.v = _ at hq1
      change R₂.u - ε₂ * R₂.v = _ at hq2
      rw [hid, hq1, hq2]; ring
    exact hdvd_G_of_common _ (dvd_trans hpow1 hk1_p1) (dvd_trans hpow2 hk1_p2) hp_B
  have hq_G : (q : ℤ) ^ (2 * h₀) ∣ G := by
    have hh0_1 : h₀ ≤ h₁ := Nat.min_le_left h₁ h₂
    have hh0_2 : h₀ ≤ h₂ := Nat.min_le_right h₁ h₂
    have hpow1 : (q : ℤ) ^ (2 * h₀) ∣ ((q : ℤ) ^ h₁) ^ 2 := by
      rw [← pow_mul]; exact pow_dvd_pow (q : ℤ) (by omega)
    have hpow2 : (q : ℤ) ^ (2 * h₀) ∣ ((q : ℤ) ^ h₂) ^ 2 := by
      rw [← pow_mul]; exact pow_dvd_pow (q : ℤ) (by omega)
    have hk1_q1 : ((q : ℤ) ^ h₁) ^ 2 ∣ R₁.k₁ ^ 2 :=
      ⟨((2 : ℤ) ^ f₁ * (p : ℤ) ^ g₁) ^ 2, by change R₁.k₁ = _ at hk1_1; rw [hk1_1]; ring⟩
    have hk1_q2 : ((q : ℤ) ^ h₂) ^ 2 ∣ R₂.k₁ ^ 2 :=
      ⟨((2 : ℤ) ^ f₂ * (p : ℤ) ^ g₂) ^ 2, by change R₂.k₁ = _ at hk1_2; rw [hk1_2]; ring⟩
    rcases dvd_trans hpow1 hdq₁ with ⟨q1, hq1⟩
    rcases dvd_trans hpow2 hdq₂ with ⟨q2, hq2⟩
    have hq_B : (q : ℤ) ^ (2 * h₀) ∣ B := by
      refine ⟨R₁.v * q2 - lam * R₂.v * q1, ?_⟩
      have hid : B = R₁.v * (R₂.u + ε₂ * R₂.v) - lam * R₂.v * (R₁.u + ε₁ * R₁.v) := by
        dsimp [B]; rw [hε₂_eq]; ring
      change R₁.u + ε₁ * R₁.v = _ at hq1
      change R₂.u + ε₂ * R₂.v = _ at hq2
      rw [hid, hq1, hq2]; ring
    exact hdvd_G_of_common _ (dvd_trans hpow1 hk1_q1) (dvd_trans hpow2 hk1_q2) hq_B
  have h2_G : (2 : ℤ) ^ f₀ ∣ G := by
    by_cases h11 : f₁ = 1 ∧ f₂ = 1
    · have hf0_eq : f₀ = 1 := by dsimp [f₀]; split_ifs; rfl
      rw [hf0_eq, pow_one]
      have h2_k11 : (2 : ℤ) ∣ R₁.k₁ :=
        ⟨(p : ℤ) ^ g₁ * (q : ℤ) ^ h₁, by change R₁.k₁ = _ at hk1_1; rw [hk1_1, h11.1]; ring⟩
      have h2_k12 : (2 : ℤ) ∣ R₂.k₁ :=
        ⟨(p : ℤ) ^ g₂ * (q : ℤ) ^ h₂, by change R₂.k₁ = _ at hk1_2; rw [hk1_2, h11.2]; ring⟩
      rcases odd_of_isCoprime_two (isCoprime_of_dvd_right R₁.hcop_uk h2_k11) with ⟨qu1, hqu1⟩
      rcases odd_of_isCoprime_two (isCoprime_of_dvd_right R₁.hcop_vk h2_k11) with ⟨qv1, hqv1⟩
      rcases odd_of_isCoprime_two (isCoprime_of_dvd_right R₂.hcop_uk h2_k12) with ⟨qu2, hqu2⟩
      rcases odd_of_isCoprime_two (isCoprime_of_dvd_right R₂.hcop_vk h2_k12) with ⟨qv2, hqv2⟩
      have h2_B : (2 : ℤ) ∣ B := by
        dsimp [B]; rw [hqu1, hqv1, hqu2, hqv2]
        rcases hlam with hlam_v | hlam_v <;> rw [hlam_v]
        · exact ⟨2 * qv1 * qu2 + qv1 + qu2 - 2 * qu1 * qv2 - qu1 - qv2, by ring⟩
        · exact ⟨2 * qv1 * qu2 + qv1 + qu2 + 2 * qu1 * qv2 + qu1 + qv2 + 1, by ring⟩
      rcases h2_k11 with ⟨c1, hc1⟩
      rcases h2_k12 with ⟨c2, hc2⟩
      exact hdvd_G_of_common 2 ⟨2 * c1 ^ 2, by rw [hc1]; ring⟩ ⟨2 * c2 ^ 2, by rw [hc2]; ring⟩ h2_B
    · have hf0_eq : f₀ = 0 := by dsimp [f₀]; split_ifs; rfl
      rw [hf0_eq, pow_zero]; exact one_dvd G
  have hD0_G : ((2 : ℤ) ^ f₀ * (p : ℤ) ^ (2 * g₀) * (q : ℤ) ^ (2 * h₀)) ∣ G := by
    have hc1 := isCoprime_pow_of_distinct_natPrime Nat.prime_two hp (Ne.symm hp_odd) f₀ (2 * g₀)
    have hc2 := isCoprime_pow_of_distinct_natPrime Nat.prime_two hq (Ne.symm hq_odd) f₀ (2 * h₀)
    have hc3 := isCoprime_pow_of_distinct_natPrime hp hq hpq (2 * g₀) (2 * h₀)
    exact mul_dvd_of_isCoprime (IsCoprime.mul_left hc2 hc3) (mul_dvd_of_isCoprime hc1 h2_G hp_G) hq_G
  let M' : ℤ := (R₁.k₁ * R₂.k₁) / G
  have hM'_mul : R₁.k₁ * R₂.k₁ = G * M' := by
    calc R₁.k₁ * R₂.k₁ = ((R₁.k₁ * R₂.k₁) / G) * G := (Int.ediv_mul_cancel hG_dvd).symm
      _ = G * M' := mul_comm _ G
  have hM'_pos : 0 < M' := by
    have hprod_pos : 0 < R₁.k₁ * R₂.k₁ := by
      have : 0 < R₁.k₁ := by linarith [R₁.hk₁_ge]
      have : 0 < R₂.k₁ := by linarith [R₂.hk₁_ge]
      positivity
    rw [hM'_mul] at hprod_pos
    by_contra hle
    have : G * M' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hG_pos) (le_of_not_gt hle)
    linarith only [hprod_pos, this]
  let g_diff : ℕ := max g₁ g₂ - min g₁ g₂
  let h_diff : ℕ := max h₁ h₂ - min h₁ h₂
  have hM'_dvd_diff : M' ∣ (2 : ℤ) ^ f_max * (p : ℤ) ^ g_diff * (q : ℤ) ^ h_diff := by
    rcases hD0_G with ⟨qG, hqG⟩
    have hf_rem : f₁ + f₂ - f₀ ≤ f_max := by
      dsimp [f₀]; split_ifs with h11 <;> omega
    have hg_id : g₁ + g₂ = 2 * g₀ + g_diff := by dsimp [g₀, g_diff]; omega
    have hh_id : h₁ + h₂ = 2 * h₀ + h_diff := by dsimp [h₀, h_diff]; omega
    have hf_id : f₁ + f₂ = f₀ + (f₁ + f₂ - f₀) := by
      dsimp [f₀]; split_ifs with h11 <;> omega
    have hprod_split : R₁.k₁ * R₂.k₁ =
        ((2 : ℤ) ^ f₀ * (p : ℤ) ^ (2 * g₀) * (q : ℤ) ^ (2 * h₀)) *
        ((2 : ℤ) ^ (f₁ + f₂ - f₀) * (p : ℤ) ^ g_diff * (q : ℤ) ^ h_diff) := by
      change R₁.k₁ = _ at hk1_1
      change R₂.k₁ = _ at hk1_2
      rw [hk1_1, hk1_2]
      have h2_eq : (2 : ℤ) ^ f₁ * (2 : ℤ) ^ f₂ = (2 : ℤ) ^ f₀ * (2 : ℤ) ^ (f₁ + f₂ - f₀) := by
        rw [← pow_add, ← pow_add]; congr 1
      have hp_eq : (p : ℤ) ^ g₁ * (p : ℤ) ^ g₂ = (p : ℤ) ^ (2 * g₀) * (p : ℤ) ^ g_diff := by
        rw [← pow_add, ← pow_add, hg_id]
      have hq_eq : (q : ℤ) ^ h₁ * (q : ℤ) ^ h₂ = (q : ℤ) ^ (2 * h₀) * (q : ℤ) ^ h_diff := by
        rw [← pow_add, ← pow_add, hh_id]
      calc
        ((2 : ℤ) ^ f₁ * (p : ℤ) ^ g₁ * (q : ℤ) ^ h₁) *
            ((2 : ℤ) ^ f₂ * (p : ℤ) ^ g₂ * (q : ℤ) ^ h₂)
            = ((2 : ℤ) ^ f₁ * (2 : ℤ) ^ f₂) * ((p : ℤ) ^ g₁ * (p : ℤ) ^ g₂) *
                ((q : ℤ) ^ h₁ * (q : ℤ) ^ h₂) := by ring
        _ = ((2 : ℤ) ^ f₀ * (2 : ℤ) ^ (f₁ + f₂ - f₀)) *
              ((p : ℤ) ^ (2 * g₀) * (p : ℤ) ^ g_diff) *
              ((q : ℤ) ^ (2 * h₀) * (q : ℤ) ^ h_diff) := by rw [h2_eq, hp_eq, hq_eq]
        _ = _ := by ring
    have hM'_dvd_exact : M' ∣ (2 : ℤ) ^ (f₁ + f₂ - f₀) * (p : ℤ) ^ g_diff * (q : ℤ) ^ h_diff := by
      refine ⟨qG, ?_⟩
      have hD0_pos : 0 < (2 : ℤ) ^ f₀ * (p : ℤ) ^ (2 * g₀) * (q : ℤ) ^ (2 * h₀) := by
        have : 2 ≤ (p : ℤ) := by exact_mod_cast hp.two_le
        have : 2 ≤ (q : ℤ) := by exact_mod_cast hq.two_le
        positivity
      apply mul_left_cancel₀ (ne_of_gt hD0_pos)
      calc
        ((2 : ℤ) ^ f₀ * (p : ℤ) ^ (2 * g₀) * (q : ℤ) ^ (2 * h₀)) *
            ((2 : ℤ) ^ (f₁ + f₂ - f₀) * (p : ℤ) ^ g_diff * (q : ℤ) ^ h_diff)
            = R₁.k₁ * R₂.k₁ := hprod_split.symm
        _ = G * M' := hM'_mul
        _ = ((2 : ℤ) ^ f₀ * (p : ℤ) ^ (2 * g₀) * (q : ℤ) ^ (2 * h₀)) * (M' * qG) := by
            rw [hqG]; ring
    have h2_dvd : (2 : ℤ) ^ (f₁ + f₂ - f₀) ∣ (2 : ℤ) ^ f_max := pow_dvd_pow 2 hf_rem
    rcases h2_dvd with ⟨q2, hq2⟩
    exact dvd_trans hM'_dvd_exact ⟨q2, by rw [hq2]; ring⟩
  rcases lt_trichotomy M' 2 with hM'_lt2 | hM'_eq2 | hM'_gt2
  · left
    have hM'_1 : M' = 1 := by omega
    have hG_eq : G = R₁.k₁ * R₂.k₁ := by rw [hM'_1, mul_one] at hM'_mul; exact hM'_mul.symm
    have hG_B : G ∣ B := Int.gcd_dvd_right A B
    rw [hG_eq] at hG_B
    rcases hG_B with ⟨qB, hqB⟩
    have hk2_cross : k ^ 2 ∣ (y₁ * x₂ - lam * x₁ * y₂) := by
      refine ⟨qB, ?_⟩
      have hx1 := R₁.hx_eq; have hy1 := R₁.hy_eq
      have hx2 := R₂.hx_eq; have hy2 := R₂.hy_eq
      have hk1 := R₁.hk_eq; have hk2 := R₂.hk_eq
      have hB_def : B = R₁.v * R₂.u - lam * R₁.u * R₂.v := rfl
      linear_combination x₂ * hy1 + (R₁.s * R₁.v) * hx2 - (lam * y₂) * hx1 -
        (lam * R₁.s * R₁.u) * hy2 + (R₁.s * R₂.s) * hB_def + (R₁.s * R₂.s) * hqB -
        (k * qB) * hk2 - (R₂.s * R₂.k₁ * qB) * hk1
    rcases hlam with hlam1 | hlam_neg1
    · rw [hlam1, one_mul] at hk2_cross
      rcases hk2_cross with ⟨qc, hqc⟩
      have hk2_sub : k ^ 2 ∣ (x₁ * y₂ - y₁ * x₂) := ⟨-qc, by linarith⟩
      exact eq_of_dvd_cross_of_lt (by omega) hexc₁.1 hexc₂.1 hk2_sub
        hexc₁.2.1 hexc₂.2.1 hexc₁.2.2.1 hexc₂.2.2.1
        (by linarith [hexc₁.2.2.2]) (by linarith [hexc₂.2.2.2])
    · exfalso
      rcases hk2_cross with ⟨qc, hqc⟩
      have hk2_add : k ^ 2 ∣ (x₁ * y₂ + y₁ * x₂) := ⟨qc, by rw [hlam_neg1] at hqc; linarith⟩
      exact not_dvd_cross_add_of_exceptional (by omega) hexc₁ hexc₂ hk2_add
  · exfalso
    have hsol4 : (A / G) ^ 2 - (k ^ 2 + 1) * (B / G) ^ 2 = 4 := by
      change (A / G) ^ 2 - (k ^ 2 + 1) * (B / G) ^ 2 = M' ^ 2 at hsol_AB
      rw [hM'_eq2] at hsol_AB
      norm_num at hsol_AB
      exact hsol_AB
    exact no_coprime_pell_small_norm (by omega : 1 ≤ k) hcop_AB hsol4
      (by norm_num) (by rw [abs_of_pos (by norm_num)]; omega)
  · right
    have hM'_ge2 : 2 ≤ M' := by omega
    have hg_diff_lt : g_diff < m := by dsimp [g_diff]; omega
    have hh_diff_le : h_diff ≤ n := by dsimp [h_diff]; omega
    have hM'_dvd_k : M' ∣ k := by
      dsimp [k]
      rcases pow_dvd_pow (p : ℤ) (le_of_lt hg_diff_lt) with ⟨qp, hqp⟩
      rcases pow_dvd_pow (q : ℤ) hh_diff_le with ⟨qq, hqq⟩
      exact dvd_trans hM'_dvd_diff ⟨qp * qq, by rw [hqp, hqq]; ring⟩
    let s₃ : ℤ := k / M'
    have hk_s3 : k = s₃ * M' := (Int.ediv_mul_cancel hM'_dvd_k).symm
    have hs3_gt1 : 1 < s₃ := by
      by_contra hle1
      have hs3_pos : 0 < s₃ := by
        by_contra hnp
        have : k ≤ 0 := by rw [hk_s3]; exact mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
        omega
      have hs3_1 : s₃ = 1 := by omega
      have hM'_k : M' = k := by rw [hs3_1, one_mul] at hk_s3; exact hk_s3.symm
      have hk_le_diff : k ≤ (2 : ℤ) ^ f_max * (p : ℤ) ^ g_diff * (q : ℤ) ^ h_diff := by
        rw [← hM'_k]
        have hp_p : 2 ≤ (p : ℤ) := by exact_mod_cast hp.two_le
        have hq_p : 2 ≤ (q : ℤ) := by exact_mod_cast hq.two_le
        exact Int.le_of_dvd (by positivity) hM'_dvd_diff
      have hdiff_lt_k : (2 : ℤ) ^ f_max * (p : ℤ) ^ g_diff * (q : ℤ) ^ h_diff < k := by
        dsimp [k]
        have hp2_z : 2 ≤ (p : ℤ) := by exact_mod_cast hp.two_le
        have hq2_z : 2 ≤ (q : ℤ) := by exact_mod_cast hq.two_le
        have hp_p : 1 < (p : ℤ) := by omega
        have hq_p : 1 ≤ (q : ℤ) := by omega
        have hplt : (p : ℤ) ^ g_diff < (p : ℤ) ^ m := pow_lt_pow_right₀ hp_p hg_diff_lt
        have hqle : (q : ℤ) ^ h_diff ≤ (q : ℤ) ^ n := pow_le_pow_right₀ hq_p hh_diff_le
        have h1 : (2 : ℤ) ^ f_max * (p : ℤ) ^ g_diff < (2 : ℤ) ^ f_max * (p : ℤ) ^ m :=
          mul_lt_mul_of_pos_left hplt (by positivity)
        have hqn_pos : 0 < (q : ℤ) ^ n := by positivity
        calc
          (2 : ℤ) ^ f_max * (p : ℤ) ^ g_diff * (q : ℤ) ^ h_diff
              ≤ (2 : ℤ) ^ f_max * (p : ℤ) ^ g_diff * (q : ℤ) ^ n :=
                mul_le_mul_of_nonneg_left hqle (by positivity)
          _ < (2 : ℤ) ^ f_max * (p : ℤ) ^ m * (q : ℤ) ^ n :=
                mul_lt_mul_of_pos_right h1 hqn_pos
      linarith
    rcases pell_fundamental_descent (by omega : 2 ≤ k) hM'_ge2 hcop_AB
      (by simpa [M'] using hsol_AB) with ⟨u₃, v₃, hu₃, hv₃, hv₃_lt, hcop₃, hsol₃, _⟩
    rcases exceptional_or_boundary_of_fundamental_divisor (by omega : 2 ≤ k) (by omega : 1 ≤ s₃)
      hM'_ge2 hk_s3 hu₃ hv₃ hv₃_lt hsol₃ with ⟨hs3_1, _⟩ | hexc₃
    · omega
    · have hgcd_s3 : (Int.gcd (s₃ * u₃) (s₃ * v₃) : ℤ) = s₃ := by
        have hd1 : s₃ ∣ (Int.gcd (s₃ * u₃) (s₃ * v₃) : ℤ) :=
          Int.dvd_coe_gcd ⟨u₃, rfl⟩ ⟨v₃, rfl⟩
        rcases hcop₃ with ⟨cu, cv, hcuv⟩
        rcases Int.gcd_dvd_left (s₃ * u₃) (s₃ * v₃) with ⟨qx, hqx⟩
        rcases Int.gcd_dvd_right (s₃ * u₃) (s₃ * v₃) with ⟨qy, hqy⟩
        have hd2 : (Int.gcd (s₃ * u₃) (s₃ * v₃) : ℤ) ∣ s₃ := by
          refine ⟨cu * qx + cv * qy, ?_⟩
          linear_combination -s₃ * hcuv + cu * hqx + cv * hqy
        have hgcd_pos : 0 < (Int.gcd (s₃ * u₃) (s₃ * v₃) : ℤ) :=
          (canonicalReducedSolution hexc₃).hs_pos
        exact le_antisymm (Int.le_of_dvd (by omega) hd2) (Int.le_of_dvd hgcd_pos hd1)
      have hk1_3_eq : (canonicalReducedSolution hexc₃).k₁ = M' := by
        have hmul : s₃ * (canonicalReducedSolution hexc₃).k₁ = s₃ * M' := by
          calc s₃ * (canonicalReducedSolution hexc₃).k₁
                = (canonicalReducedSolution hexc₃).s * (canonicalReducedSolution hexc₃).k₁ := by
                  change s₃ * _ = (Int.gcd (s₃ * u₃) (s₃ * v₃) : ℤ) * _
                  rw [hgcd_s3]
            _ = k := (canonicalReducedSolution hexc₃).hk_eq.symm
            _ = s₃ * M' := hk_s3
        exact mul_left_cancel₀ (by omega : s₃ ≠ 0) hmul
      rcases classify_level_two_odd_primes hp hq hp_odd hq_odd hpq hf_max hm hn hnot_even
        hexc₃ (canonicalReducedSolution hexc₃) with
        ⟨f₃, g₃, h₃, _ε₃, _hf₃, hg₃_lo, _hg₃_hi, hh₃_lo, _hh₃_hi, _, hk1_3_fac, _⟩
      rcases pos_dvd_two_odd_primes hp hq hp_odd hq_odd hpq hM'_pos hM'_dvd_diff with
        ⟨f₃', g₃', h₃', _hf3', hg3'_le, hh3'_le, hM'_fac⟩
      have hfac_eq : (2 : ℤ) ^ f₃ * (p : ℤ) ^ g₃ * (q : ℤ) ^ h₃ =
          (2 : ℤ) ^ f₃' * (p : ℤ) ^ g₃' * (q : ℤ) ^ h₃' := by
        rw [← hk1_3_fac, hk1_3_eq, hM'_fac]
      rcases two_odd_primes_triple_inj hp hq hp_odd hq_odd hpq hfac_eq with ⟨_, rfl, rfl⟩
      exact ⟨s₃ * u₃, s₃ * v₃, hexc₃, f₃, g₃, h₃, hk1_3_fac, hg₃_lo, hg3'_le, hh₃_lo, hh3'_le⟩

private theorem dujella_unicity_two_odd_primes_unified {p q f_max m n : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hp_odd : p ≠ 2) (hq_odd : q ≠ 2) (hpq : p ≠ q)
    (hf_max : f_max ≤ 1) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hnot_even : ¬ (f_max = 1 ∧ Even m ∧ Even n)) :
    DujellaUnicityHolds ((2 : ℤ) ^ f_max * (p : ℤ) ^ m * (q : ℤ) ^ n) := by
  classical
  let k : ℤ := (2 : ℤ) ^ f_max * (p : ℤ) ^ m * (q : ℤ) ^ n
  intro xa ya xb yb hexca hexcb
  let HasPExp : ℕ → Prop := fun g =>
    ∃ (x y : ℤ) (hexc : IsExceptionalDujellaSolution k x y) (f h : ℕ),
      (canonicalReducedSolution hexc).k₁ = (2 : ℤ) ^ f * (p : ℤ) ^ g * (q : ℤ) ^ h
  have hex_a : ∃ g : ℕ, HasPExp g := by
    rcases classify_level_two_odd_primes hp hq hp_odd hq_odd hpq hf_max hm hn hnot_even
      hexca (canonicalReducedSolution hexca) with
      ⟨fa, ga, ha, _, _, _, _, _, _, _, hka, _⟩
    exact ⟨ga, xa, ya, hexca, fa, ha, hka⟩
  let g₀ : ℕ := Nat.find hex_a
  have hg₀_spec : HasPExp g₀ := Nat.find_spec hex_a
  rcases hg₀_spec with ⟨x₀, y₀, hexc₀, f₀_w, h₀_w, hk₀_w⟩
  rcases classify_level_two_odd_primes hp hq hp_odd hq_odd hpq hf_max hm hn hnot_even
    hexc₀ (canonicalReducedSolution hexc₀) with
    ⟨f₀, g₀', h₀, ε₀, hf₀, hg₀_lo, hg₀_hi, hh₀_lo, hh₀_hi, hnot_half₀, hk₀_fac, hε₀, hdp₀, hdq₀⟩
  have hg0_eq : g₀' = g₀ := by
    have heq := hk₀_fac.symm.trans hk₀_w
    exact (two_odd_primes_triple_inj hp hq hp_odd hq_odd hpq heq).2.1
  subst hg0_eq
  have eq_min : ∀ (g : ℕ), ∀ {x y : ℤ} (hexc : IsExceptionalDujellaSolution k x y) {f h : ℕ},
      (canonicalReducedSolution hexc).k₁ = (2 : ℤ) ^ f * (p : ℤ) ^ g * (q : ℤ) ^ h →
      x = x₀ ∧ y = y₀ := by
    intro g
    induction g using Nat.strong_induction_on with | h g ih =>
    intro x y hexc f h hk_xy
    have hg₀_le : g₀ ≤ g := Nat.find_min' hex_a ⟨x, y, hexc, f, h, hk_xy⟩
    rcases classify_level_two_odd_primes hp hq hp_odd hq_odd hpq hf_max hm hn hnot_even
      hexc (canonicalReducedSolution hexc) with
      ⟨f', g', h', ε, hf', hg'_lo, hg'_hi, hh'_lo, hh'_hi, _, hk'_fac, hε, hdp, hdq⟩
    rcases two_odd_primes_triple_inj hp hq hp_odd hq_odd hpq (hk'_fac.symm.trans hk_xy)
      with ⟨rfl, rfl, rfl⟩
    rcases compose_step_two_odd_primes hp hq hp_odd hq_odd hpq hf_max hm hn hnot_even
      hexc₀ hexc
      hf₀ hg₀_lo hg₀_hi hh₀_lo hh₀_hi hk₀_fac hε₀ hdp₀ hdq₀
      hf' hg'_lo hg'_hi hh'_lo hh'_hi hk'_fac hε hdp hdq
      with ⟨hx_eq, hy_eq⟩ | ⟨x₃, y₃, hexc₃, f₃, g₃, h₃, hk₃_fac, _hg₃_lo, hg₃_le, _hh₃_lo, hh₃_le⟩
    · exact ⟨hx_eq.symm, hy_eq.symm⟩
    · exfalso
      have hg₃_diff : g₃ ≤ g' - g₀ := by
        have hmax : max g₀ g' = g' := Nat.max_eq_right hg₀_le
        have hmin : min g₀ g' = g₀ := Nat.min_eq_left hg₀_le
        omega
      have hg₃_lt : g₃ < g' := by omega
      have h3_eq_0 := ih g₃ hg₃_lt hexc₃ hk₃_fac
      rcases h3_eq_0 with ⟨rfl, rfl⟩
      have hk1_same : (canonicalReducedSolution hexc₃).k₁ = (canonicalReducedSolution hexc₀).k₁ :=
        rfl
      have hfac_same : (2 : ℤ) ^ f₃ * (p : ℤ) ^ g₃ * (q : ℤ) ^ h₃ =
          (2 : ℤ) ^ f₀ * (p : ℤ) ^ g₀ * (q : ℤ) ^ h₀ := by
        rw [← hk₃_fac, hk1_same, hk₀_fac]
      rcases two_odd_primes_triple_inj hp hq hp_odd hq_odd hpq hfac_same with ⟨_, hg30, hh30⟩
      have h2g0_le : 2 * g₀ ≤ m := by omega
      have h2h0_le : 2 * h₀ ≤ n := by omega
      exact hnot_half₀ ⟨h2g0_le, h2h0_le⟩
  rcases classify_level_two_odd_primes hp hq hp_odd hq_odd hpq hf_max hm hn hnot_even
    hexca (canonicalReducedSolution hexca) with ⟨fa, ga, ha, _, _, _, _, _, _, _, hka, _⟩
  rcases classify_level_two_odd_primes hp hq hp_odd hq_odd hpq hf_max hm hn hnot_even
    hexcb (canonicalReducedSolution hexcb) with ⟨fb, gb, hb, _, _, _, _, _, _, _, hkb, _⟩
  have ha0 := eq_min ga hexca hka
  have hb0 := eq_min gb hexcb hkb
  exact ⟨ha0.1.trans hb0.1.symm, ha0.2.trans hb0.2.symm⟩

/-- **Full Unconditional Unicity for `k = p^m * q^n` (`p, q` Distinct Odd Primes, `m, n ≥ 1`)**
(formalization of Le–Srinivasan, *Glas. Mat. Ser. III* 58 (2023), Theorem 1.1). -/
theorem dujella_unicity_two_odd_prime_powers {p q m n : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hp_odd : p ≠ 2) (hq_odd : q ≠ 2) (hpq : p ≠ q)
    (hm : 1 ≤ m) (hn : 1 ≤ n) :
    DujellaUnicityHolds ((p : ℤ) ^ m * (q : ℤ) ^ n) := by
  have h := dujella_unicity_two_odd_primes_unified hp hq hp_odd hq_odd hpq
    (f_max := 0) (by decide) hm hn (by simp)
  simpa using h

/-- **Full Unconditional Unicity for the Open Three-Prime Even Family `k = 2 * p^m * q^n`**
(`p, q` distinct odd primes, `m, n ≥ 1` not both even, i.e. `k ≠ 2 * s^2`). -/
theorem dujella_unicity_two_mul_two_odd_prime_powers {p q m n : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hp_odd : p ≠ 2) (hq_odd : q ≠ 2) (hpq : p ≠ q)
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hnot_even : ¬ (Even m ∧ Even n)) :
    DujellaUnicityHolds (2 * (p : ℤ) ^ m * (q : ℤ) ^ n) := by
  have h := dujella_unicity_two_odd_primes_unified hp hq hp_odd hq_odd hpq
    (f_max := 1) le_rfl hm hn (fun ⟨_, hm_e, hn_e⟩ => hnot_even ⟨hm_e, hn_e⟩)
  simpa using h

/-! ## Elementary Baker-Free Non-Existence of `D(-1)`-Quadruples `{1, b, c, k^2 + 1}` -/

/-- **Elementary Reduction from `D(-1)`-Quadruples `{1, b, c, k^2 + 1}` to Dujella Unicity**:
For every integer `k ≥ 2`, if `DujellaUnicityHolds k`, then there exist no integers `b, c` such
that `{1, b, c, k^2 + 1}` is a `D(-1)`-quadruple (completely avoiding Baker's linear forms in
logarithms). -/
theorem no_d_minus_one_quadruple_of_dujella_unicity {k : ℤ} (hk : 2 ≤ k)
    (huni : DujellaUnicityHolds k) (b c : ℤ) :
    ¬ IsDMinusOneQuadruple 1 b c (k ^ 2 + 1) := by
  rintro ⟨_, h1b, hbc, hcd, ⟨r₀, hr₀⟩, ⟨s₀, hs₀⟩, _, ⟨z₀, hz₀⟩, ⟨x₁₀, hx₁₀⟩, ⟨x₂₀, hx₂₀⟩⟩
  let r : ℤ := |r₀|
  let s : ℤ := |s₀|
  let z : ℤ := |z₀|
  let x₁ : ℤ := |x₁₀|
  let x₂ : ℤ := |x₂₀|
  have hb_eq : b = r ^ 2 + 1 := by
    have : r ^ 2 = r₀ ^ 2 := sq_abs r₀
    linarith
  have hc_eq : c = s ^ 2 + 1 := by
    have : s ^ 2 = s₀ ^ 2 := sq_abs s₀
    linarith
  have hr_nn : 0 ≤ r := abs_nonneg r₀
  have hs_nn : 0 ≤ s := abs_nonneg s₀
  have hz_nn : 0 ≤ z := abs_nonneg z₀
  have hx₁_nn : 0 ≤ x₁ := abs_nonneg x₁₀
  have hx₂_nn : 0 ≤ x₂ := abs_nonneg x₂₀
  have hr_pos : 1 ≤ r := by
    by_contra h0
    have : r = 0 := by omega
    rw [hb_eq, this] at h1b
    norm_num at h1b
  have hrs : r < s := by
    apply lt_of_sq_lt_sq_nonneg' hs_nn
    linarith
  have hsk : s < k := by
    apply lt_of_sq_lt_sq_nonneg' (by omega)
    linarith
  have hx₁_sol : x₁ ^ 2 - (k ^ 2 + 1) * r ^ 2 = k ^ 2 := by
    have : x₁ ^ 2 = x₁₀ ^ 2 := sq_abs x₁₀
    rw [this, ← hx₁₀, hb_eq]; ring
  have hx₂_sol : x₂ ^ 2 - (k ^ 2 + 1) * s ^ 2 = k ^ 2 := by
    have : x₂ ^ 2 = x₂₀ ^ 2 := sq_abs x₂₀
    rw [this, ← hx₂₀, hc_eq]; ring
  have hx₁_pos : 0 < x₁ := by
    by_contra h0
    have : x₁ = 0 := by omega
    rw [this] at hx₁_sol
    have : 0 < k ^ 2 + (k ^ 2 + 1) * r ^ 2 := by positivity
    linarith
  have hx₂_pos : 0 < x₂ := by
    by_contra h0
    have : x₂ = 0 := by omega
    rw [this] at hx₂_sol
    have : 0 < k ^ 2 + (k ^ 2 + 1) * s ^ 2 := by positivity
    linarith
  rcases eq_or_lt_of_le (show s ≤ k - 1 by omega) with hs_km1 | hs_lt_km1
  · have hr_le : r ≤ k - 2 := by omega
    have hz_eq : z ^ 2 = r ^ 2 + (r ^ 2 + 1) * (k - 1) ^ 2 := by
      have : z ^ 2 = z₀ ^ 2 := sq_abs z₀
      rw [this, ← hz₀, hb_eq, hc_eq, hs_km1]; ring
    have hx₁_eq : x₁ ^ 2 = k ^ 2 + (k ^ 2 + 1) * r ^ 2 := by linarith only [hx₁_sol]
    let u : ℤ := r - 1
    let t : ℤ := k - r - 2
    have hu_nn : 0 ≤ u := by dsimp [u]; omega
    have ht_nn : 0 ≤ t := by dsimp [t]; omega
    have hr_ut : r = u + 1 := by dsimp [u]; ring
    have hk_ut : k = u + t + 3 := by dsimp [u, t]; ring
    have hlow_sq : (z + r) ^ 2 < x₁ ^ 2 := by
      have hdiff_gt : 2 * r * z < x₁ ^ 2 - z ^ 2 - r ^ 2 := by
        have hpos_rhs : 0 ≤ x₁ ^ 2 - z ^ 2 - r ^ 2 := by
          have e : x₁ ^ 2 - z ^ 2 - r ^ 2 = 2 * k * r ^ 2 + 2 * k - 2 * r ^ 2 - 1 := by
            rw [hx₁_eq, hz_eq]; ring
          rw [e, hr_ut, hk_ut]
          have e2 : 2 * (u + t + 3) * (u + 1) ^ 2 + 2 * (u + t + 3) - 2 * (u + 1) ^ 2 - 1 =
              2 * u ^ 3 + 2 * t * u ^ 2 + 8 * u ^ 2 + 4 * t * u + 12 * u + 4 * t + 9 := by ring
          rw [e2]; positivity
        apply lt_of_sq_lt_sq_nonneg' hpos_rhs
        have hgap1 : (x₁ ^ 2 - z ^ 2 - r ^ 2) ^ 2 - (2 * r * z) ^ 2 =
            4 * t ^ 2 * u ^ 2 + 8 * t ^ 2 * u + 8 * t ^ 2 + 8 * t * u ^ 3 +
            36 * t * u ^ 2 + 56 * t * u + 40 * t + 12 * u ^ 3 + 48 * u ^ 2 + 72 * u + 45 := by
          have e : (2 * r * z) ^ 2 = 4 * r ^ 2 * z ^ 2 := by ring
          rw [e, hx₁_eq, hz_eq, hr_ut, hk_ut]; ring
        have hp1 : 0 < 4 * t ^ 2 * u ^ 2 + 8 * t ^ 2 * u + 8 * t ^ 2 + 8 * t * u ^ 3 +
            36 * t * u ^ 2 + 56 * t * u + 40 * t + 12 * u ^ 3 + 48 * u ^ 2 + 72 * u + 45 := by
          positivity
        linarith only [hgap1, hp1]
      linarith [show (z + r) ^ 2 = z ^ 2 + 2 * r * z + r ^ 2 by ring]
    have hhigh_sq : x₁ ^ 2 < (z + r + 1) ^ 2 := by
      have hdiff_lt : x₁ ^ 2 - z ^ 2 - (r + 1) ^ 2 < 2 * (r + 1) * z := by
        have habs_lt : |x₁ ^ 2 - z ^ 2 - (r + 1) ^ 2| < 2 * (r + 1) * z := by
          apply lt_of_sq_lt_sq_nonneg' (by positivity)
          rw [sq_abs]
          have hgap2 : (2 * (r + 1) * z) ^ 2 - (x₁ ^ 2 - z ^ 2 - (r + 1) ^ 2) ^ 2 =
              8 * t ^ 2 * u ^ 3 + 24 * t ^ 2 * u ^ 2 + 32 * t ^ 2 * u + 16 * t ^ 2 +
              16 * t * u ^ 4 + 88 * t * u ^ 3 + 184 * t * u ^ 2 + 192 * t * u + 80 * t +
              8 * u ^ 5 + 68 * u ^ 4 + 224 * u ^ 3 + 368 * u ^ 2 + 312 * u + 108 := by
            have e : (2 * (r + 1) * z) ^ 2 = 4 * (r + 1) ^ 2 * z ^ 2 := by ring
            rw [e, hx₁_eq, hz_eq, hr_ut, hk_ut]; ring
          have hp2 : 0 < 8 * t ^ 2 * u ^ 3 + 24 * t ^ 2 * u ^ 2 + 32 * t ^ 2 * u + 16 * t ^ 2 +
              16 * t * u ^ 4 + 88 * t * u ^ 3 + 184 * t * u ^ 2 + 192 * t * u + 80 * t +
              8 * u ^ 5 + 68 * u ^ 4 + 224 * u ^ 3 + 368 * u ^ 2 + 312 * u + 108 := by
            positivity
          linarith only [hgap2, hp2]
        exact lt_of_le_of_lt (le_abs_self _) habs_lt
      linarith [show (z + r + 1) ^ 2 = z ^ 2 + 2 * (r + 1) * z + (r + 1) ^ 2 by ring]
    have hlow : z + r < x₁ := lt_of_sq_lt_sq_nonneg' hx₁_nn hlow_sq
    have hhigh : x₁ < z + r + 1 := lt_of_sq_lt_sq_nonneg' (by positivity) hhigh_sq
    omega
  · have hexc₁ : IsExceptionalDujellaSolution k x₁ r :=
      ⟨hx₁_sol, hx₁_pos, by omega, by omega⟩
    have hexc₂ : IsExceptionalDujellaSolution k x₂ s :=
      ⟨hx₂_sol, hx₂_pos, by omega, hs_lt_km1⟩
    have hrs_eq := (huni hexc₁ hexc₂).2
    omega

/-- **Baker-Free Non-Existence of `D(-1)`-Quadruples `{1, b, c, (2 * p^m * q^n)^2 + 1}`**
for all distinct odd primes `p, q` and `m, n ≥ 1` with `¬(Even m ∧ Even n)`. -/
theorem no_d_minus_one_quadruple_two_mul_two_odd_prime_powers {p q m n : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hp_odd : p ≠ 2) (hq_odd : q ≠ 2) (hpq : p ≠ q)
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hnot_even : ¬ (Even m ∧ Even n)) (b c : ℤ) :
    ¬ IsDMinusOneQuadruple 1 b c ((2 * (p : ℤ) ^ m * (q : ℤ) ^ n) ^ 2 + 1) := by
  have hk_ge2 : 2 ≤ 2 * (p : ℤ) ^ m * (q : ℤ) ^ n := by
    have hp1 : 1 ≤ (p : ℤ) ^ m := one_le_pow₀ (by have := hp.two_le; omega)
    have hq1 : 1 ≤ (q : ℤ) ^ n := one_le_pow₀ (by have := hq.two_le; omega)
    nlinarith
  exact no_d_minus_one_quadruple_of_dujella_unicity hk_ge2
    (dujella_unicity_two_mul_two_odd_prime_powers hp hq hp_odd hq_odd hpq hm hn hnot_even) b c


theorem dujellaUnicityTwoMulTwoOddPrimePowers_aux : Claim.dujellaUnicityTwoMulTwoOddPrimePowers :=
  fun _ _ _ _ hp hq hp2 hq2 hpq hm hn hne =>
    dujella_unicity_two_mul_two_odd_prime_powers hp hq hp2 hq2 hpq hm hn hne

theorem dujellaPrimitiveUnicityThreePrimePowers_aux : Claim.dujellaPrimitiveUnicityThreePrimePowers :=
  fun _ _ _ _ _ _ _ ha hb hc hab hac hbc he1 hc1 he2 hc2 =>
    primitive_dujella_unicity_three_prime_powers ha hb hc hab hac hbc he1 hc1 he2 hc2

theorem dujellaUnicitySubfamilies_aux : Claim.dujellaUnicitySubfamilies :=
  ⟨fun _ ha => dujella_unicity_two_pow ha,
   fun _ _ hp hp2 hm => dujella_unicity_odd_prime_pow hp hp2 hm,
   fun _ _ hp hp2 hm => dujella_unicity_two_mul_odd_prime_pow hp hp2 hm,
   fun _ _ _ _ hp hq hp2 hq2 hpq hm hn =>
     dujella_unicity_two_odd_prime_powers hp hq hp2 hq2 hpq hm hn⟩

theorem noDMinusOneQuadrupleTwoMulTwoOddPrimePowers_aux :
    Claim.noDMinusOneQuadrupleTwoMulTwoOddPrimePowers :=
  fun _ _ _ _ b c hp hq hp2 hq2 hpq hm hn hne =>
    no_d_minus_one_quadruple_two_mul_two_odd_prime_powers hp hq hp2 hq2 hpq hm hn hne b c

end TruthMines.Results.DujellaPellianUnicity
