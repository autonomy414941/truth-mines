module

public import TruthMines.Results.DujellaPellianUnicity.CompositionAndDescent

/-!
# Universal Three-Split Exclusion and Primitive Unicity for `ω(k) ≤ 3`

This module establishes the pure-integer three-factor Pell product exclusion and deduces universal
primitive (`gcd(x, y) = 1`) unicity for Dujella's Pellian equation `x^2 - (k^2 + 1) * y^2 = k^2`
across all `k` with at most three distinct prime divisors (both odd `k = p^m * q^n * r^l` and even
`k = 2^a * p^m * q^n` for arbitrary exponents `a, m, n ≥ 1`).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.DujellaPellianUnicity

/-! ## Elementary Coprimality and Prime-Power Sign-Splitting Helpers -/

lemma mul_dvd_of_isCoprime {a b n : ℤ} (hcop : IsCoprime a b) (ha : a ∣ n) (hb : b ∣ n) :
    a * b ∣ n := by
  rcases hcop with ⟨ca, cb, hcab⟩
  rcases ha with ⟨qa, hqa⟩
  rcases hb with ⟨qb, hqb⟩
  refine ⟨ca * qb + cb * qa, ?_⟩
  calc
    n = n * (ca * a + cb * b) := by rw [hcab]; ring
    _ = ca * a * n + cb * b * n := by ring
    _ = ca * a * (b * qb) + cb * b * (a * qa) := by nth_rw 1 [hqb]; nth_rw 1 [hqa]
    _ = a * b * (ca * qb + cb * qa) := by ring

lemma dvd_of_isCoprime_dvd_mul {a b c : ℤ} (hcop : IsCoprime a b) (hdvd : a ∣ b * c) :
    a ∣ c := by
  rcases hcop with ⟨ca, cb, hcab⟩
  rcases hdvd with ⟨q, hq⟩
  refine ⟨ca * c + cb * q, ?_⟩
  calc
    c = (ca * a + cb * b) * c := by rw [hcab]; ring
    _ = ca * c * a + cb * (b * c) := by ring
    _ = ca * c * a + cb * (a * q) := by rw [hq]
    _ = a * (ca * c + cb * q) := by ring

lemma isCoprime_of_dvd_right {a b d : ℤ} (hcop : IsCoprime a b) (hd : d ∣ b) :
    IsCoprime a d := by
  rcases hcop with ⟨ca, cb, hcab⟩
  rcases hd with ⟨q, hq⟩
  refine ⟨ca, cb * q, ?_⟩
  calc
    ca * a + cb * q * d = ca * a + cb * (d * q) := by ring
    _ = ca * a + cb * b := by rw [← hq]
    _ = 1 := hcab

lemma not_dvd_of_isCoprime_of_ge_two {a b : ℤ} (ha : 2 ≤ a) (hcop : IsCoprime a b) :
    ¬ (a ∣ b) := by
  rintro ⟨q, hq⟩
  rcases hcop with ⟨ca, cb, hcab⟩
  have h1 : a ∣ (1 : ℤ) := ⟨ca + cb * q, by rw [← hcab, hq]; ring⟩
  have hle : a ≤ 1 := Int.le_of_dvd (by norm_num) h1
  linarith

lemma isCoprime_natPrime_of_not_dvd {p : ℕ} (hp : Nat.Prime p) {x : ℤ}
    (hndvd : ¬ ((p : ℤ) ∣ x)) : IsCoprime (p : ℤ) x := by
  have hdvd_p : Int.gcd (p : ℤ) x ∣ p := by
    have h1 : ((Int.gcd (p : ℤ) x : ℕ) : ℤ) ∣ (p : ℤ) := Int.gcd_dvd_left (p : ℤ) x
    have h2 : (Int.gcd (p : ℤ) x : ℕ) ∣ (p : ℤ).natAbs := Int.natAbs_dvd_natAbs.mpr h1
    simpa using h2
  rcases (Nat.dvd_prime hp).mp hdvd_p with hgcd1 | hgcdp
  · refine ⟨Int.gcdA (p : ℤ) x, Int.gcdB (p : ℤ) x, ?_⟩
    have hbez := Int.gcd_eq_gcd_ab (p : ℤ) x
    rw [hgcd1] at hbez
    have h1 : (1 : ℤ) = (p : ℤ) * Int.gcdA (p : ℤ) x + x * Int.gcdB (p : ℤ) x := by
      simpa using hbez
    linear_combination -h1
  · exfalso
    apply hndvd
    have h2 : ((Int.gcd (p : ℤ) x : ℕ) : ℤ) ∣ x := Int.gcd_dvd_right (p : ℤ) x
    rw [hgcdp] at h2
    exact h2

lemma natPrime_dvd_mul {p : ℕ} (hp : Nat.Prime p) {a b : ℤ} (h : (p : ℤ) ∣ a * b) :
    (p : ℤ) ∣ a ∨ (p : ℤ) ∣ b := by
  by_cases ha : (p : ℤ) ∣ a
  · exact Or.inl ha
  · exact Or.inr (dvd_of_isCoprime_dvd_mul (isCoprime_natPrime_of_not_dvd hp ha) h)

lemma isCoprime_pow_of_distinct_natPrime {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hne : p ≠ q) (m n : ℕ) :
    IsCoprime ((p : ℤ) ^ m) ((q : ℤ) ^ n) := by
  have hndvd : ¬ ((p : ℤ) ∣ (q : ℤ)) := by
    intro hd
    have hnat : p ∣ q := by
      have := Int.natAbs_dvd_natAbs.mpr hd
      simpa using this
    rcases (Nat.dvd_prime hq).mp hnat with hp1 | hpq
    · exact hp.ne_one hp1
    · exact hne hpq
  exact (isCoprime_natPrime_of_not_dvd hp hndvd).pow_left.pow_right

/-- Local sign splitting at an odd prime power `p^m`: if `p` is an odd prime, `gcd(u, p) = 1`,
and `(p^m)^2 ∣ (u^2 - v^2)`, then `(p^m)^2 ∣ (u - v)` or `(p^m)^2 ∣ (u + v)`. -/
theorem odd_prime_pow_sign_split {p : ℕ} (hp : Nat.Prime p) (hp_odd : p ≠ 2) (m : ℕ)
    {u v : ℤ} (hcop_up : IsCoprime u (p : ℤ))
    (hdvd : ((p : ℤ) ^ m) ^ 2 ∣ (u ^ 2 - v ^ 2)) :
    ((p : ℤ) ^ m) ^ 2 ∣ (u - v) ∨ ((p : ℤ) ^ m) ^ 2 ∣ (u + v) := by
  have hp_ge3 : 3 ≤ (p : ℤ) := by
    have h2 : 2 ≤ p := hp.two_le
    omega
  have hnot_both : ¬ ((p : ℤ) ∣ (u - v) ∧ (p : ℤ) ∣ (u + v)) := by
    rintro ⟨⟨q1, hq1⟩, ⟨q2, hq2⟩⟩
    have hdvd_2u : (p : ℤ) ∣ 2 * u := ⟨q1 + q2, by linarith⟩
    rcases natPrime_dvd_mul hp hdvd_2u with hd2 | hdu
    · have hle : (p : ℤ) ≤ 2 := Int.le_of_dvd (by norm_num) hd2
      linarith
    · exact not_dvd_of_isCoprime_of_ge_two (by omega) hcop_up.symm hdu
  have hprod : ((p : ℤ) ^ m) ^ 2 ∣ (u - v) * (u + v) := by
    simpa [show u ^ 2 - v ^ 2 = (u - v) * (u + v) by ring] using hdvd
  by_cases h1 : (p : ℤ) ∣ (u - v)
  · have h2 : ¬ ((p : ℤ) ∣ (u + v)) := fun h => hnot_both ⟨h1, h⟩
    have hcop2 : IsCoprime (((p : ℤ) ^ m) ^ 2) (u + v) :=
      (isCoprime_natPrime_of_not_dvd hp h2).pow_left.pow_left
    left
    apply dvd_of_isCoprime_dvd_mul hcop2
    simpa [mul_comm] using hprod
  · have hcop1 : IsCoprime (((p : ℤ) ^ m) ^ 2) (u - v) :=
      (isCoprime_natPrime_of_not_dvd hp h1).pow_left.pow_left
    right
    exact dvd_of_isCoprime_dvd_mul hcop1 hprod

lemma odd_of_isCoprime_two {x : ℤ} (h : IsCoprime x (2 : ℤ)) : ∃ q : ℤ, x = 2 * q + 1 := by
  rcases Int.even_or_odd x with ⟨q, hq⟩ | ⟨q, hq⟩
  · exfalso
    apply not_dvd_of_isCoprime_of_ge_two (by norm_num : (2 : ℤ) ≤ 2) h.symm
    exact ⟨q, by linarith⟩
  · exact ⟨q, hq⟩

/-- For any odd integers `u, v`, either `4 ∣ (u - v)` or `4 ∣ (u + v)`. -/
theorem four_dvd_sub_or_add_of_odd {u v : ℤ}
    (hu : IsCoprime u (2 : ℤ)) (hv : IsCoprime v (2 : ℤ)) :
    (4 : ℤ) ∣ (u - v) ∨ (4 : ℤ) ∣ (u + v) := by
  rcases odd_of_isCoprime_two hu with ⟨qu, rfl⟩
  rcases odd_of_isCoprime_two hv with ⟨qv, rfl⟩
  rcases Int.even_or_odd (qu - qv) with ⟨r, hr⟩ | ⟨r, hr⟩
  · left
    refine ⟨r, ?_⟩
    linarith
  · right
    refine ⟨qu - r, ?_⟩
    linarith

/-- Local 2-adic sign splitting at the full 2-power `(2^a)^2` (`a ≥ 1`): when `k₁ = 2^a * m₁` and
`k = s * k₁` with `s, m₁` odd (`2^a ‖ k`), any solution `u^2 - (k^2 + 1) * v^2 = k₁^2` with `u, v`
odd satisfies `(2^a)^2 ∣ (u - v) ∨ (2^a)^2 ∣ (u + v)`. -/
theorem two_pow_sign_split {a : ℕ} (ha : 1 ≤ a) {s m₁ k k₁ u v : ℤ}
    (hs : IsCoprime s (2 : ℤ)) (hm₁ : IsCoprime m₁ (2 : ℤ))
    (hk₁ : k₁ = (2 : ℤ) ^ a * m₁) (hk : k = s * k₁)
    (hu : IsCoprime u (2 : ℤ)) (hv : IsCoprime v (2 : ℤ))
    (hsol : u ^ 2 - (k ^ 2 + 1) * v ^ 2 = k₁ ^ 2) :
    ((2 : ℤ) ^ a) ^ 2 ∣ (u - v) ∨ ((2 : ℤ) ^ a) ^ 2 ∣ (u + v) := by
  rcases odd_of_isCoprime_two hs with ⟨qs, hqs⟩
  rcases odd_of_isCoprime_two hm₁ with ⟨qm, hqm⟩
  rcases odd_of_isCoprime_two hu with ⟨qu, hqu⟩
  rcases odd_of_isCoprime_two hv with ⟨qv, hqv⟩
  have h2_factor : 2 * ((2 : ℤ) ^ a) ^ 2 ∣ (u ^ 2 - v ^ 2) := by
    have heven : ∃ w : ℤ, m₁ ^ 2 + s ^ 2 * m₁ ^ 2 * v ^ 2 = 2 * w := by
      have hm_sq : ∃ wm : ℤ, m₁ ^ 2 = 2 * wm + 1 :=
        ⟨2 * qm ^ 2 + 2 * qm, by rw [hqm]; ring⟩
      have hsv_sq : ∃ wsv : ℤ, s ^ 2 * m₁ ^ 2 * v ^ 2 = 2 * wsv + 1 := by
        rcases hm_sq with ⟨wm, hwm⟩
        have hs_sq : s ^ 2 = 2 * (2 * qs ^ 2 + 2 * qs) + 1 := by rw [hqs]; ring
        have hv_sq : v ^ 2 = 2 * (2 * qv ^ 2 + 2 * qv) + 1 := by rw [hqv]; ring
        refine ⟨(2 * qs ^ 2 + 2 * qs) * m₁ ^ 2 * v ^ 2 + wm * v ^ 2 + 2 * qv ^ 2 + 2 * qv, ?_⟩
        calc
          s ^ 2 * m₁ ^ 2 * v ^ 2
              = (2 * (2 * qs ^ 2 + 2 * qs) + 1) * m₁ ^ 2 * v ^ 2 := by rw [hs_sq]
          _ = 2 * ((2 * qs ^ 2 + 2 * qs) * m₁ ^ 2 * v ^ 2) + (2 * wm + 1) * v ^ 2 := by
              rw [hwm]; ring
          _ = 2 * ((2 * qs ^ 2 + 2 * qs) * m₁ ^ 2 * v ^ 2 + wm * v ^ 2) +
                (2 * (2 * qv ^ 2 + 2 * qv) + 1) := by rw [hv_sq]; ring
          _ = 2 * ((2 * qs ^ 2 + 2 * qs) * m₁ ^ 2 * v ^ 2 + wm * v ^ 2 + 2 * qv ^ 2 + 2 * qv) + 1 := by
              ring
      rcases hm_sq with ⟨wm, hwm⟩
      rcases hsv_sq with ⟨wsv, hwsv⟩
      exact ⟨wm + wsv + 1, by linarith⟩
    rcases heven with ⟨w, hw⟩
    refine ⟨w, ?_⟩
    have hid : u ^ 2 - v ^ 2 = ((2 : ℤ) ^ a) ^ 2 * (m₁ ^ 2 + s ^ 2 * m₁ ^ 2 * v ^ 2) := by
      have h1 : u ^ 2 - v ^ 2 = k₁ ^ 2 + k ^ 2 * v ^ 2 := by linarith
      rw [h1, hk, hk₁]
      ring
    rw [hid, hw]
    ring
  let ah : ℤ := qu - qv
  let bh : ℤ := qu + qv + 1
  have huv_sub : u - v = 2 * ah := by dsimp [ah]; rw [hqu, hqv]; ring
  have huv_add : u + v = 2 * bh := by dsimp [bh]; rw [hqu, hqv]; ring
  have hpow_split : 2 * ((2 : ℤ) ^ a) ^ 2 = 4 * (2 : ℤ) ^ (2 * a - 1) := by
    rcases Nat.exists_eq_add_of_le ha with ⟨a', rfl⟩
    have hsub : 2 * (1 + a') - 1 = 1 + (a' + a') := by omega
    rw [hsub, show 1 + a' = a' + 1 by omega]
    simp only [pow_add, pow_one, sq]
    ring
  have hdvd_ab : (2 : ℤ) ^ (2 * a - 1) ∣ ah * bh := by
    rcases h2_factor with ⟨q, hq⟩
    have h4 : 4 * (ah * bh) = 4 * ((2 : ℤ) ^ (2 * a - 1) * q) := by
      calc
        4 * (ah * bh) = (2 * ah) * (2 * bh) := by ring
        _ = (u - v) * (u + v) := by rw [← huv_sub, ← huv_add]
        _ = u ^ 2 - v ^ 2 := by ring
        _ = 2 * ((2 : ℤ) ^ a) ^ 2 * q := hq
        _ = 4 * ((2 : ℤ) ^ (2 * a - 1) * q) := by rw [hpow_split]; ring
    exact ⟨q, mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0) h4⟩
  have hpow_two : ((2 : ℤ) ^ a) ^ 2 = 2 * (2 : ℤ) ^ (2 * a - 1) := by linarith
  rcases Int.even_or_odd ah with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hbh_odd : bh = 2 * (qu - r) + 1 := by
      have : ah + bh = 2 * qu + 1 := by dsimp [ah, bh]; ring
      linarith
    have hcop_bh : IsCoprime ((2 : ℤ) ^ (2 * a - 1)) bh := by
      have h2_bh : IsCoprime (2 : ℤ) bh := ⟨-(qu - r), 1, by rw [hbh_odd]; ring⟩
      exact h2_bh.pow_left
    have hdvd_ah : (2 : ℤ) ^ (2 * a - 1) ∣ ah :=
      dvd_of_isCoprime_dvd_mul hcop_bh (by simpa [mul_comm] using hdvd_ab)
    rcases hdvd_ah with ⟨qa, hqa⟩
    left
    refine ⟨qa, ?_⟩
    rw [huv_sub, hqa, hpow_two]
    ring
  · have hcop_ah : IsCoprime ((2 : ℤ) ^ (2 * a - 1)) ah := by
      have h2_ah : IsCoprime (2 : ℤ) ah := ⟨-r, 1, by rw [hr]; ring⟩
      exact h2_ah.pow_left
    have hdvd_bh : (2 : ℤ) ^ (2 * a - 1) ∣ bh :=
      dvd_of_isCoprime_dvd_mul hcop_ah hdvd_ab
    rcases hdvd_bh with ⟨qb, hqb⟩
    right
    refine ⟨qb, ?_⟩
    rw [huv_add, hqb, hpow_two]
    ring

/-! ## Signed Factor Splits and Split-Preserving Strip Descent -/

/-- A signed exceptional Pell solution `(u, w)` on `k = f * g` with `f^2 ∣ (u + w)` and
`g^2 ∣ (u - w)`. -/
structure SignedFactorSplit (f g u w : ℤ) : Prop where
  hu_pos : 0 < u
  hw_ge : 1 ≤ |w|
  hw_le : |w| ≤ f * g - 2
  hsol : u ^ 2 - ((f * g) ^ 2 + 1) * w ^ 2 = (f * g) ^ 2
  hdvd_add : f ^ 2 ∣ (u + w)
  hdvd_sub : g ^ 2 ∣ (u - w)

/-- Split-preserving descent on `X^2 - (k^2 + 1) * Y^2 = k^2` (`k = f * g`, `f, g ≥ 2` coprime):
any solution `(X, Y)` with `f^2 ∣ (X + Y)` and `g^2 ∣ (X - Y)` descends under `η = (2k^2 + 1) +
2k√(k^2 + 1)` to a `SignedFactorSplit f g u₀ w₀` (`1 ≤ |w₀| ≤ k - 2`). -/
theorem descent_split_solution_aux :
    ∀ (Y_nat : ℕ) {f g X Y : ℤ},
      2 ≤ f →
      2 ≤ g →
      IsCoprime f g →
      Y.natAbs = Y_nat →
      0 < X →
      X ^ 2 - ((f * g) ^ 2 + 1) * Y ^ 2 = (f * g) ^ 2 →
      f ^ 2 ∣ (X + Y) →
      g ^ 2 ∣ (X - Y) →
      ∃ u₀ w₀ : ℤ, SignedFactorSplit f g u₀ w₀
  | 0, f, g, X, Y, hf, hg, hcop, hYnat, hXpos, hsol, hdvd_add, _hdvd_sub => by
      exfalso
      have hY0 : Y = 0 := Int.natAbs_eq_zero.mp hYnat
      subst hY0
      have hk_pos : 0 < f * g := by positivity
      have hX_eq : X = f * g := by
        have : X ^ 2 = (f * g) ^ 2 := by linarith
        nlinarith
      rw [hX_eq, add_zero] at hdvd_add
      rcases hdvd_add with ⟨q, hq⟩
      have hf_dvd_g : f ∣ g := by
        have hmul : f * g = f * (f * q) := by linarith [show f ^ 2 * q = f * (f * q) by ring]
        have hgeq : g = f * q := mul_left_cancel₀ (by linarith : f ≠ 0) hmul
        exact ⟨q, hgeq⟩
      exact not_dvd_of_isCoprime_of_ge_two hf hcop hf_dvd_g
  | n + 1, f, g, X, Y, hf, hg, hcop, hYnat, hXpos, hsol, hdvd_add, hdvd_sub => by
      let k : ℤ := f * g
      have hk_ge : 4 ≤ k := by dsimp [k]; nlinarith
      have hYa_eq : |Y| = ((n + 1 : ℕ) : ℤ) := by
        rw [← Int.natCast_natAbs, hYnat]
      have hYa_ge1 : 1 ≤ |Y| := by
        rw [hYa_eq]; exact_mod_cast Nat.succ_pos n
      have hsol_k : X ^ 2 - (k ^ 2 + 1) * Y ^ 2 = k ^ 2 := hsol
      rcases lt_or_ge |Y| k with hlt_k | hge_k
      · rcases eq_or_lt_of_le (show |Y| ≤ k - 1 by omega) with h_eq_km1 | h_lt_km1
        · exfalso
          have hY_sq : Y ^ 2 = (k - 1) ^ 2 := by rw [← sq_abs, h_eq_km1]
          have hX_eq : X = k ^ 2 - k + 1 := by
            have : X ^ 2 = (k ^ 2 - k + 1) ^ 2 := by
              rw [hY_sq] at hsol_k; linarith
            have : 0 ≤ k ^ 2 - k + 1 := by nlinarith
            nlinarith
          rcases le_or_gt 0 Y with hY0 | hY0
          · have hY_val : Y = k - 1 := by rw [abs_of_nonneg hY0] at h_eq_km1; exact h_eq_km1
            have hdiff : X - Y = k ^ 2 - 2 * k + 2 := by linarith
            have hg_k2 : g ^ 2 ∣ k ^ 2 := ⟨f ^ 2, by dsimp [k]; ring⟩
            rcases hdvd_sub with ⟨q1, hq1⟩
            rcases hg_k2 with ⟨q2, hq2⟩
            have hg_2km1 : g ^ 2 ∣ (k - 1) * 2 := ⟨q2 - q1, by linarith⟩
            have hcop_g : IsCoprime (g ^ 2) (k - 1) := by
              have h1 : IsCoprime g (k - 1) := ⟨f, -1, by dsimp [k]; ring⟩
              exact h1.pow_left
            have hg_2 : g ^ 2 ∣ (2 : ℤ) := dvd_of_isCoprime_dvd_mul hcop_g hg_2km1
            have hle : g ^ 2 ≤ 2 := Int.le_of_dvd (by norm_num) hg_2
            nlinarith
          · have hY_val : Y = -(k - 1) := by
              rw [abs_of_neg hY0] at h_eq_km1; linarith
            have hsum : X + Y = k ^ 2 - 2 * k + 2 := by linarith
            have hf_k2 : f ^ 2 ∣ k ^ 2 := ⟨g ^ 2, by dsimp [k]; ring⟩
            rcases hdvd_add with ⟨q1, hq1⟩
            rcases hf_k2 with ⟨q2, hq2⟩
            have hf_2km1 : f ^ 2 ∣ (k - 1) * 2 := ⟨q2 - q1, by linarith⟩
            have hcop_f : IsCoprime (f ^ 2) (k - 1) := by
              have h1 : IsCoprime f (k - 1) := ⟨g, -1, by dsimp [k]; ring⟩
              exact h1.pow_left
            have hf_2 : f ^ 2 ∣ (2 : ℤ) := dvd_of_isCoprime_dvd_mul hcop_f hf_2km1
            have hle : f ^ 2 ≤ 2 := Int.le_of_dvd (by norm_num) hf_2
            nlinarith
        · exact ⟨X, Y, hXpos, hYa_ge1, by dsimp [k] at h_lt_km1; omega, hsol, hdvd_add, hdvd_sub⟩
      · have hX_gt : k * |Y| < X := by
          apply lt_of_sq_lt_sq_nonneg' (le_of_lt hXpos)
          have : X ^ 2 - (k * |Y|) ^ 2 = k ^ 2 + Y ^ 2 := by
            rw [mul_pow, sq_abs]; linear_combination hsol_k
          have : 0 < k ^ 2 + Y ^ 2 := by positivity
          linarith
        have hX_lt : k * X < (k ^ 2 + 1) * |Y| := by
          apply lt_of_sq_lt_sq_nonneg' (by positivity)
          have hY2_ge : k ^ 2 ≤ Y ^ 2 := by
            rw [← sq_abs Y]; nlinarith [hk_ge, hge_k]
          have hid : ((k ^ 2 + 1) * |Y|) ^ 2 - (k * X) ^ 2 =
              (k ^ 2 + 1) * Y ^ 2 - k ^ 4 := by
            rw [mul_pow, sq_abs]; linear_combination -(k ^ 2) * hsol_k
          have : 0 < (k ^ 2 + 1) * Y ^ 2 - k ^ 4 := by nlinarith [hk_ge, hY2_ge]
          linarith
        rcases le_or_gt 0 Y with hY_pos | hY_neg
        · have hYa_Y : |Y| = Y := abs_of_nonneg hY_pos
          let X' : ℤ := (2 * k ^ 2 + 1) * X - 2 * k * (k ^ 2 + 1) * Y
          let Y' : ℤ := (2 * k ^ 2 + 1) * Y - 2 * k * X
          have hY'_abs : |Y'| < |Y| := by
            rw [abs_lt, hYa_Y]
            dsimp [Y']
            rw [hYa_Y] at hX_gt hX_lt
            have h2k : 0 < 2 * k := by omega
            have hm1 : 2 * k * (k * Y) < 2 * k * X := mul_lt_mul_of_pos_left hX_gt h2k
            constructor <;> linarith
          have hY'_nat : ((2 * (f * g) ^ 2 + 1) * Y - 2 * (f * g) * X).natAbs < n + 1 := by
            have h1 : (Y'.natAbs : ℤ) < ((n + 1 : ℕ) : ℤ) := by
              rw [Int.natCast_natAbs, ← hYa_eq]; exact hY'_abs
            exact_mod_cast h1
          have hsol' : X' ^ 2 - (k ^ 2 + 1) * Y' ^ 2 = k ^ 2 := by
            dsimp [X', Y']; linear_combination hsol_k
          have hX'_pos : 0 < X' := by
            have hsq : (2 * k * (k ^ 2 + 1) * Y) ^ 2 < ((2 * k ^ 2 + 1) * X) ^ 2 := by
              have hid : ((2 * k ^ 2 + 1) * X) ^ 2 - (2 * k * (k ^ 2 + 1) * Y) ^ 2 =
                  (2 * k ^ 2 + 1) ^ 2 * k ^ 2 + (k ^ 2 + 1) * Y ^ 2 := by
                linear_combination ((2 * k ^ 2 + 1) ^ 2) * hsol_k
              have : 0 < (2 * k ^ 2 + 1) ^ 2 * k ^ 2 + (k ^ 2 + 1) * Y ^ 2 := by positivity
              linarith
            have hlt' := lt_of_sq_lt_sq_nonneg' (by positivity) hsq
            dsimp [X']; linarith
          have hdvd_add' : f ^ 2 ∣ (X' + Y') := by
            rcases hdvd_add with ⟨qa, hqa⟩
            refine ⟨(2 * k ^ 2 - 2 * k + 1) * qa - 2 * f * g ^ 3 * Y, ?_⟩
            have hid : X' + Y' = (2 * k ^ 2 - 2 * k + 1) * (X + Y) - 2 * k ^ 3 * Y := by
              dsimp [X', Y']; ring
            rw [hid, hqa]
            dsimp [k]; ring
          have hdvd_sub' : g ^ 2 ∣ (X' - Y') := by
            rcases hdvd_sub with ⟨qb, hqb⟩
            refine ⟨(2 * k ^ 2 + 2 * k + 1) * qb - 2 * f ^ 3 * g * Y, ?_⟩
            have hid : X' - Y' = (2 * k ^ 2 + 2 * k + 1) * (X - Y) - 2 * k ^ 3 * Y := by
              dsimp [X', Y']; ring
            rw [hid, hqb]
            dsimp [k]; ring
          exact descent_split_solution_aux Y'.natAbs hf hg hcop rfl hX'_pos hsol' hdvd_add' hdvd_sub'
        · have hYa_Y : |Y| = -Y := abs_of_neg hY_neg
          let X' : ℤ := (2 * k ^ 2 + 1) * X + 2 * k * (k ^ 2 + 1) * Y
          let Y' : ℤ := (2 * k ^ 2 + 1) * Y + 2 * k * X
          have hY'_abs : |Y'| < |Y| := by
            rw [abs_lt, hYa_Y]
            dsimp [Y']
            rw [hYa_Y] at hX_gt hX_lt
            have h2k : 0 < 2 * k := by omega
            have hm1 : 2 * k * (k * (-Y)) < 2 * k * X := mul_lt_mul_of_pos_left hX_gt h2k
            constructor <;> linarith
          have hY'_nat : ((2 * (f * g) ^ 2 + 1) * Y + 2 * (f * g) * X).natAbs < n + 1 := by
            have h1 : (Y'.natAbs : ℤ) < ((n + 1 : ℕ) : ℤ) := by
              rw [Int.natCast_natAbs, ← hYa_eq]; exact hY'_abs
            exact_mod_cast h1
          have hsol' : X' ^ 2 - (k ^ 2 + 1) * Y' ^ 2 = k ^ 2 := by
            dsimp [X', Y']; linear_combination hsol_k
          have hX'_pos : 0 < X' := by
            have hsq : (2 * k * (k ^ 2 + 1) * (-Y)) ^ 2 < ((2 * k ^ 2 + 1) * X) ^ 2 := by
              have hid : ((2 * k ^ 2 + 1) * X) ^ 2 - (2 * k * (k ^ 2 + 1) * (-Y)) ^ 2 =
                  (2 * k ^ 2 + 1) ^ 2 * k ^ 2 + (k ^ 2 + 1) * Y ^ 2 := by
                linear_combination ((2 * k ^ 2 + 1) ^ 2) * hsol_k
              have : 0 < (2 * k ^ 2 + 1) ^ 2 * k ^ 2 + (k ^ 2 + 1) * Y ^ 2 := by positivity
              linarith
            have hlt' := lt_of_sq_lt_sq_nonneg' (by positivity) hsq
            dsimp [X']; linarith
          have hdvd_add' : f ^ 2 ∣ (X' + Y') := by
            rcases hdvd_add with ⟨qa, hqa⟩
            refine ⟨(2 * k ^ 2 + 2 * k + 1) * qa + 2 * f * g ^ 3 * Y, ?_⟩
            have hid : X' + Y' = (2 * k ^ 2 + 2 * k + 1) * (X + Y) + 2 * k ^ 3 * Y := by
              dsimp [X', Y']; ring
            rw [hid, hqa]
            dsimp [k]; ring
          have hdvd_sub' : g ^ 2 ∣ (X' - Y') := by
            rcases hdvd_sub with ⟨qb, hqb⟩
            refine ⟨(2 * k ^ 2 - 2 * k + 1) * qb + 2 * f ^ 3 * g * Y, ?_⟩
            have hid : X' - Y' = (2 * k ^ 2 - 2 * k + 1) * (X - Y) + 2 * k ^ 3 * Y := by
              dsimp [X', Y']; ring
            rw [hid, hqb]
            dsimp [k]; ring
          exact descent_split_solution_aux Y'.natAbs hf hg hcop rfl hX'_pos hsol' hdvd_add' hdvd_sub'
termination_by Y_nat => Y_nat
decreasing_by all_goals exact hY'_nat

/-- Wrapper around `descent_split_solution_aux` handling arbitrary nonzero sign of `X`. -/
theorem descent_split_solution {f g X Y : ℤ} (hf : 2 ≤ f) (hg : 2 ≤ g) (hcop : IsCoprime f g)
    (hsol : X ^ 2 - ((f * g) ^ 2 + 1) * Y ^ 2 = (f * g) ^ 2)
    (hdvd_add : f ^ 2 ∣ (X + Y)) (hdvd_sub : g ^ 2 ∣ (X - Y)) :
    ∃ u₀ w₀ : ℤ, SignedFactorSplit f g u₀ w₀ := by
  have hX_ne : X ≠ 0 := by
    intro h0
    rw [h0] at hsol
    have : 0 < (f * g) ^ 2 + ((f * g) ^ 2 + 1) * Y ^ 2 := by positivity
    linarith
  rcases lt_or_gt_of_ne hX_ne with hX_neg | hX_pos
  · rcases hdvd_add with ⟨qa, hqa⟩
    rcases hdvd_sub with ⟨qb, hqb⟩
    exact descent_split_solution_aux (-Y).natAbs hf hg hcop rfl (by linarith : 0 < -X)
      (by linear_combination hsol)
      ⟨-qa, by linarith⟩ ⟨-qb, by linarith⟩
  · exact descent_split_solution_aux Y.natAbs hf hg hcop rfl hX_pos hsol hdvd_add hdvd_sub

/-! ## The Universal Three-Split Exclusion Theorem -/

lemma eight_le_mul_three {a b c : ℤ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) :
    8 ≤ a * b * c := by
  have hab : 4 ≤ a * b := by nlinarith
  nlinarith

private lemma split_basic_bounds {f g u w : ℤ} (hf : 2 ≤ f) (hg : 2 ≤ g)
    (S : SignedFactorSplit f g u w) :
    let k := f * g
    k * |w| + 1 ≤ u ∧ u ≤ k ^ 2 - k ∧ 0 < u + w ∧ 0 < u - w := by
  intro k
  have hk_ge : 4 ≤ k := by dsimp [k]; nlinarith
  have hsol : u ^ 2 - (k ^ 2 + 1) * |w| ^ 2 = k ^ 2 := by
    rw [sq_abs]; exact S.hsol
  have hu_gt : k * |w| < u := by
    apply lt_of_sq_lt_sq_nonneg' (le_of_lt S.hu_pos)
    have : u ^ 2 - (k * |w|) ^ 2 = k ^ 2 + |w| ^ 2 := by linear_combination hsol
    have : 0 < k ^ 2 + |w| ^ 2 := by positivity
    linarith
  have hu_lt : u < k ^ 2 - k + 1 := by
    apply lt_of_sq_lt_sq_nonneg' (by nlinarith)
    have hw_le : |w| ≤ k - 2 := S.hw_le
    have hw2_lt : |w| ^ 2 < (k - 1) ^ 2 := by nlinarith [abs_nonneg w, hk_ge]
    have hid : (k ^ 2 - k + 1) ^ 2 - u ^ 2 = (k ^ 2 + 1) * ((k - 1) ^ 2 - |w| ^ 2) := by
      linear_combination -hsol
    nlinarith
  have hw_lt_u : |w| < u := by nlinarith [S.hw_ge]
  have hw_bounds : -u < w ∧ w < u := abs_lt.mp hw_lt_u
  exact ⟨by omega, by omega, by linarith, by linarith⟩

private lemma three_splits_local_div {k d : ℤ} (f g1 g2 uf wf ug1 wg1 ug2 wg2 : ℤ)
    (hfk : f * g1 * g2 = k) (hd : d = k ^ 2 + 1)
    (hf_add : f ^ 2 ∣ (uf + wf))
    (hg1_sub : (f * g2) ^ 2 ∣ (ug1 - wg1))
    (hg2_sub : (f * g1) ^ 2 ∣ (ug2 - wg2)) :
    f ^ 2 ∣ (uf * ug1 * ug2 + d * (uf * wg1 * wg2 + wf * ug1 * wg2 + wf * wg1 * ug2)) ∧
    f ^ 2 ∣ (uf * ug1 * wg2 + uf * wg1 * ug2 + wf * ug1 * ug2 + d * wf * wg1 * wg2) ∧
    f ^ 4 ∣ ((uf * ug1 * ug2 + d * (uf * wg1 * wg2 + wf * ug1 * wg2 + wf * wg1 * ug2)) -
             (uf * ug1 * wg2 + uf * wg1 * ug2 + wf * ug1 * ug2 + d * wf * wg1 * wg2)) := by
  rcases hf_add with ⟨Rf, hRf⟩
  rcases hg1_sub with ⟨Sg1, hSg1⟩
  rcases hg2_sub with ⟨Sg2, hSg2⟩
  have huf : uf = f ^ 2 * Rf - wf := by linarith
  have hug1 : ug1 = wg1 + f ^ 2 * g2 ^ 2 * Sg1 := by linarith
  have hug2 : ug2 = wg2 + f ^ 2 * g1 ^ 2 * Sg2 := by linarith
  have hd_eq : d = f ^ 2 * g1 ^ 2 * g2 ^ 2 + 1 := by
    rw [hd, ← hfk]; ring
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨Rf * Sg1 * Sg2 * f ^ 4 * g1 ^ 2 * g2 ^ 2 + 2 * Rf * wg1 * wg2 +
      f ^ 2 * (Rf * Sg1 * g2 ^ 2 * wg2 + Rf * Sg2 * g1 ^ 2 * wg1 +
        Rf * g1 ^ 2 * g2 ^ 2 * wg1 * wg2 - Sg1 * Sg2 * g1 ^ 2 * g2 ^ 2 * wf +
        Sg1 * g1 ^ 2 * g2 ^ 4 * wf * wg2 + Sg2 * g1 ^ 4 * g2 ^ 2 * wf * wg1) +
      g1 ^ 2 * g2 ^ 2 * wf * wg1 * wg2, ?_⟩
    rw [huf, hug1, hug2, hd_eq]; ring
  · refine ⟨2 * Rf * wg1 * wg2 +
      f ^ 2 * (Rf * Sg1 * g2 ^ 2 * wg2 + Rf * Sg2 * g1 ^ 2 * wg1 +
        Sg1 * Sg2 * g1 ^ 2 * g2 ^ 2 * wf) +
      g1 ^ 2 * g2 ^ 2 * wf * wg1 * wg2, ?_⟩
    rw [huf, hug1, hug2, hd_eq]; ring
  · refine ⟨Rf * Sg1 * Sg2 * f ^ 2 * g1 ^ 2 * g2 ^ 2 + Rf * g1 ^ 2 * g2 ^ 2 * wg1 * wg2 -
      2 * Sg1 * Sg2 * g1 ^ 2 * g2 ^ 2 * wf + Sg1 * g1 ^ 2 * g2 ^ 4 * wf * wg2 +
      Sg2 * g1 ^ 4 * g2 ^ 2 * wf * wg1, ?_⟩
    rw [huf, hug1, hug2, hd_eq]; ring

private lemma three_splits_bounds {a b c u₁ w₁ u₂ w₂ u₃ w₃ : ℤ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (S₁ : SignedFactorSplit a (b * c) u₁ w₁)
    (S₂ : SignedFactorSplit b (a * c) u₂ w₂)
    (S₃ : SignedFactorSplit c (a * b) u₃ w₃) :
    let k := a * b * c
    let d := k ^ 2 + 1
    let Prat := u₁ * u₂ * u₃ + d * (u₁ * w₂ * w₃ + w₁ * u₂ * w₃ + w₁ * w₂ * u₃)
    let Pirr := u₁ * u₂ * w₃ + u₁ * w₂ * u₃ + w₁ * u₂ * u₃ + d * w₁ * w₂ * w₃
    0 < Prat ∧ Prat < 4 * k ^ 6 - 4 * k ^ 5 ∧ |Pirr| < 4 * k ^ 5 - 4 * k ^ 4 := by
  have hk_ge : 8 ≤ a * b * c := eight_le_mul_three ha hb hc
  generalize hk_def : a * b * c = k at hk_ge ⊢
  dsimp only
  have hu1_pos : 0 < u₁ := S₁.hu_pos
  have hu2_pos : 0 < u₂ := S₂.hu_pos
  have hu3_pos : 0 < u₃ := S₃.hu_pos
  have hk1 : a * (b * c) = k := by rw [← hk_def]; ring
  have hk2 : b * (a * c) = k := by rw [← hk_def]; ring
  have hk3 : c * (a * b) = k := by rw [← hk_def]; ring
  have hsol1 : u₁ ^ 2 - (k ^ 2 + 1) * w₁ ^ 2 = k ^ 2 := by simpa [hk1] using S₁.hsol
  have hsol2 : u₂ ^ 2 - (k ^ 2 + 1) * w₂ ^ 2 = k ^ 2 := by simpa [hk2] using S₂.hsol
  have hsol3 : u₃ ^ 2 - (k ^ 2 + 1) * w₃ ^ 2 = k ^ 2 := by simpa [hk3] using S₃.hsol
  have hb1 := split_basic_bounds ha (by nlinarith : 2 ≤ b * c) S₁
  have hb2 := split_basic_bounds hb (by nlinarith : 2 ≤ a * c) S₂
  have hb3 := split_basic_bounds hc (by nlinarith : 2 ≤ a * b) S₃
  dsimp only at hb1 hb2 hb3
  rw [hk1] at hb1
  rw [hk2] at hb2
  rw [hk3] at hb3
  have hw1_le : |w₁| ≤ k - 2 := by simpa [hk1] using S₁.hw_le
  have hw2_le : |w₂| ≤ k - 2 := by simpa [hk2] using S₂.hw_le
  have hw3_le : |w₃| ≤ k - 2 := by simpa [hk3] using S₃.hw_le
  generalize hd_def : k ^ 2 + 1 = d at hsol1 hsol2 hsol3 ⊢
  have hd_pos : 0 < d := by rw [← hd_def]; positivity
  have hk2_pos : 0 < k ^ 2 := by positivity
  have hA12_pos : 0 < u₁ * u₂ + d * w₁ * w₂ := by
    have hu1_sq : d * w₁ ^ 2 < u₁ ^ 2 := by linarith only [hsol1, hk2_pos]
    have hu2_sq : d * w₂ ^ 2 < u₂ ^ 2 := by linarith only [hsol2, hk2_pos]
    have hprod : (d * w₁ ^ 2) * (d * w₂ ^ 2) < u₁ ^ 2 * u₂ ^ 2 :=
      mul_lt_mul' (le_of_lt hu1_sq) hu2_sq (by positivity) (by positivity)
    have hsq : (d * (w₁ * w₂)) ^ 2 < (u₁ * u₂) ^ 2 := by
      have e1 : (d * w₁ ^ 2) * (d * w₂ ^ 2) = (d * (w₁ * w₂)) ^ 2 := by ring
      have e2 : u₁ ^ 2 * u₂ ^ 2 = (u₁ * u₂) ^ 2 := by ring
      linarith only [hprod, e1, e2]
    have habs : |d * (w₁ * w₂)| < u₁ * u₂ := by
      apply lt_of_sq_lt_sq_nonneg' (by positivity)
      rw [sq_abs]; exact hsq
    have hneg := (abs_lt.mp habs).1
    linarith only [hneg]
  have hPrat_pos : 0 < u₁ * u₂ * u₃ + d * (u₁ * w₂ * w₃ + w₁ * u₂ * w₃ + w₁ * w₂ * u₃) := by
    have h12_norm : (u₁ * u₂ + d * w₁ * w₂) ^ 2 - d * (u₁ * w₂ + w₁ * u₂) ^ 2 = k ^ 4 := by
      linear_combination (u₂ ^ 2 - d * w₂ ^ 2) * hsol1 + (k ^ 2) * hsol2
    have hA_sq : d * (u₁ * w₂ + w₁ * u₂) ^ 2 < (u₁ * u₂ + d * w₁ * w₂) ^ 2 := by
      have hk4 : 0 < k ^ 4 := by positivity
      linarith only [h12_norm, hk4]
    have hu3_sq : d * w₃ ^ 2 < u₃ ^ 2 := by linarith only [hsol3, hk2_pos]
    have hprod : (d * (u₁ * w₂ + w₁ * u₂) ^ 2) * (d * w₃ ^ 2) <
        (u₁ * u₂ + d * w₁ * w₂) ^ 2 * u₃ ^ 2 :=
      mul_lt_mul' (le_of_lt hA_sq) hu3_sq (by positivity) (by positivity)
    have hsq : (d * ((u₁ * w₂ + w₁ * u₂) * w₃)) ^ 2 < ((u₁ * u₂ + d * w₁ * w₂) * u₃) ^ 2 := by
      have e1 : (d * (u₁ * w₂ + w₁ * u₂) ^ 2) * (d * w₃ ^ 2) =
          (d * ((u₁ * w₂ + w₁ * u₂) * w₃)) ^ 2 := by ring
      have e2 : (u₁ * u₂ + d * w₁ * w₂) ^ 2 * u₃ ^ 2 =
          ((u₁ * u₂ + d * w₁ * w₂) * u₃) ^ 2 := by ring
      linarith only [hprod, e1, e2]
    have habs : |d * ((u₁ * w₂ + w₁ * u₂) * w₃)| < (u₁ * u₂ + d * w₁ * w₂) * u₃ := by
      apply lt_of_sq_lt_sq_nonneg' (by positivity)
      rw [sq_abs]; exact hsq
    have hneg := (abs_lt.mp habs).1
    have hid : u₁ * u₂ * u₃ + d * (u₁ * w₂ * w₃ + w₁ * u₂ * w₃ + w₁ * w₂ * u₃) =
        (u₁ * u₂ + d * w₁ * w₂) * u₃ + d * ((u₁ * w₂ + w₁ * u₂) * w₃) := by ring
    linarith only [hneg, hid]
  have hPrat_lt : u₁ * u₂ * u₃ + d * (u₁ * w₂ * w₃ + w₁ * u₂ * w₃ + w₁ * w₂ * u₃) <
      4 * k ^ 6 - 4 * k ^ 5 := by
    have h1 : u₁ * u₂ * u₃ ≤ (k ^ 2 - k) ^ 3 := by
      have h12 : u₁ * u₂ ≤ (k ^ 2 - k) * (k ^ 2 - k) :=
        mul_le_mul hb1.2.1 hb2.2.1 (le_of_lt hu2_pos) (by nlinarith only [hk_ge])
      calc
        u₁ * u₂ * u₃ ≤ ((k ^ 2 - k) * (k ^ 2 - k)) * (k ^ 2 - k) :=
          mul_le_mul h12 hb3.2.1 (le_of_lt hu3_pos) (by nlinarith only [hk_ge])
        _ = (k ^ 2 - k) ^ 3 := by ring
    have hw_term : ∀ (u wa wb : ℤ), 0 < u → u ≤ k ^ 2 - k → |wa| ≤ k - 2 → |wb| ≤ k - 2 →
        u * wa * wb ≤ (k ^ 2 - k) * (k - 2) ^ 2 := by
      intro u wa wb hu_p hu_b hwa hwb
      have hab_abs : |wa * wb| ≤ (k - 2) ^ 2 := by
        rw [abs_mul]
        calc |wa| * |wb| ≤ (k - 2) * (k - 2) :=
              mul_le_mul hwa hwb (abs_nonneg wb) (by omega)
          _ = (k - 2) ^ 2 := by ring
      have hle_abs : wa * wb ≤ (k - 2) ^ 2 := le_trans (le_abs_self _) hab_abs
      calc
        u * wa * wb = u * (wa * wb) := by ring
        _ ≤ u * (k - 2) ^ 2 := mul_le_mul_of_nonneg_left hle_abs (le_of_lt hu_p)
        _ ≤ (k ^ 2 - k) * (k - 2) ^ 2 := mul_le_mul_of_nonneg_right hu_b (by positivity)
    have ht1 := hw_term u₁ w₂ w₃ hu1_pos hb1.2.1 hw2_le hw3_le
    have ht2 : w₁ * u₂ * w₃ ≤ (k ^ 2 - k) * (k - 2) ^ 2 := by
      have h := hw_term u₂ w₁ w₃ hu2_pos hb2.2.1 hw1_le hw3_le
      have e : w₁ * u₂ * w₃ = u₂ * w₁ * w₃ := by ring
      linarith only [h, e]
    have ht3 : w₁ * w₂ * u₃ ≤ (k ^ 2 - k) * (k - 2) ^ 2 := by
      have h := hw_term u₃ w₁ w₂ hu3_pos hb3.2.1 hw1_le hw2_le
      have e : w₁ * w₂ * u₃ = u₃ * w₁ * w₂ := by ring
      linarith only [h, e]
    have h3 : u₁ * w₂ * w₃ + w₁ * u₂ * w₃ + w₁ * w₂ * u₃ ≤ 3 * ((k ^ 2 - k) * (k - 2) ^ 2) := by
      linarith only [ht1, ht2, ht3]
    have h3d := mul_le_mul_of_nonneg_left h3 (le_of_lt hd_pos)
    have hsum_le : u₁ * u₂ * u₃ + d * (u₁ * w₂ * w₃ + w₁ * u₂ * w₃ + w₁ * w₂ * u₃) ≤
        (k ^ 2 - k) ^ 3 + (k ^ 2 + 1) * (3 * ((k ^ 2 - k) * (k - 2) ^ 2)) := by
      nth_rw 2 [← hd_def] at h3d
      linarith only [h1, h3d]
    have hgap : 4 * k ^ 6 - 4 * k ^ 5 -
        ((k ^ 2 - k) ^ 3 + (k ^ 2 + 1) * (3 * ((k ^ 2 - k) * (k - 2) ^ 2))) =
        2 * k * (k - 1) * (7 * (k - 2) ^ 3 + 34 * (k - 2) ^ 2 + 58 * (k - 2) + 30) := by
      ring
    have hk1_p : 0 < k - 1 := by omega
    have hk2_p : 0 < k - 2 := by omega
    have hg_pos : 0 < 2 * k * (k - 1) * (7 * (k - 2) ^ 3 + 34 * (k - 2) ^ 2 + 58 * (k - 2) + 30) := by
      positivity
    linarith only [hsum_le, hgap, hg_pos]
  have hPirr_lt : |u₁ * u₂ * w₃ + u₁ * w₂ * u₃ + w₁ * u₂ * u₃ + d * w₁ * w₂ * w₃| <
      4 * k ^ 5 - 4 * k ^ 4 := by
    have hu_term : ∀ (ua ub w : ℤ), 0 < ua → ua ≤ k ^ 2 - k → 0 < ub → ub ≤ k ^ 2 - k →
        |w| ≤ k - 2 → |ua * ub * w| ≤ (k ^ 2 - k) ^ 2 * (k - 2) := by
      intro ua ub w hua_p hua_b hub_p hub_b hw_b
      rw [abs_mul, abs_mul, abs_of_pos hua_p, abs_of_pos hub_p]
      have h12 : ua * ub ≤ (k ^ 2 - k) ^ 2 := by
        calc ua * ub ≤ (k ^ 2 - k) * (k ^ 2 - k) :=
              mul_le_mul hua_b hub_b (le_of_lt hub_p) (by nlinarith only [hk_ge])
          _ = (k ^ 2 - k) ^ 2 := by ring
      exact mul_le_mul h12 hw_b (abs_nonneg w) (by positivity)
    have hi1 := hu_term u₁ u₂ w₃ hu1_pos hb1.2.1 hu2_pos hb2.2.1 hw3_le
    have hi2 : |u₁ * w₂ * u₃| ≤ (k ^ 2 - k) ^ 2 * (k - 2) := by
      simpa [show u₁ * w₂ * u₃ = u₁ * u₃ * w₂ by ring] using
        hu_term u₁ u₃ w₂ hu1_pos hb1.2.1 hu3_pos hb3.2.1 hw2_le
    have hi3 : |w₁ * u₂ * u₃| ≤ (k ^ 2 - k) ^ 2 * (k - 2) := by
      simpa [show w₁ * u₂ * u₃ = u₂ * u₃ * w₁ by ring] using
        hu_term u₂ u₃ w₁ hu2_pos hb2.2.1 hu3_pos hb3.2.1 hw1_le
    have hi4 : |d * w₁ * w₂ * w₃| ≤ (k ^ 2 + 1) * (k - 2) ^ 3 := by
      have h12 : |w₁| * |w₂| ≤ (k - 2) * (k - 2) :=
        mul_le_mul hw1_le hw2_le (abs_nonneg w₂) (by omega)
      have h123 : |w₁| * |w₂| * |w₃| ≤ (k - 2) ^ 3 := by
        calc |w₁| * |w₂| * |w₃| ≤ ((k - 2) * (k - 2)) * (k - 2) :=
              mul_le_mul h12 hw3_le (abs_nonneg w₃) (by nlinarith only [hk_ge])
          _ = (k - 2) ^ 3 := by ring
      rw [show d * w₁ * w₂ * w₃ = d * (w₁ * w₂ * w₃) by ring,
          abs_mul, abs_of_pos hd_pos, abs_mul, abs_mul, ← hd_def]
      exact mul_le_mul_of_nonneg_left h123 (by positivity)
    have htri : |u₁ * u₂ * w₃ + u₁ * w₂ * u₃ + w₁ * u₂ * u₃ + d * w₁ * w₂ * w₃| ≤
        3 * ((k ^ 2 - k) ^ 2 * (k - 2)) + (k ^ 2 + 1) * (k - 2) ^ 3 := by
      have ht12 := abs_add_le (u₁ * u₂ * w₃) (u₁ * w₂ * u₃)
      have ht123 := abs_add_le (u₁ * u₂ * w₃ + u₁ * w₂ * u₃) (w₁ * u₂ * u₃)
      have ht1234 := abs_add_le (u₁ * u₂ * w₃ + u₁ * w₂ * u₃ + w₁ * u₂ * u₃) (d * w₁ * w₂ * w₃)
      linarith only [hi1, hi2, hi3, hi4, ht12, ht123, ht1234]
    have hgap : 4 * k ^ 5 - 4 * k ^ 4 -
        (3 * ((k ^ 2 - k) ^ 2 * (k - 2)) + (k ^ 2 + 1) * (k - 2) ^ 3) =
        2 * (7 * (k - 2) ^ 4 + 42 * (k - 2) ^ 3 + 94 * (k - 2) ^ 2 + 90 * (k - 2) + 32) := by
      ring
    have hk2_p : 0 < k - 2 := by omega
    have hg_pos : 0 < 2 * (7 * (k - 2) ^ 4 + 42 * (k - 2) ^ 3 + 94 * (k - 2) ^ 2 + 90 * (k - 2) + 32) := by
      positivity
    linarith only [htri, hgap, hg_pos]
  exact ⟨hPrat_pos, hPrat_lt, hPirr_lt⟩

private lemma neg_pell_T_eq_one {k Xs Ys T : ℤ} (hk : 8 ≤ k) (hXs_pos : 0 < Xs)
    (hXY_T : Xs = Ys + k ^ 2 * T) (hZT_pell : (Ys - T) ^ 2 - (k ^ 2 + 1) * T ^ 2 = -1)
    (hT_abs_lt : |T| < 4 * k ^ 2) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ Xs = k ^ 2 + ε * k + 1 ∧ Ys = ε * k + 1 := by
  have hT_abs_eq1 : |T| = 1 := by
    by_contra hne1
    rcases eq_or_lt_of_le (abs_nonneg T) with hT0 | hT_pos
    · have h0 : T = 0 := abs_eq_zero.mp hT0.symm
      rw [h0] at hZT_pell
      nlinarith
    · have hT_ge2 : 2 ≤ |T| := by omega
      let Z : ℤ := |Ys - T|
      have hZ_pell : Z ^ 2 - (k ^ 2 + 1) * |T| ^ 2 = -1 := by
        dsimp [Z]; rw [sq_abs, sq_abs]; exact hZT_pell
      have hZ_gt : k * |T| < Z := by
        apply lt_of_sq_lt_sq_nonneg' (abs_nonneg _)
        have : Z ^ 2 - (k * |T|) ^ 2 = |T| ^ 2 - 1 := by linear_combination hZ_pell
        nlinarith only [this, hT_ge2]
      let Z₁ : ℤ := (k ^ 2 + 1) * |T| - k * Z
      let T₁ : ℤ := Z - k * |T|
      have hT₁_pos : 1 ≤ T₁ := by dsimp [T₁]; omega
      have hZ₁_pos : 0 < Z₁ := by
        have hlt : k * Z < (k ^ 2 + 1) * |T| := by
          apply lt_of_sq_lt_sq_nonneg' (by positivity)
          have : ((k ^ 2 + 1) * |T|) ^ 2 - (k * Z) ^ 2 = (k ^ 2 + 1) * |T| ^ 2 + k ^ 2 := by
            linear_combination -(k ^ 2) * hZ_pell
          have hp : 0 < (k ^ 2 + 1) * |T| ^ 2 + k ^ 2 := by positivity
          linarith only [this, hp]
        dsimp [Z₁]; linarith only [hlt]
      have hZ₁_pell : Z₁ ^ 2 - (k ^ 2 + 1) * T₁ ^ 2 = 1 := by
        dsimp [Z₁, T₁]; linear_combination -hZ_pell
      have hZ₁_gt : k * T₁ < Z₁ := by
        apply lt_of_sq_lt_sq_nonneg' (le_of_lt hZ₁_pos)
        have : Z₁ ^ 2 - (k * T₁) ^ 2 = 1 + T₁ ^ 2 := by linear_combination hZ₁_pell
        have hp : 0 < 1 + T₁ ^ 2 := by positivity
        linarith only [this, hp]
      have hT₁_ge_2k : 2 * k ≤ T₁ := by
        have h1 : k * T₁ + 1 ≤ Z₁ := by omega
        have h2 : (k * T₁ + 1) ^ 2 ≤ Z₁ ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        nlinarith only [h2, hZ₁_pell, hT₁_pos, hk]
      have hZ_ge : k * |T| + 2 * k ≤ Z := by dsimp [T₁] at hT₁_ge_2k; linarith only [hT₁_ge_2k]
      have hZ2_ge : (k * |T| + 2 * k) ^ 2 ≤ Z ^ 2 := pow_le_pow_left₀ (by positivity) hZ_ge 2
      have hT_big : 4 * k ^ 2 * |T| + 4 * k ^ 2 + 1 ≤ |T| ^ 2 := by
        nlinarith only [hZ2_ge, hZ_pell]
      nlinarith only [hT_big, hT_abs_lt, hk, hT_ge2]
  have hT_eq1 : T = 1 := by
    rcases eq_or_eq_neg_of_abs_eq hT_abs_eq1 with rfl | rfl
    · rfl
    · exfalso
      have h1 : (Ys + 1) ^ 2 = k ^ 2 := by linarith only [hZT_pell]
      have hYs_le : Ys + 1 ≤ k := by nlinarith only [h1, hk]
      nlinarith only [hYs_le, hXY_T, hXs_pos, hk]
  subst hT_eq1
  have hZ_choice : Ys - 1 = k ∨ Ys - 1 = -k := by
    have : (Ys - 1 - k) * (Ys - 1 + k) = 0 := by linarith only [hZT_pell]
    rcases mul_eq_zero.mp this with h1 | h2
    · exact Or.inl (by linarith only [h1])
    · exact Or.inr (by linarith only [h2])
  rcases hZ_choice with hpos | hneg
  · exact ⟨1, Or.inl rfl, by linarith only [hXY_T, hpos], by linarith only [hpos]⟩
  · exact ⟨-1, Or.inr rfl, by linarith only [hXY_T, hneg], by linarith only [hneg]⟩

/-- Step 1 of Three-Split Exclusion: the product `(u₁ + w₁√d)(u₂ + w₂√d)(u₃ + w₃√d)` equals
`k^2 * ((k^2 + ε * k + 1) + (ε * k + 1) * √d)` for some `ε ∈ {1, -1}`. -/
private lemma three_splits_product_identity {a b c u₁ w₁ u₂ w₂ u₃ w₃ : ℤ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hab : IsCoprime a b) (hac : IsCoprime a c) (hbc : IsCoprime b c)
    (S₁ : SignedFactorSplit a (b * c) u₁ w₁)
    (S₂ : SignedFactorSplit b (a * c) u₂ w₂)
    (S₃ : SignedFactorSplit c (a * b) u₃ w₃) :
    let k := a * b * c
    let d := k ^ 2 + 1
    let Prat := u₁ * u₂ * u₃ + d * (u₁ * w₂ * w₃ + w₁ * u₂ * w₃ + w₁ * w₂ * u₃)
    let Pirr := u₁ * u₂ * w₃ + u₁ * w₂ * u₃ + w₁ * u₂ * u₃ + d * w₁ * w₂ * w₃
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      Prat = k ^ 2 * (k ^ 2 + ε * k + 1) ∧
      Pirr = k ^ 2 * (ε * k + 1) := by
  have hk_ge : 8 ≤ a * b * c := eight_le_mul_three ha hb hc
  have hbds := three_splits_bounds ha hb hc S₁ S₂ S₃
  dsimp only at hbds ⊢
  have hloc_a := three_splits_local_div a b c u₁ w₁ u₂ w₂ u₃ w₃ rfl rfl
    S₁.hdvd_add S₂.hdvd_sub S₃.hdvd_sub
  have hloc_b := three_splits_local_div (k := a * b * c) b a c u₂ w₂ u₁ w₁ u₃ w₃ (by ring) rfl
    S₂.hdvd_add (by simpa only [mul_comm] using S₁.hdvd_sub)
    (by simpa only [mul_comm] using S₃.hdvd_sub)
  have hloc_c := three_splits_local_div (k := a * b * c) c a b u₃ w₃ u₁ w₁ u₂ w₂ (by ring) rfl
    S₃.hdvd_add (by simpa only [mul_comm] using S₁.hdvd_sub)
    (by simpa only [mul_comm] using S₂.hdvd_sub)
  generalize hPr_def :
    u₁ * u₂ * u₃ + ((a * b * c) ^ 2 + 1) * (u₁ * w₂ * w₃ + w₁ * u₂ * w₃ + w₁ * w₂ * u₃) = Prat
    at hbds hloc_a ⊢
  generalize hPi_def :
    u₁ * u₂ * w₃ + u₁ * w₂ * u₃ + w₁ * u₂ * u₃ + ((a * b * c) ^ 2 + 1) * w₁ * w₂ * w₃ = Pirr
    at hbds hloc_a ⊢
  have hb_Prat : b ^ 2 ∣ Prat := by rw [← hPr_def]; convert hloc_b.1 using 1; ring
  have hb_Pirr : b ^ 2 ∣ Pirr := by rw [← hPi_def]; convert hloc_b.2.1 using 1; ring
  have hb_diff : b ^ 4 ∣ (Prat - Pirr) := by
    rw [← hPr_def, ← hPi_def]; convert hloc_b.2.2 using 1; ring
  have hc_Prat : c ^ 2 ∣ Prat := by rw [← hPr_def]; convert hloc_c.1 using 1; ring
  have hc_Pirr : c ^ 2 ∣ Pirr := by rw [← hPi_def]; convert hloc_c.2.1 using 1; ring
  have hc_diff : c ^ 4 ∣ (Prat - Pirr) := by
    rw [← hPr_def, ← hPi_def]; convert hloc_c.2.2 using 1; ring
  have hk2_Prat : (a * b * c) ^ 2 ∣ Prat := by
    have h1 := mul_dvd_of_isCoprime hab.pow_left.pow_right hloc_a.1 hb_Prat
    have h2 := mul_dvd_of_isCoprime
      (IsCoprime.mul_left hac.pow_left.pow_right hbc.pow_left.pow_right) h1 hc_Prat
    simpa [show a ^ 2 * b ^ 2 * c ^ 2 = (a * b * c) ^ 2 by ring] using h2
  have hk2_Pirr : (a * b * c) ^ 2 ∣ Pirr := by
    have h1 := mul_dvd_of_isCoprime hab.pow_left.pow_right hloc_a.2.1 hb_Pirr
    have h2 := mul_dvd_of_isCoprime
      (IsCoprime.mul_left hac.pow_left.pow_right hbc.pow_left.pow_right) h1 hc_Pirr
    simpa [show a ^ 2 * b ^ 2 * c ^ 2 = (a * b * c) ^ 2 by ring] using h2
  have hk4_diff : (a * b * c) ^ 4 ∣ (Prat - Pirr) := by
    have h1 := mul_dvd_of_isCoprime hab.pow_left.pow_right hloc_a.2.2 hb_diff
    have h2 := mul_dvd_of_isCoprime
      (IsCoprime.mul_left hac.pow_left.pow_right hbc.pow_left.pow_right) h1 hc_diff
    simpa [show a ^ 4 * b ^ 4 * c ^ 4 = (a * b * c) ^ 4 by ring] using h2
  have hP_norm : Prat ^ 2 - ((a * b * c) ^ 2 + 1) * Pirr ^ 2 = (a * b * c) ^ 6 := by
    have hs1 : u₁ ^ 2 - ((a * b * c) ^ 2 + 1) * w₁ ^ 2 = (a * b * c) ^ 2 := by
      simpa [show a * (b * c) = a * b * c by ring] using S₁.hsol
    have hs2 : u₂ ^ 2 - ((a * b * c) ^ 2 + 1) * w₂ ^ 2 = (a * b * c) ^ 2 := by
      simpa [show b * (a * c) = a * b * c by ring] using S₂.hsol
    have hs3 : u₃ ^ 2 - ((a * b * c) ^ 2 + 1) * w₃ ^ 2 = (a * b * c) ^ 2 := by
      simpa [show c * (a * b) = a * b * c by ring] using S₃.hsol
    rw [← hPr_def, ← hPi_def]
    calc
      (u₁ * u₂ * u₃ + ((a * b * c) ^ 2 + 1) * (u₁ * w₂ * w₃ + w₁ * u₂ * w₃ + w₁ * w₂ * u₃)) ^ 2 -
          ((a * b * c) ^ 2 + 1) *
            (u₁ * u₂ * w₃ + u₁ * w₂ * u₃ + w₁ * u₂ * u₃ + ((a * b * c) ^ 2 + 1) * w₁ * w₂ * w₃) ^ 2
          = (u₁ ^ 2 - ((a * b * c) ^ 2 + 1) * w₁ ^ 2) *
              (u₂ ^ 2 - ((a * b * c) ^ 2 + 1) * w₂ ^ 2) *
              (u₃ ^ 2 - ((a * b * c) ^ 2 + 1) * w₃ ^ 2) := by ring
      _ = (a * b * c) ^ 2 * (a * b * c) ^ 2 * (a * b * c) ^ 2 := by rw [hs1, hs2, hs3]
      _ = (a * b * c) ^ 6 := by ring
  clear hloc_a hloc_b hloc_c hb_Prat hb_Pirr hb_diff hc_Prat hc_Pirr hc_diff hPr_def hPi_def S₁ S₂ S₃
  generalize hk_def : a * b * c = k at hk_ge hbds hk2_Prat hk2_Pirr hk4_diff hP_norm ⊢
  rcases hk2_Prat with ⟨Xs, hXs⟩
  rcases hk2_Pirr with ⟨Ys, hYs⟩
  rcases hk4_diff with ⟨T, hT⟩
  have hXY_T : Xs = Ys + k ^ 2 * T := by
    have hmul : k ^ 2 * (Xs - Ys) = k ^ 2 * (k ^ 2 * T) := by
      have e : k ^ 4 * T = k ^ 2 * (k ^ 2 * T) := by ring
      linarith only [hXs, hYs, hT, e]
    have h1 := mul_left_cancel₀ (by positivity : k ^ 2 ≠ 0) hmul
    linarith only [h1]
  have hXY_norm : Xs ^ 2 - (k ^ 2 + 1) * Ys ^ 2 = k ^ 2 := by
    have hmul : k ^ 4 * (Xs ^ 2 - (k ^ 2 + 1) * Ys ^ 2) = k ^ 4 * k ^ 2 := by
      calc
        k ^ 4 * (Xs ^ 2 - (k ^ 2 + 1) * Ys ^ 2)
            = (k ^ 2 * Xs) ^ 2 - (k ^ 2 + 1) * (k ^ 2 * Ys) ^ 2 := by ring
        _ = Prat ^ 2 - (k ^ 2 + 1) * Pirr ^ 2 := by rw [← hXs, ← hYs]
        _ = k ^ 6 := hP_norm
        _ = k ^ 4 * k ^ 2 := by ring
    exact mul_left_cancel₀ (by positivity : k ^ 4 ≠ 0) hmul
  have hZT_pell : (Ys - T) ^ 2 - (k ^ 2 + 1) * T ^ 2 = -1 := by
    have hmul : k ^ 2 * ((Ys - T) ^ 2 - (k ^ 2 + 1) * T ^ 2 + 1) = 0 := by
      have h1 := hXY_norm
      rw [hXY_T] at h1
      linear_combination -h1
    have h0 := (mul_eq_zero.mp hmul).resolve_left (by positivity : k ^ 2 ≠ 0)
    linarith only [h0]
  have hXs_pos : 0 < Xs := by
    have hp := hbds.1
    rw [hXs] at hp
    by_contra hle
    have : k ^ 2 * Xs ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_gt hle)
    linarith only [hp, this]
  have hT_abs_lt : |T| < 4 * k ^ 2 := by
    have h1 := abs_sub Prat Pirr
    rw [abs_of_pos hbds.1] at h1
    have hdiff_abs : |Prat - Pirr| < 4 * k ^ 6 := by
      have hk4_p : 0 < 4 * k ^ 4 := by positivity
      have e : 4 * k ^ 6 - ((4 * k ^ 6 - 4 * k ^ 5) + (4 * k ^ 5 - 4 * k ^ 4)) = 4 * k ^ 4 := by ring
      linarith only [h1, hbds.2.1, hbds.2.2, hk4_p, e]
    rw [hT, abs_mul, abs_of_pos (by positivity : 0 < k ^ 4)] at hdiff_abs
    have e2 : 4 * k ^ 6 = k ^ 4 * (4 * k ^ 2) := by ring
    exact lt_of_mul_lt_mul_left (by linarith only [hdiff_abs, e2]) (by positivity : 0 ≤ k ^ 4)
  rcases neg_pell_T_eq_one hk_ge hXs_pos hXY_T hZT_pell hT_abs_lt with ⟨ε, hε, hXs_eq, hYs_eq⟩
  exact ⟨ε, hε, by rw [hXs, hXs_eq], by rw [hYs, hYs_eq]⟩

/-- Pairwise inverse relation deduced from `(u₁ + w₁√d)(u₂ + w₂√d)(u₃ + w₃√d) =
k^2 ((k^2 + ε k + 1) + (ε k + 1)√d)`. -/
private lemma pairwise_from_three_product (k ε u₁ w₁ u₂ w₂ u₃ w₃ : ℤ)
    (hk : 2 ≤ k)
    (hsol3 : u₃ ^ 2 - (k ^ 2 + 1) * w₃ ^ 2 = k ^ 2)
    (hPrat : u₁ * u₂ * u₃ + (k ^ 2 + 1) * (u₁ * w₂ * w₃ + w₁ * u₂ * w₃ + w₁ * w₂ * u₃) =
      k ^ 2 * (k ^ 2 + ε * k + 1))
    (hPirr : u₁ * u₂ * w₃ + u₁ * w₂ * u₃ + w₁ * u₂ * u₃ + (k ^ 2 + 1) * w₁ * w₂ * w₃ =
      k ^ 2 * (ε * k + 1)) :
    u₁ * u₂ + (k ^ 2 + 1) * w₁ * w₂ =
      (k ^ 2 + ε * k + 1) * u₃ - (k ^ 2 + 1) * (ε * k + 1) * w₃ ∧
    u₁ * w₂ + w₁ * u₂ =
      -(k ^ 2 + ε * k + 1) * w₃ + (ε * k + 1) * u₃ ∧
    (u₁ - w₁) * (u₂ - w₂) = k ^ 2 * (u₃ - ε * k * w₃ - w₁ * w₂) := by
  have hk2_ne : k ^ 2 ≠ 0 := by positivity
  have h1 : u₁ * u₂ + (k ^ 2 + 1) * w₁ * w₂ =
      (k ^ 2 + ε * k + 1) * u₃ - (k ^ 2 + 1) * (ε * k + 1) * w₃ := by
    apply mul_left_cancel₀ hk2_ne
    linear_combination (u₁ * u₂ + (k ^ 2 + 1) * w₁ * w₂) * (-hsol3) +
      u₃ * hPrat - (k ^ 2 + 1) * w₃ * hPirr
  have h2 : u₁ * w₂ + w₁ * u₂ = -(k ^ 2 + ε * k + 1) * w₃ + (ε * k + 1) * u₃ := by
    apply mul_left_cancel₀ hk2_ne
    linear_combination (u₁ * w₂ + w₁ * u₂) * (-hsol3) - w₃ * hPrat + u₃ * hPirr
  have h3 : (u₁ - w₁) * (u₂ - w₂) = k ^ 2 * (u₃ - ε * k * w₃ - w₁ * w₂) := by
    linear_combination h1 - h2
  exact ⟨h1, h2, h3⟩

private lemma valley_step_bound {k : ℤ} (hk : 8 ≤ k)
    (ul vl vi vj fl ql1 ql2 f1 f2 : ℤ)
    (hfl : 2 ≤ fl) (hql1 : 1 ≤ ql1) (hql2 : 1 ≤ ql2)
    (hvi_lo : 1 ≤ vi) (hvj_lo : 1 ≤ vj) (hvl_lo : 1 ≤ vl) (hvl_hi : vl ≤ k - 2)
    (hsol_l : ul ^ 2 - (k ^ 2 + 1) * vl ^ 2 = k ^ 2)
    (hprod1 : f1 * f2 = k ^ 2 * fl ^ 2 * ql1 * ql2)
    (hprod2 : f1 * f2 = k ^ 2 * (ul - k * vl - vi * vj)) :
    2 * (vi * vj * vl) + 7 * vl ≤ k - 1 := by
  have heq : ul - k * vl - vi * vj = fl ^ 2 * ql1 * ql2 := by
    apply mul_left_cancel₀ (by positivity : k ^ 2 ≠ 0)
    have e : k ^ 2 * (fl ^ 2 * ql1 * ql2) = k ^ 2 * fl ^ 2 * ql1 * ql2 := by ring
    linarith only [hprod1, hprod2, e]
  have hge4 : 4 ≤ fl ^ 2 * ql1 * ql2 := by
    have hfl2 : 4 ≤ fl ^ 2 := by nlinarith only [hfl]
    have hq12 : 1 ≤ ql1 * ql2 := mul_le_mul hql1 hql2 (by omega) (by omega)
    nlinarith only [hfl2, hq12]
  have hul_ge : vi * vj + 4 ≤ ul - k * vl := by linarith only [heq, hge4]
  have hvivj_pos : 0 < vi * vj := by positivity
  have hul_gt : k * vl < ul := by linarith only [hul_ge, hvivj_pos]
  have hsq_id : (ul - k * vl) * (ul + k * vl) = k ^ 2 + vl ^ 2 := by
    linear_combination hsol_l
  have hsum_gt : 2 * k * vl < ul + k * vl := by linarith only [hul_gt]
  have h2kvl_nn : 0 ≤ 2 * k * vl := by positivity
  have hstrict : (vi * vj + 4) * (2 * k * vl) < k ^ 2 + vl ^ 2 := by
    calc
      (vi * vj + 4) * (2 * k * vl) ≤ (ul - k * vl) * (2 * k * vl) :=
        mul_le_mul_of_nonneg_right hul_ge h2kvl_nn
      _ < (ul - k * vl) * (ul + k * vl) :=
        mul_lt_mul_of_pos_left hsum_gt (by linarith only [hul_gt])
      _ = k ^ 2 + vl ^ 2 := hsq_id
  have hvl2_lt : vl ^ 2 < k * vl := by nlinarith only [hvl_lo, hvl_hi, hk]
  have hdiv_k : k * (2 * (vi * vj * vl) + 7 * vl) < k * k := by
    have e : (vi * vj + 4) * (2 * k * vl) = k * (2 * (vi * vj * vl) + 8 * vl) := by ring
    linarith only [hstrict, hvl2_lt, e]
  have hlt_k : 2 * (vi * vj * vl) + 7 * vl < k :=
    lt_of_mul_lt_mul_left hdiv_k (by omega : 0 ≤ k)
  omega

/-- Step 2 of Three-Split Exclusion: the all-same-sign case `w₁ = ε v₁, w₂ = ε v₂, w₃ = ε v₃`
(`vᵢ ≥ 1`) is impossible. -/
private lemma no_three_splits_all_same_sign {a b c ε u₁ u₂ u₃ v₁ v₂ v₃ : ℤ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hε : ε = 1 ∨ ε = -1)
    (S₁ : SignedFactorSplit a (b * c) u₁ (ε * v₁))
    (S₂ : SignedFactorSplit b (a * c) u₂ (ε * v₂))
    (S₃ : SignedFactorSplit c (a * b) u₃ (ε * v₃))
    (hv₁ : 1 ≤ v₁) (hv₂ : 1 ≤ v₂) (hv₃ : 1 ≤ v₃)
    (hPrat : u₁ * u₂ * u₃ + ((a * b * c) ^ 2 + 1) *
        (u₁ * (ε * v₂) * (ε * v₃) + (ε * v₁) * u₂ * (ε * v₃) + (ε * v₁) * (ε * v₂) * u₃) =
      (a * b * c) ^ 2 * ((a * b * c) ^ 2 + ε * (a * b * c) + 1))
    (hPirr : u₁ * u₂ * (ε * v₃) + u₁ * (ε * v₂) * u₃ + (ε * v₁) * u₂ * u₃ +
        ((a * b * c) ^ 2 + 1) * (ε * v₁) * (ε * v₂) * (ε * v₃) =
      (a * b * c) ^ 2 * (ε * (a * b * c) + 1)) :
    False := by
  have hk_ge : 8 ≤ a * b * c := eight_le_mul_three ha hb hc
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have habs_eps : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hb1 := split_basic_bounds ha (by nlinarith only [hb, hc] : 2 ≤ b * c) S₁
  have hb2 := split_basic_bounds hb (by nlinarith only [ha, hc] : 2 ≤ a * c) S₂
  have hb3 := split_basic_bounds hc (by nlinarith only [ha, hb] : 2 ≤ a * b) S₃
  dsimp only at hb1 hb2 hb3
  rcases S₁.hdvd_sub with ⟨q₁, hq₁⟩
  rcases S₂.hdvd_sub with ⟨q₂, hq₂⟩
  rcases S₃.hdvd_sub with ⟨q₃, hq₃⟩
  have hq₁_pos : 1 ≤ q₁ := by
    have hp := hb1.2.2.2
    rw [hq₁] at hp
    by_contra hle
    have : (b * c) ^ 2 * q₁ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)
    linarith only [hp, this]
  have hq₂_pos : 1 ≤ q₂ := by
    have hp := hb2.2.2.2
    rw [hq₂] at hp
    by_contra hle
    have : (a * c) ^ 2 * q₂ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)
    linarith only [hp, this]
  have hq₃_pos : 1 ≤ q₃ := by
    have hp := hb3.2.2.2
    rw [hq₃] at hp
    by_contra hle
    have : (a * b) ^ 2 * q₃ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)
    linarith only [hp, this]
  have hu1_pos : 0 < u₁ := S₁.hu_pos
  have hu2_pos : 0 < u₂ := S₂.hu_pos
  have hu3_pos : 0 < u₃ := S₃.hu_pos
  have hsub1_pos : 0 < u₁ - ε * v₁ := hb1.2.2.2
  have hsub2_pos : 0 < u₂ - ε * v₂ := hb2.2.2.2
  have hsub3_pos : 0 < u₃ - ε * v₃ := hb3.2.2.2
  have hs1 := S₁.hsol
  have hs2 := S₂.hsol
  have hs3 := S₃.hsol
  have hw1 := S₁.hw_le
  have hw2 := S₂.hw_le
  have hw3 := S₃.hw_le
  clear S₁ S₂ S₃ hb1 hb2 hb3
  have hk1 : a * (b * c) = a * b * c := by ring
  have hk2 : b * (a * c) = a * b * c := by ring
  have hk3 : c * (a * b) = a * b * c := by ring
  rw [hk1] at hs1 hw1
  rw [hk2] at hs2 hw2
  rw [hk3] at hs3 hw3
  have hprod12_f : (u₁ - ε * v₁) * (u₂ - ε * v₂) = (a * b * c) ^ 2 * c ^ 2 * q₁ * q₂ := by
    rw [hq₁, hq₂]; ring
  have hprod23_f : (u₂ - ε * v₂) * (u₃ - ε * v₃) = (a * b * c) ^ 2 * a ^ 2 * q₂ * q₃ := by
    rw [hq₂, hq₃]; ring
  have hprod31_f : (u₃ - ε * v₃) * (u₁ - ε * v₁) = (a * b * c) ^ 2 * b ^ 2 * q₃ * q₁ := by
    rw [hq₃, hq₁]; ring
  have hprod123_f : (u₁ - ε * v₁) * (u₂ - ε * v₂) * (u₃ - ε * v₃) =
      (a * b * c) ^ 4 * (q₁ * q₂ * q₃) := by
    rw [hq₁, hq₂, hq₃]; ring
  clear hq₁ hq₂ hq₃ hk1 hk2 hk3
  generalize hk_def : a * b * c = k at hk_ge hPrat hPirr hs1 hs2 hs3 hw1 hw2 hw3 hprod12_f hprod23_f hprod31_f hprod123_f
  have hsol1 : u₁ ^ 2 - (k ^ 2 + 1) * v₁ ^ 2 = k ^ 2 := by
    linear_combination hs1 + ((k ^ 2 + 1) * v₁ ^ 2) * hε2
  have hsol2 : u₂ ^ 2 - (k ^ 2 + 1) * v₂ ^ 2 = k ^ 2 := by
    linear_combination hs2 + ((k ^ 2 + 1) * v₂ ^ 2) * hε2
  have hsol3 : u₃ ^ 2 - (k ^ 2 + 1) * v₃ ^ 2 = k ^ 2 := by
    linear_combination hs3 + ((k ^ 2 + 1) * v₃ ^ 2) * hε2
  have hv1_le : v₁ ≤ k - 2 := by
    rw [abs_mul, habs_eps, one_mul, abs_of_pos (by omega)] at hw1; exact hw1
  have hv2_le : v₂ ≤ k - 2 := by
    rw [abs_mul, habs_eps, one_mul, abs_of_pos (by omega)] at hw2; exact hw2
  have hv3_le : v₃ ≤ k - 2 := by
    rw [abs_mul, habs_eps, one_mul, abs_of_pos (by omega)] at hw3; exact hw3
  have hp12 := (pairwise_from_three_product k ε u₁ (ε * v₁) u₂ (ε * v₂) u₃ (ε * v₃)
    (by omega) hs3 hPrat hPirr).2.2
  have hp23 := (pairwise_from_three_product k ε u₂ (ε * v₂) u₃ (ε * v₃) u₁ (ε * v₁)
    (by omega) hs1 (by linear_combination hPrat) (by linear_combination hPirr)).2.2
  have hp31 := (pairwise_from_three_product k ε u₃ (ε * v₃) u₁ (ε * v₁) u₂ (ε * v₂)
    (by omega) hs2 (by linear_combination hPrat) (by linear_combination hPirr)).2.2
  clear hPrat hPirr hs1 hs2 hs3 hw1 hw2 hw3
  have hv_b3 : 2 * (v₁ * v₂ * v₃) + 7 * v₃ ≤ k - 1 :=
    valley_step_bound hk_ge u₃ v₃ v₁ v₂ c q₁ q₂ (u₁ - ε * v₁) (u₂ - ε * v₂)
      hc hq₁_pos hq₂_pos hv₁ hv₂ hv₃ hv3_le hsol3 hprod12_f
      (by linear_combination hp12 - (k ^ 3 * v₃ + k ^ 2 * v₁ * v₂) * hε2)
  have hv_b1 : 2 * (v₁ * v₂ * v₃) + 7 * v₁ ≤ k - 1 := by
    have h := valley_step_bound hk_ge u₁ v₁ v₂ v₃ a q₂ q₃ (u₂ - ε * v₂) (u₃ - ε * v₃)
      ha hq₂_pos hq₃_pos hv₂ hv₃ hv₁ hv1_le hsol1 hprod23_f
      (by linear_combination hp23 - (k ^ 3 * v₁ + k ^ 2 * v₂ * v₃) * hε2)
    have e : v₂ * v₃ * v₁ = v₁ * v₂ * v₃ := by ring
    linarith only [h, e]
  have hv_b2 : 2 * (v₁ * v₂ * v₃) + 7 * v₂ ≤ k - 1 := by
    have h := valley_step_bound hk_ge u₂ v₂ v₃ v₁ b q₃ q₁ (u₃ - ε * v₃) (u₁ - ε * v₁)
      hb hq₃_pos hq₁_pos hv₃ hv₁ hv₂ hv2_le hsol2 hprod31_f
      (by linear_combination hp31 - (k ^ 3 * v₂ + k ^ 2 * v₃ * v₁) * hε2)
    have e : v₃ * v₁ * v₂ = v₁ * v₂ * v₃ := by ring
    linarith only [h, e]
  clear hp12 hp23 hp31 hprod12_f hprod23_f hprod31_f
  have u_plus_v_bound : ∀ (u v : ℤ), 0 < u → 1 ≤ v → v ≤ k - 2 →
      u ^ 2 - (k ^ 2 + 1) * v ^ 2 = k ^ 2 →
      2 * (u - ε * v) ≤ (2 * k + 2) * v + k := by
    intro u v _hu hv_lo hv_hi hsol_u
    have h2u_lt : 2 * u < 2 * k * v + k := by
      apply lt_of_sq_lt_sq_nonneg' (by positivity)
      have hid : (2 * k * v + k) ^ 2 - (2 * u) ^ 2 = 3 * k ^ 2 * (v - 1) + v * (k ^ 2 - 4 * v) := by
        linear_combination -4 * hsol_u
      have hk4v : 0 < k ^ 2 - 4 * v := by nlinarith only [hk_ge, hv_lo, hv_hi]
      nlinarith only [hid, hk4v, hv_lo, hk_ge]
    have heps_v : u - ε * v ≤ u + v := by
      rcases hε with rfl | rfl <;> linarith only [hv_lo]
    linarith only [h2u_lt, heps_v]
  have hub1 := u_plus_v_bound u₁ v₁ hu1_pos hv₁ hv1_le hsol1
  have hub2 := u_plus_v_bound u₂ v₂ hu2_pos hv₂ hv2_le hsol2
  have hub3 := u_plus_v_bound u₃ v₃ hu3_pos hv₃ hv3_le hsol3
  have hprod_ge : 8 * k ^ 4 ≤ 8 * ((u₁ - ε * v₁) * (u₂ - ε * v₂) * (u₃ - ε * v₃)) := by
    have hq12 : 1 ≤ q₁ * q₂ := mul_le_mul hq₁_pos hq₂_pos (by omega) (by omega)
    have hq123 : 1 ≤ q₁ * q₂ * q₃ := mul_le_mul hq12 hq₃_pos (by omega) (by omega)
    rw [hprod123_f]
    calc 8 * k ^ 4 = 8 * k ^ 4 * 1 := by ring
      _ ≤ 8 * k ^ 4 * (q₁ * q₂ * q₃) := mul_le_mul_of_nonneg_left hq123 (by positivity)
      _ = 8 * (k ^ 4 * (q₁ * q₂ * q₃)) := by ring
  have hprod_le : 8 * ((u₁ - ε * v₁) * (u₂ - ε * v₂) * (u₃ - ε * v₃)) ≤
      ((2 * k + 2) * v₁ + k) * ((2 * k + 2) * v₂ + k) * ((2 * k + 2) * v₃ + k) := by
    have hm12 : (2 * (u₁ - ε * v₁)) * (2 * (u₂ - ε * v₂)) ≤
        ((2 * k + 2) * v₁ + k) * ((2 * k + 2) * v₂ + k) :=
      mul_le_mul hub1 hub2 (by linarith only [hsub2_pos]) (by positivity)
    calc
      8 * ((u₁ - ε * v₁) * (u₂ - ε * v₂) * (u₃ - ε * v₃))
          = ((2 * (u₁ - ε * v₁)) * (2 * (u₂ - ε * v₂))) * (2 * (u₃ - ε * v₃)) := by ring
      _ ≤ (((2 * k + 2) * v₁ + k) * ((2 * k + 2) * v₂ + k)) * ((2 * k + 2) * v₃ + k) :=
          mul_le_mul hm12 hub3 (by linarith only [hsub3_pos]) (by positivity)
  let P : ℤ := v₁ * v₂ * v₃
  let Q : ℤ := v₁ * v₂ + v₂ * v₃ + v₃ * v₁
  let S : ℤ := v₁ + v₂ + v₃
  have hQ_bound : 2 * Q ≤ 3 * P + 2 * S := by
    by_cases h1 : v₁ = 1
    · dsimp [P, Q, S]; subst h1; nlinarith only [hv₂, hv₃]
    · by_cases h2 : v₂ = 1
      · dsimp [P, Q, S]; subst h2; nlinarith only [hv₁, hv₃]
      · by_cases h3 : v₃ = 1
        · dsimp [P, Q, S]; subst h3; nlinarith only [hv₁, hv₂]
        · have hv1_2 : 2 ≤ v₁ := by omega
          have hv2_2 : 2 ≤ v₂ := by omega
          have hv3_2 : 2 ≤ v₃ := by omega
          have h12 : 2 * (v₁ * v₂) ≤ P := by
            dsimp [P]; calc 2 * (v₁ * v₂) = (v₁ * v₂) * 2 := by ring
              _ ≤ (v₁ * v₂) * v₃ := mul_le_mul_of_nonneg_left hv3_2 (by positivity)
          have h23 : 2 * (v₂ * v₃) ≤ P := by
            dsimp [P]; calc 2 * (v₂ * v₃) = 2 * v₂ * v₃ := by ring
              _ ≤ v₁ * v₂ * v₃ := mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hv1_2 (by positivity)) (by positivity)
          have h31 : 2 * (v₃ * v₁) ≤ P := by
            dsimp [P]; calc 2 * (v₃ * v₁) = v₁ * 2 * v₃ := by ring
              _ ≤ v₁ * v₂ * v₃ := mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hv2_2 (by positivity)) (by positivity)
          dsimp [Q, S]
          linarith only [h12, h23, h31, hv₁, hv₂, hv₃]
  have hPS_bound : 6 * P + 7 * S ≤ 3 * k - 3 := by
    dsimp [P, S]; linarith only [hv_b1, hv_b2, hv_b3]
  have h2P_bound : 2 * P ≤ k - 8 := by
    dsimp [P]; linarith only [hv_b1, hv₁]
  have hP3_id : ((2 * k + 2) * v₁ + k) * ((2 * k + 2) * v₂ + k) * ((2 * k + 2) * v₃ + k) =
      (2 * k + 2) ^ 3 * P + k * (2 * k + 2) ^ 2 * Q + k ^ 2 * (2 * k + 2) * S + k ^ 3 := by
    dsimp [P, Q, S]; ring
  have h28_strict : 28 * (((2 * k + 2) * v₁ + k) * ((2 * k + 2) * v₂ + k) * ((2 * k + 2) * v₃ + k)) <
      28 * (8 * k ^ 4) := by
    rw [hP3_id]
    have hstep1 : 14 * k * (2 * k + 2) ^ 2 * (2 * Q) ≤
        14 * k * (2 * k + 2) ^ 2 * (3 * P + 2 * S) :=
      mul_le_mul_of_nonneg_left hQ_bound (by positivity)
    have hstep2 : 8 * k * (k + 1) * (3 * k + 2) * (7 * S) ≤
        8 * k * (k + 1) * (3 * k + 2) * (3 * k - 3 - 6 * P) :=
      mul_le_mul_of_nonneg_left (by linarith only [hPS_bound]) (by positivity)
    have hstep3 : 4 * (k + 1) * (31 * k ^ 2 + 65 * k + 28) * (2 * P) ≤
        4 * (k + 1) * (31 * k ^ 2 + 65 * k + 28) * (k - 8) :=
      mul_le_mul_of_nonneg_left h2P_bound (by positivity)
    have hpoly_id :
        28 * (8 * k ^ 4) -
          28 * ((2 * k + 2) ^ 3 * P + k * (2 * k + 2) ^ 2 * Q +
            k ^ 2 * (2 * k + 2) * S + k ^ 3) =
        (14 * k * (2 * k + 2) ^ 2 * (3 * P + 2 * S) - 14 * k * (2 * k + 2) ^ 2 * (2 * Q)) +
        (8 * k * (k + 1) * (3 * k + 2) * (3 * k - 3 - 6 * P) -
          8 * k * (k + 1) * (3 * k + 2) * (7 * S)) +
        (4 * (k + 1) * (31 * k ^ 2 + 65 * k + 28) * (k - 8) -
          4 * (k + 1) * (31 * k ^ 2 + 65 * k + 28) * (2 * P)) +
        28 * (k ^ 4 + 19 * k ^ 3 + 99 * k ^ 2 + 104 * k + 32) := by
      ring
    have hpos_rem : 0 < 28 * (k ^ 4 + 19 * k ^ 3 + 99 * k ^ 2 + 104 * k + 32) := by positivity
    linarith only [hstep1, hstep2, hstep3, hpoly_id, hpos_rem]
  linarith only [hprod_ge, hprod_le, h28_strict]

private lemma mixed_sign_local_quotient_lt {k ε : ℤ} (hk : 8 ≤ k) (hε : ε = 1 ∨ ε = -1)
    (f g1 g2 ui vi ug1 wg1 ug2 wg2 : ℤ)
    (hfk : f * g1 * g2 = k) (hcop_g : IsCoprime g1 g2)
    (hvi_lo : 1 ≤ vi) (hvi_hi : vi ≤ k - 2) (hui_p : 0 < ui)
    (hsol_i : ui ^ 2 - (k ^ 2 + 1) * vi ^ 2 = k ^ 2)
    (hd_g1_add : g1 ^ 2 ∣ (ug1 + wg1)) (hd_fg2_sub : (f * g2) ^ 2 ∣ (ug1 - wg1))
    (hd_g2_add : g2 ^ 2 ∣ (ug2 + wg2)) (hd_fg1_sub : (f * g1) ^ 2 ∣ (ug2 - wg2))
    (hirr_eq : ug1 * wg2 + wg1 * ug2 = -(k ^ 2 + ε * k + 1) * (ε * vi) + (ε * k + 1) * ui) :
    2 * k * vi < f ^ 2 * (k + ε) := by
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  rcases hd_g1_add with ⟨R1, hR1⟩
  rcases hd_fg2_sub with ⟨S1', hS1'⟩
  rcases hd_g2_add with ⟨R2, hR2⟩
  rcases hd_fg1_sub with ⟨S2', hS2'⟩
  have hd_g1 : g1 ^ 2 ∣ (ug1 * wg2 + wg1 * ug2) := by
    refine ⟨R1 * wg2 + f ^ 2 * S2' * wg1, ?_⟩
    have hug1 : ug1 = g1 ^ 2 * R1 - wg1 := by linarith only [hR1]
    have hug2 : ug2 = wg2 + f ^ 2 * g1 ^ 2 * S2' := by
      have e : (f * g1) ^ 2 * S2' = f ^ 2 * g1 ^ 2 * S2' := by ring
      linarith only [hS2', e]
    rw [hug1, hug2]; ring
  have hd_g2 : g2 ^ 2 ∣ (ug1 * wg2 + wg1 * ug2) := by
    refine ⟨f ^ 2 * S1' * wg2 + R2 * wg1, ?_⟩
    have hug1 : ug1 = wg1 + f ^ 2 * g2 ^ 2 * S1' := by
      have e : (f * g2) ^ 2 * S1' = f ^ 2 * g2 ^ 2 * S1' := by ring
      linarith only [hS1', e]
    have hug2 : ug2 = g2 ^ 2 * R2 - wg2 := by linarith only [hR2]
    rw [hug1, hug2]; ring
  rcases mul_dvd_of_isCoprime hcop_g.pow_left.pow_right hd_g1 hd_g2 with ⟨Q0, hQ0⟩
  have hYf : (k + ε) * ui - (k ^ 2 + ε * k + 1) * vi = (g1 ^ 2 * g2 ^ 2) * (ε * Q0) := by
    have hmul : ε * (ug1 * wg2 + wg1 * ug2) = (k + ε) * ui - (k ^ 2 + ε * k + 1) * vi := by
      rw [hirr_eq]
      linear_combination (-(k ^ 2 + ε * k + 1) * vi + k * ui) * hε2
    rw [← hmul, hQ0]; ring
  generalize hYf_var : ε * Q0 = Yf at hYf
  have hui_ge : k * vi + 1 ≤ ui := by
    have hgt : k * vi < ui := by
      apply lt_of_sq_lt_sq_nonneg' (le_of_lt hui_p)
      have e : ui ^ 2 - (k * vi) ^ 2 = k ^ 2 + vi ^ 2 := by linear_combination hsol_i
      have hp : 0 < k ^ 2 + vi ^ 2 := by positivity
      linarith only [e, hp]
    omega
  have hnum_pos : 0 < (k + ε) * ui - (k ^ 2 + ε * k + 1) * vi := by
    have hk_eps_pos : 0 < k + ε := by rcases hε with rfl | rfl <;> omega
    have h1 : (k + ε) * (k * vi + 1) ≤ (k + ε) * ui :=
      mul_le_mul_of_nonneg_left hui_ge (le_of_lt hk_eps_pos)
    have h2 : (k + ε) * (k * vi + 1) - (k ^ 2 + ε * k + 1) * vi = k + ε - vi := by ring
    rcases hε with rfl | rfl <;> linarith only [h1, h2, hvi_hi]
  have hg_pos : 0 < g1 ^ 2 * g2 ^ 2 := by
    have hne : g1 * g2 ≠ 0 := by
      intro h0
      have : k = 0 := by rw [← hfk, mul_assoc, h0, mul_zero]
      omega
    have hsq_p : 0 < (g1 * g2) ^ 2 := sq_pos_of_ne_zero hne
    have e : g1 ^ 2 * g2 ^ 2 = (g1 * g2) ^ 2 := by ring
    linarith only [hsq_p, e]
  have hYf_ge1 : 1 ≤ Yf := by
    rw [hYf] at hnum_pos
    by_contra hle
    have : g1 ^ 2 * g2 ^ 2 * Yf ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt hg_pos) (by omega)
    linarith only [hnum_pos, this]
  have hstrict_num : 2 * vi * ((k + ε) * ui - (k ^ 2 + ε * k + 1) * vi) < k * (k + ε) := by
    have hsq : (2 * vi * (k + ε) * ui) ^ 2 <
        (k * (k + ε) + 2 * (k ^ 2 + ε * k + 1) * vi ^ 2) ^ 2 := by
      rcases hε with rfl | rfl
      · have hid : (k * (k + 1) + 2 * (k ^ 2 + 1 * k + 1) * vi ^ 2) ^ 2 -
            (2 * vi * (k + 1) * ui) ^ 2 =
            -4 * vi ^ 2 * (k + 1) ^ 2 * (ui ^ 2 - (k ^ 2 + 1) * vi ^ 2 - k ^ 2) +
            k * (k ^ 3 + 2 * k ^ 2 + 4 * k * vi ^ 4 + 4 * k * vi ^ 2 + k + 4 * vi ^ 2) := by
          ring
        rw [show ui ^ 2 - (k ^ 2 + 1) * vi ^ 2 - k ^ 2 = 0 by linarith only [hsol_i]] at hid
        have hp : 0 < k * (k ^ 3 + 2 * k ^ 2 + 4 * k * vi ^ 4 + 4 * k * vi ^ 2 + k + 4 * vi ^ 2) := by
          positivity
        linarith only [hid, hp]
      · have hid : (k * (k + -1) + 2 * (k ^ 2 + -1 * k + 1) * vi ^ 2) ^ 2 -
            (2 * vi * (k + -1) * ui) ^ 2 =
            -4 * vi ^ 2 * (k - 1) ^ 2 * (ui ^ 2 - (k ^ 2 + 1) * vi ^ 2 - k ^ 2) +
            k * (k * (k - 1) ^ 2 + 4 * (k - 1) * vi ^ 2 + 4 * k * vi ^ 4) := by
          ring
        rw [show ui ^ 2 - (k ^ 2 + 1) * vi ^ 2 - k ^ 2 = 0 by linarith only [hsol_i]] at hid
        have hk1_pos : 0 < k - 1 := by omega
        have hp : 0 < k * (k * (k - 1) ^ 2 + 4 * (k - 1) * vi ^ 2 + 4 * k * vi ^ 4) := by
          positivity
        linarith only [hid, hp]
    have hrhs_pos : 0 ≤ k * (k + ε) + 2 * (k ^ 2 + ε * k + 1) * vi ^ 2 := by
      have hk1_pos : 0 < k - 1 := by omega
      rcases hε with rfl | rfl
      · positivity
      · have e : k * (k + -1) + 2 * (k ^ 2 + -1 * k + 1) * vi ^ 2 =
            k * (k - 1) + 2 * (k * (k - 1) + 1) * vi ^ 2 := by ring
        rw [e]; positivity
    have hlt_lin := lt_of_sq_lt_sq_nonneg' hrhs_pos hsq
    have e : 2 * vi * ((k + ε) * ui - (k ^ 2 + ε * k + 1) * vi) =
        2 * vi * (k + ε) * ui - 2 * (k ^ 2 + ε * k + 1) * vi ^ 2 := by ring
    linarith only [hlt_lin, e]
  have h1 : k * (2 * vi * ((k + ε) * ui - (k ^ 2 + ε * k + 1) * vi)) < k * (k * (k + ε)) :=
    mul_lt_mul_of_pos_left hstrict_num (by omega)
  rw [hYf] at h1
  have hk2_eq : k * (k * (k + ε)) = (g1 ^ 2 * g2 ^ 2) * (f ^ 2 * (k + ε)) := by
    rw [← hfk]; ring
  have e_lhs : k * (2 * vi * (g1 ^ 2 * g2 ^ 2 * Yf)) = (g1 ^ 2 * g2 ^ 2) * (2 * k * vi * Yf) := by
    ring
  have h2kv_Yf : 2 * k * vi * Yf < f ^ 2 * (k + ε) :=
    lt_of_mul_lt_mul_left (by linarith only [h1, hk2_eq, e_lhs]) (le_of_lt hg_pos)
  calc
    2 * k * vi = 2 * k * vi * 1 := by ring
    _ ≤ 2 * k * vi * Yf := mul_le_mul_of_nonneg_left hYf_ge1 (by positivity)
    _ < f ^ 2 * (k + ε) := h2kv_Yf

/-- Step 3 of Three-Split Exclusion: the mixed-sign case `w₁ = ε v₁, w₂ = ε v₂, w₃ = -ε v₃`
(`vᵢ ≥ 1`) is impossible. -/
private lemma no_three_splits_mixed_sign {a b c ε u₁ u₂ u₃ v₁ v₂ v₃ : ℤ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (_hab : IsCoprime a b) (hac : IsCoprime a c) (hbc : IsCoprime b c)
    (hε : ε = 1 ∨ ε = -1)
    (S₁ : SignedFactorSplit a (b * c) u₁ (ε * v₁))
    (S₂ : SignedFactorSplit b (a * c) u₂ (ε * v₂))
    (S₃ : SignedFactorSplit c (a * b) u₃ (-(ε * v₃)))
    (hv₁ : 1 ≤ v₁) (hv₂ : 1 ≤ v₂) (hv₃ : 1 ≤ v₃)
    (hPrat : u₁ * u₂ * u₃ + ((a * b * c) ^ 2 + 1) *
        (u₁ * (ε * v₂) * (-(ε * v₃)) + (ε * v₁) * u₂ * (-(ε * v₃)) + (ε * v₁) * (ε * v₂) * u₃) =
      (a * b * c) ^ 2 * ((a * b * c) ^ 2 + ε * (a * b * c) + 1))
    (hPirr : u₁ * u₂ * (-(ε * v₃)) + u₁ * (ε * v₂) * u₃ + (ε * v₁) * u₂ * u₃ +
        ((a * b * c) ^ 2 + 1) * (ε * v₁) * (ε * v₂) * (-(ε * v₃)) =
      (a * b * c) ^ 2 * (ε * (a * b * c) + 1)) :
    False := by
  have hk_ge : 8 ≤ a * b * c := eight_le_mul_three ha hb hc
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have habs_eps : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hs1 := S₁.hsol
  have hs2 := S₂.hsol
  have hs3 := S₃.hsol
  have hw1 := S₁.hw_le
  have hw2 := S₂.hw_le
  have hu1_pos : 0 < u₁ := S₁.hu_pos
  have hu2_pos : 0 < u₂ := S₂.hu_pos
  have hu3_pos : 0 < u₃ := S₃.hu_pos
  have hab_le_u3v3 : a ^ 2 * b ^ 2 ≤ u₃ + v₃ := by
    have hb3 := split_basic_bounds hc (by nlinarith only [ha, hb] : 2 ≤ a * b) S₃
    rcases S₃.hdvd_sub with ⟨q₃, hq₃⟩
    have hq3_pos : 1 ≤ q₃ := by
      have hp := hb3.2.2.2
      rw [hq₃] at hp
      by_contra hle
      have : (a * b) ^ 2 * q₃ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)
      linarith only [hp, this]
    have hsub_ge : a ^ 2 * b ^ 2 ≤ u₃ - -(ε * v₃) := by
      rw [hq₃]
      calc a ^ 2 * b ^ 2 = (a * b) ^ 2 * 1 := by ring
        _ ≤ (a * b) ^ 2 * q₃ := mul_le_mul_of_nonneg_left hq3_pos (by positivity)
    rcases hε with rfl | rfl <;> linarith only [hsub_ge, hv₃]
  have hd1_add := S₁.hdvd_add
  have hd1_sub_ba : (b * c) ^ 2 ∣ (u₁ - ε * v₁) := S₁.hdvd_sub
  have hd2_add := S₂.hdvd_add
  have hd2_sub := S₂.hdvd_sub
  have hd3_add := S₃.hdvd_add
  have hd3_sub := S₃.hdvd_sub
  clear S₁ S₂ S₃
  rw [show a * (b * c) = a * b * c by ring] at hs1 hw1
  rw [show b * (a * c) = a * b * c by ring] at hs2 hw2
  rw [show c * (a * b) = a * b * c by ring] at hs3
  have hv1_le : v₁ ≤ a * b * c - 2 := by
    rw [abs_mul, habs_eps, one_mul, abs_of_pos (by omega)] at hw1; exact hw1
  have hv2_le : v₂ ≤ a * b * c - 2 := by
    rw [abs_mul, habs_eps, one_mul, abs_of_pos (by omega)] at hw2; exact hw2
  have hsol1 : u₁ ^ 2 - ((a * b * c) ^ 2 + 1) * v₁ ^ 2 = (a * b * c) ^ 2 := by
    linear_combination hs1 + (((a * b * c) ^ 2 + 1) * v₁ ^ 2) * hε2
  have hsol2 : u₂ ^ 2 - ((a * b * c) ^ 2 + 1) * v₂ ^ 2 = (a * b * c) ^ 2 := by
    linear_combination hs2 + (((a * b * c) ^ 2 + 1) * v₂ ^ 2) * hε2
  have hp12 := (pairwise_from_three_product (a * b * c) ε u₁ (ε * v₁) u₂ (ε * v₂) u₃ (-(ε * v₃))
    (by omega) hs3 hPrat hPirr).2.1
  have hp23 := (pairwise_from_three_product (a * b * c) ε u₂ (ε * v₂) u₃ (-(ε * v₃)) u₁ (ε * v₁)
    (by omega) hs1 (by linear_combination hPrat) (by linear_combination hPirr)).2.1
  have hp31 := (pairwise_from_three_product (a * b * c) ε u₃ (-(ε * v₃)) u₁ (ε * v₁) u₂ (ε * v₂)
    (by omega) hs2 (by linear_combination hPrat) (by linear_combination hPirr)).2.1
  clear hPrat hPirr hs1 hs2 hs3 hw1 hw2
  have hlt_a : 2 * (a * b * c) * v₁ < a ^ 2 * ((a * b * c) + ε) :=
    mixed_sign_local_quotient_lt hk_ge hε a b c u₁ v₁ u₂ (ε * v₂) u₃ (-(ε * v₃))
      rfl hbc hv₁ hv1_le hu1_pos hsol1
      hd2_add hd2_sub hd3_add (by simpa only [mul_comm] using hd3_sub) hp23
  have hlt_b : 2 * (a * b * c) * v₂ < b ^ 2 * ((a * b * c) + ε) :=
    mixed_sign_local_quotient_lt hk_ge hε b a c u₂ v₂ u₁ (ε * v₁) u₃ (-(ε * v₃))
      (by ring) hac hv₂ hv2_le hu2_pos hsol2
      hd1_add (by simpa only [mul_comm] using hd1_sub_ba) hd3_add (by simpa only [mul_comm] using hd3_sub)
      (by linear_combination hp31)
  clear hd1_add hd1_sub_ba hd2_add hd2_sub hd3_add hd3_sub hp23 hp31
  generalize hk_def : a * b * c = k at hk_ge hv1_le hv2_le hsol1 hsol2 hp12 hlt_a hlt_b
  have hk_ep_pos : 0 < k + ε := by rcases hε with rfl | rfl <;> omega
  have hprod_ab : 4 * k ^ 2 * (v₁ * v₂) < a ^ 2 * b ^ 2 * (k + ε) ^ 2 := by
    have h1 := mul_lt_mul' (le_of_lt hlt_a) hlt_b (by positivity) (by positivity)
    have e1 : (2 * k * v₁) * (2 * k * v₂) = 4 * k ^ 2 * (v₁ * v₂) := by ring
    have e2 : (a ^ 2 * (k + ε)) * (b ^ 2 * (k + ε)) = a ^ 2 * b ^ 2 * (k + ε) ^ 2 := by ring
    linarith only [h1, e1, e2]
  have hupper_v12 : 4 * k ^ 2 * (v₁ * v₂) < (k + ε) ^ 2 * (u₃ + v₃) := by
    calc
      4 * k ^ 2 * (v₁ * v₂) < a ^ 2 * b ^ 2 * (k + ε) ^ 2 := hprod_ab
      _ ≤ (u₃ + v₃) * (k + ε) ^ 2 := mul_le_mul_of_nonneg_right hab_le_u3v3 (by positivity)
      _ = (k + ε) ^ 2 * (u₃ + v₃) := by ring
  have hirr_12 : u₁ * v₂ + v₁ * u₂ = (k + ε) * u₃ + (k ^ 2 + ε * k + 1) * v₃ := by
    have hmul : ε * (u₁ * (ε * v₂) + (ε * v₁) * u₂) =
        ε * (-(k ^ 2 + ε * k + 1) * (-(ε * v₃)) + (ε * k + 1) * u₃) := by
      rw [hp12]
    linear_combination hmul - (u₁ * v₂ + v₁ * u₂ - (k ^ 2 + ε * k + 1) * v₃ - k * u₃) * hε2
  have h2u1_lt : 2 * u₁ < 3 * k * v₁ := by
    apply lt_of_sq_lt_sq_nonneg' (by positivity)
    have hid : (3 * k * v₁) ^ 2 - (2 * u₁) ^ 2 = (5 * k ^ 2 - 4) * v₁ ^ 2 - 4 * k ^ 2 := by
      linear_combination -4 * hsol1
    have hv1_sq : 1 ≤ v₁ ^ 2 := one_le_pow₀ hv₁
    have hk2_ge : 64 ≤ k ^ 2 := by nlinarith only [hk_ge]
    nlinarith only [hid, hv1_sq, hk2_ge]
  have h2u2_lt : 2 * u₂ < 3 * k * v₂ := by
    apply lt_of_sq_lt_sq_nonneg' (by positivity)
    have hid : (3 * k * v₂) ^ 2 - (2 * u₂) ^ 2 = (5 * k ^ 2 - 4) * v₂ ^ 2 - 4 * k ^ 2 := by
      linear_combination -4 * hsol2
    have hv2_sq : 1 ≤ v₂ ^ 2 := one_le_pow₀ hv₂
    have hk2_ge : 64 ≤ k ^ 2 := by nlinarith only [hk_ge]
    nlinarith only [hid, hv2_sq, hk2_ge]
  have h3kv12 : (k + ε) * u₃ + (k ^ 2 + ε * k + 1) * v₃ < 3 * k * (v₁ * v₂) := by
    have h1 : 2 * u₁ * v₂ < 3 * k * v₁ * v₂ := mul_lt_mul_of_pos_right h2u1_lt (by omega)
    have h2 : 2 * u₂ * v₁ < 3 * k * v₂ * v₁ := mul_lt_mul_of_pos_right h2u2_lt (by omega)
    have e1 : 2 * u₁ * v₂ + 2 * u₂ * v₁ = 2 * (u₁ * v₂ + v₁ * u₂) := by ring
    have e2 : 3 * k * v₁ * v₂ + 3 * k * v₂ * v₁ = 2 * (3 * k * (v₁ * v₂)) := by ring
    linarith only [h1, h2, e1, e2, hirr_12]
  have h12k2 : 4 * k * ((k + ε) * u₃ + (k ^ 2 + ε * k + 1) * v₃) < 12 * k ^ 2 * (v₁ * v₂) := by
    have h1 := mul_lt_mul_of_pos_left h3kv12 (by omega : 0 < 4 * k)
    have e : 4 * k * (3 * k * (v₁ * v₂)) = 12 * k ^ 2 * (v₁ * v₂) := by ring
    linarith only [h1, e]
  have hrev_gap : 3 * ((k + ε) ^ 2 * (u₃ + v₃)) <
      4 * k * ((k + ε) * u₃ + (k ^ 2 + ε * k + 1) * v₃) := by
    have hk3_p : 0 < k - 3 := by omega
    rcases hε with rfl | rfl
    · have hid : 4 * k * ((k + 1) * u₃ + (k ^ 2 + 1 * k + 1) * v₃) -
          3 * ((k + 1) ^ 2 * (u₃ + v₃)) =
          u₃ * ((k - 3) * (k + 1)) + v₃ * (4 * k ^ 2 * (k - 3) + 13 * k * (k - 3) + 37 * k - 3) := by
        ring
      have hp : 0 < u₃ * ((k - 3) * (k + 1)) +
          v₃ * ((4 * k ^ 2 * (k - 3) + 13 * k * (k - 3)) + (37 * k - 3)) := by
        have h37 : 0 < 37 * k - 3 := by omega
        have hk1 : 0 < k + 1 := by omega
        positivity
      have e_p : u₃ * ((k - 3) * (k + 1)) +
          v₃ * (4 * k ^ 2 * (k - 3) + 13 * k * (k - 3) + 37 * k - 3) =
          u₃ * ((k - 3) * (k + 1)) +
          v₃ * ((4 * k ^ 2 * (k - 3) + 13 * k * (k - 3)) + (37 * k - 3)) := by ring
      linarith only [hid, hp, e_p]
    · have hid : 4 * k * ((k + -1) * u₃ + (k ^ 2 + -1 * k + 1) * v₃) -
          3 * ((k + -1) ^ 2 * (u₃ + v₃)) =
          u₃ * ((k - 3) * (k + 3) + 2 * k + 6) +
            v₃ * ((4 * k ^ 2 * (k - 3) + 5 * k * (k - 3)) + (25 * k - 3)) := by
        ring
      have hp : 0 < u₃ * ((k - 3) * (k + 3) + (2 * k + 6)) +
          v₃ * ((4 * k ^ 2 * (k - 3) + 5 * k * (k - 3)) + (25 * k - 3)) := by
        have h25 : 0 < 25 * k - 3 := by omega
        have hk3 : 0 < k + 3 := by omega
        have h2k6 : 0 < 2 * k + 6 := by omega
        positivity
      have e_m : u₃ * ((k - 3) * (k + 3) + 2 * k + 6) +
          v₃ * ((4 * k ^ 2 * (k - 3) + 5 * k * (k - 3)) + (25 * k - 3)) =
          u₃ * ((k - 3) * (k + 3) + (2 * k + 6)) +
          v₃ * ((4 * k ^ 2 * (k - 3) + 5 * k * (k - 3)) + (25 * k - 3)) := by ring
      linarith only [hid, hp, e_m]
  linarith only [hupper_v12, h12k2, hrev_gap]

private lemma not_two_neg_signs {k ε : ℤ} (hk : 8 ≤ k) (hε : ε = 1 ∨ ε = -1)
    (ui wi uj wj ul wl : ℤ)
    (hui : 0 < ui) (huj : 0 < uj) (hul : 0 < ul)
    (hwl_lo : 1 ≤ |wl|) (hwl_hi : |wl| ≤ k - 2)
    (hsol_l : ul ^ 2 - (k ^ 2 + 1) * wl ^ 2 = k ^ 2)
    (hPr : ui * uj * ul + (k ^ 2 + 1) * (ui * wj * wl + wi * uj * wl + wi * wj * ul) =
      k ^ 2 * (k ^ 2 + ε * k + 1))
    (hPi : ui * uj * wl + ui * wj * ul + wi * uj * ul + (k ^ 2 + 1) * wi * wj * wl =
      k ^ 2 * (ε * k + 1))
    (hwi : wi = -(ε * |wi|)) (hwi_lo : 1 ≤ |wi|)
    (hwj : wj = -(ε * |wj|)) (hwj_lo : 1 ≤ |wj|) :
    False := by
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hp := (pairwise_from_three_product k ε ui wi uj wj ul wl (by omega) hsol_l hPr hPi).2.1
  have hlhs_neg : ε * (ui * wj + wi * uj) < 0 := by
    have hid : ε * (ui * wj + wi * uj) = -(ui * |wj| + |wi| * uj) := by
      nth_rw 1 [hwi]; nth_rw 1 [hwj]
      linear_combination -(ui * |wj| + |wi| * uj) * hε2
    rw [hid]
    have hp_sum : 0 < ui * |wj| + |wi| * uj := by positivity
    linarith only [hp_sum]
  have hul_ge : k * |wl| + 1 ≤ ul := by
    have hgt : k * |wl| < ul := by
      apply lt_of_sq_lt_sq_nonneg' (le_of_lt hul)
      have e : ul ^ 2 - (k * |wl|) ^ 2 = k ^ 2 + wl ^ 2 := by
        rw [mul_pow, sq_abs]; linear_combination hsol_l
      have hp_k : 0 < k ^ 2 + wl ^ 2 := by positivity
      linarith only [e, hp_k]
    omega
  have hwl_decomp : wl = ε * |wl| ∨ wl = -(ε * |wl|) := by
    rcases le_or_gt 0 wl with hw0 | hw0
    · rw [abs_of_nonneg hw0]; rcases hε with rfl | rfl <;> [left; right] <;> ring
    · rw [abs_of_neg hw0]; rcases hε with rfl | rfl <;> [right; left] <;> ring
  have hrhs_pos : 0 < ε * (-(k ^ 2 + ε * k + 1) * wl + (ε * k + 1) * ul) := by
    rcases hwl_decomp with hwl_p | hwl_n
    · have hid : ε * (-(k ^ 2 + ε * k + 1) * wl + (ε * k + 1) * ul) =
          (k + ε) * ul - (k ^ 2 + ε * k + 1) * |wl| := by
        nth_rw 1 [hwl_p]
        linear_combination (-(k ^ 2 + ε * k + 1) * |wl| + k * ul) * hε2
      rw [hid]
      have hk_ep : 0 < k + ε := by rcases hε with rfl | rfl <;> omega
      have h1 := mul_le_mul_of_nonneg_left hul_ge (le_of_lt hk_ep)
      have e : (k + ε) * (k * |wl| + 1) - (k ^ 2 + ε * k + 1) * |wl| = k + ε - |wl| := by ring
      rcases hε with rfl | rfl <;> linarith only [h1, e, hwl_hi]
    · have hid : ε * (-(k ^ 2 + ε * k + 1) * wl + (ε * k + 1) * ul) =
          (k + ε) * ul + (k ^ 2 + ε * k + 1) * |wl| := by
        nth_rw 1 [hwl_n]
        linear_combination ((k ^ 2 + ε * k + 1) * |wl| + k * ul) * hε2
      rw [hid]
      have hk_ep : 0 < k + ε := by rcases hε with rfl | rfl <;> omega
      have hk2_ep : 0 < k ^ 2 + ε * k + 1 := by
        rcases hε with rfl | rfl
        · positivity
        · have e : k ^ 2 + -1 * k + 1 = k * (k - 1) + 1 := by ring
          have hk1 : 0 < k - 1 := by omega
          rw [e]; positivity
      positivity
  rw [hp] at hlhs_neg
  linarith only [hlhs_neg, hrhs_pos]

/-- **Universal Three-Split Exclusion Theorem**:
Let `a, b, c ≥ 2` be pairwise coprime integers. It is impossible for `x^2 - (k^2 + 1) * y^2 = k^2`
(`k = a * b * c`) to admit three signed exceptional solutions splitting `(a, b * c)`, `(b, a * c)`,
and `(c, a * b)` respectively. -/
theorem no_three_splits_coprime_factors {a b c u₁ w₁ u₂ w₂ u₃ w₃ : ℤ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hab : IsCoprime a b) (hac : IsCoprime a c) (hbc : IsCoprime b c)
    (S₁ : SignedFactorSplit a (b * c) u₁ w₁)
    (S₂ : SignedFactorSplit b (a * c) u₂ w₂)
    (S₃ : SignedFactorSplit c (a * b) u₃ w₃) :
    False := by
  rcases three_splits_product_identity ha hb hc hab hac hbc S₁ S₂ S₃ with ⟨ε, hε, hPrat, hPirr⟩
  have hk_ge : 8 ≤ a * b * c := eight_le_mul_three ha hb hc
  have sign_decomp : ∀ (w v : ℤ), |w| = v → w = ε * v ∨ w = -(ε * v) := by
    intro w v hv
    subst hv
    rcases le_or_gt 0 w with hw0 | hw0
    · rw [abs_of_nonneg hw0]; rcases hε with rfl | rfl <;> [left; right] <;> ring
    · rw [abs_of_neg hw0]; rcases hε with rfl | rfl <;> [right; left] <;> ring
  have hsol1_k : u₁ ^ 2 - ((a * b * c) ^ 2 + 1) * w₁ ^ 2 = (a * b * c) ^ 2 := by
    simpa only [show a * (b * c) = a * b * c by ring] using S₁.hsol
  have hsol2_k : u₂ ^ 2 - ((a * b * c) ^ 2 + 1) * w₂ ^ 2 = (a * b * c) ^ 2 := by
    simpa only [show b * (a * c) = a * b * c by ring] using S₂.hsol
  have hsol3_k : u₃ ^ 2 - ((a * b * c) ^ 2 + 1) * w₃ ^ 2 = (a * b * c) ^ 2 := by
    simpa only [show c * (a * b) = a * b * c by ring] using S₃.hsol
  have hw1_ge : 1 ≤ |w₁| := S₁.hw_ge
  have hw2_ge : 1 ≤ |w₂| := S₂.hw_ge
  have hw3_ge : 1 ≤ |w₃| := S₃.hw_ge
  have hw1_le : |w₁| ≤ a * b * c - 2 := by
    simpa only [show a * (b * c) = a * b * c by ring] using S₁.hw_le
  have hw2_le : |w₂| ≤ a * b * c - 2 := by
    simpa only [show b * (a * c) = a * b * c by ring] using S₂.hw_le
  have hw3_le : |w₃| ≤ a * b * c - 2 := by
    simpa only [show c * (a * b) = a * b * c by ring] using S₃.hw_le
  have swap_g : ∀ {f g1 g2 u w : ℤ}, SignedFactorSplit f (g1 * g2) u w →
      SignedFactorSplit f (g2 * g1) u w := by
    intro f g1 g2 u w S
    exact ⟨S.hu_pos, S.hw_ge, by simpa only [mul_comm g1 g2] using S.hw_le,
      by simpa only [mul_comm g1 g2] using S.hsol, S.hdvd_add,
      by simpa only [mul_comm g1 g2] using S.hdvd_sub⟩
  let v₁ : ℤ := |w₁|
  let v₂ : ℤ := |w₂|
  let v₃ : ℤ := |w₃|
  have hv1_eq : |w₁| = v₁ := rfl
  have hv2_eq : |w₂| = v₂ := rfl
  have hv3_eq : |w₃| = v₃ := rfl
  change 1 ≤ v₁ at hw1_ge
  change 1 ≤ v₂ at hw2_ge
  change 1 ≤ v₃ at hw3_ge
  rcases sign_decomp w₁ v₁ hv1_eq with hw1_p | hw1_n <;>
    rcases sign_decomp w₂ v₂ hv2_eq with hw2_p | hw2_n <;>
    rcases sign_decomp w₃ v₃ hv3_eq with hw3_p | hw3_n
  · exact no_three_splits_all_same_sign ha hb hc hε
      (by rw [← hw1_p]; exact S₁) (by rw [← hw2_p]; exact S₂) (by rw [← hw3_p]; exact S₃)
      hw1_ge hw2_ge hw3_ge
      (by rw [← hw1_p, ← hw2_p, ← hw3_p]; exact hPrat)
      (by rw [← hw1_p, ← hw2_p, ← hw3_p]; exact hPirr)
  · exact no_three_splits_mixed_sign ha hb hc hab hac hbc hε
      (by rw [← hw1_p]; exact S₁) (by rw [← hw2_p]; exact S₂) (by rw [← hw3_n]; exact S₃)
      hw1_ge hw2_ge hw3_ge
      (by rw [← hw1_p, ← hw2_p, ← hw3_n]; exact hPrat)
      (by rw [← hw1_p, ← hw2_p, ← hw3_n]; exact hPirr)
  · exact no_three_splits_mixed_sign ha hc hb hac hab hbc.symm hε
      (swap_g (by rw [← hw1_p]; exact S₁)) (by rw [← hw3_p]; exact S₃) (by rw [← hw2_n]; exact S₂)
      hw1_ge hw3_ge hw2_ge
      (by rw [← hw1_p, ← hw3_p, ← hw2_n]; linear_combination hPrat)
      (by rw [← hw1_p, ← hw3_p, ← hw2_n]; linear_combination hPirr)
  · exact not_two_neg_signs hk_ge hε u₂ w₂ u₃ w₃ u₁ w₁
      S₂.hu_pos S₃.hu_pos S₁.hu_pos S₁.hw_ge hw1_le hsol1_k
      (by linear_combination hPrat) (by linear_combination hPirr)
      hw2_n hw2_ge hw3_n hw3_ge
  · exact no_three_splits_mixed_sign hb hc ha hbc hab.symm hac.symm hε
      (swap_g (by rw [← hw2_p]; exact S₂)) (swap_g (by rw [← hw3_p]; exact S₃))
      (by rw [← hw1_n]; exact S₁)
      hw2_ge hw3_ge hw1_ge
      (by rw [← hw2_p, ← hw3_p, ← hw1_n]; linear_combination hPrat)
      (by rw [← hw2_p, ← hw3_p, ← hw1_n]; linear_combination hPirr)
  · exact not_two_neg_signs hk_ge hε u₁ w₁ u₃ w₃ u₂ w₂
      S₁.hu_pos S₃.hu_pos S₂.hu_pos S₂.hw_ge hw2_le hsol2_k
      (by linear_combination hPrat) (by linear_combination hPirr)
      hw1_n hw1_ge hw3_n hw3_ge
  · exact not_two_neg_signs hk_ge hε u₁ w₁ u₂ w₂ u₃ w₃
      S₁.hu_pos S₂.hu_pos S₃.hu_pos S₃.hw_ge hw3_le hsol3_k
      hPrat hPirr hw1_n hw1_ge hw2_n hw2_ge
  · exact not_two_neg_signs hk_ge hε u₁ w₁ u₂ w₂ u₃ w₃
      S₁.hu_pos S₂.hu_pos S₃.hu_pos S₃.hw_ge hw3_le hsol3_k
      hPrat hPirr hw1_n hw1_ge hw2_n hw2_ge


end TruthMines.Results.DujellaPellianUnicity
