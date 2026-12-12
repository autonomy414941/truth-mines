import TruthMines.DujellaPellianUnicity.ThreeSplitExclusion

/-!
# Third-Split Construction and Universal Primitive Unicity for `ω(k) ≤ 3`

Building on `no_three_splits_coprime_factors`, this module constructs the third factor split from
any two distinct isolated prime-power splits and proves universal primitive (`gcd(x, y) = 1`)
unicity for all `k` with `ω(k) ≤ 3`, including all even `k = 2^a * p^m * q^n` (`a, m, n ≥ 1`)
and all odd `k = p^m * q^n * r^l`.
-/

set_option autoImplicit false

namespace TruthMines.DujellaPellianUnicity

/-! ## Third-Split Construction and Universal Primitive Unicity for `ω(k) ≤ 3` -/

/-- Two splits isolating `a` and `b` respectively on `k = a * b * c` (`a, b, c ≥ 2` pairwise
coprime, with `c` either odd or `c = 2^e` with `e ≥ 1` and `a, b` odd) cannot coexist: they
either violate `no_coprime_pell_small_norm` (when `c = 2`) or generate a third split for `c`
contradicting `no_three_splits_coprime_factors`. -/
theorem no_two_distinct_splits_prime_power_third {a b c u₁ w₁ u₂ w₂ : ℤ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hab : IsCoprime a b) (hac : IsCoprime a c) (hbc : IsCoprime b c)
    (S₁ : SignedFactorSplit a (b * c) u₁ w₁)
    (S₂ : SignedFactorSplit b (a * c) u₂ w₂)
    (hw1_c : IsCoprime w₁ c) (hw2_c : IsCoprime w₂ c)
    (hc_case : IsCoprime (2 : ℤ) c ∨
      (∃ e : ℕ, 1 ≤ e ∧ c = (2 : ℤ) ^ e ∧ IsCoprime (2 : ℤ) a ∧ IsCoprime (2 : ℤ) b)) :
    False := by
  let k : ℤ := a * b * c
  let d : ℤ := k ^ 2 + 1
  have hk_ge : 8 ≤ k := eight_le_mul_three ha hb hc
  let A12 : ℤ := u₁ * u₂ + d * w₁ * w₂
  let B12 : ℤ := u₁ * w₂ + w₁ * u₂
  rcases S₁.hdvd_add with ⟨R1, hR1⟩
  rcases S₁.hdvd_sub with ⟨S1', hS1'⟩
  rcases S₂.hdvd_add with ⟨R2, hR2⟩
  rcases S₂.hdvd_sub with ⟨S2', hS2'⟩
  have hd_eq : d = a ^ 2 * b ^ 2 * c ^ 2 + 1 := by dsimp [d, k]; ring
  have ha_A : a ^ 2 ∣ A12 := by
    refine ⟨R1 * S2' * a ^ 2 * c ^ 2 + R1 * w₂ - S2' * c ^ 2 * w₁ + b ^ 2 * c ^ 2 * w₁ * w₂, ?_⟩
    have hu1 : u₁ = a ^ 2 * R1 - w₁ := by linarith
    have hu2 : u₂ = w₂ + a ^ 2 * c ^ 2 * S2' := by linarith
    dsimp [A12]; rw [hu1, hu2, hd_eq]; ring
  have ha_B : a ^ 2 ∣ B12 := by
    refine ⟨R1 * w₂ + S2' * c ^ 2 * w₁, ?_⟩
    have hu1 : u₁ = a ^ 2 * R1 - w₁ := by linarith
    have hu2 : u₂ = w₂ + a ^ 2 * c ^ 2 * S2' := by linarith
    dsimp [B12]; rw [hu1, hu2]; ring
  have hb_A : b ^ 2 ∣ A12 := by
    refine ⟨R2 * S1' * b ^ 2 * c ^ 2 + R2 * w₁ - S1' * c ^ 2 * w₂ + a ^ 2 * c ^ 2 * w₁ * w₂, ?_⟩
    have hu1 : u₁ = w₁ + b ^ 2 * c ^ 2 * S1' := by linarith
    have hu2 : u₂ = b ^ 2 * R2 - w₂ := by linarith
    dsimp [A12]; rw [hu1, hu2, hd_eq]; ring
  have hb_B : b ^ 2 ∣ B12 := by
    refine ⟨R2 * w₁ + S1' * c ^ 2 * w₂, ?_⟩
    have hu1 : u₁ = w₁ + b ^ 2 * c ^ 2 * S1' := by linarith
    have hu2 : u₂ = b ^ 2 * R2 - w₂ := by linarith
    dsimp [B12]; rw [hu1, hu2]; ring
  have hc_AB : c ^ 2 ∣ (A12 - B12) := by
    refine ⟨S1' * S2' * a ^ 2 * b ^ 2 * c ^ 2 + a ^ 2 * b ^ 2 * w₁ * w₂, ?_⟩
    have hu1 : u₁ = w₁ + b ^ 2 * c ^ 2 * S1' := by linarith
    have hu2 : u₂ = w₂ + a ^ 2 * c ^ 2 * S2' := by linarith
    dsimp [A12, B12]; rw [hu1, hu2, hd_eq]; ring
  have hB12_mod_c2 : B12 = 2 * w₁ * w₂ + c ^ 2 * (w₁ * a ^ 2 * S2' + w₂ * b ^ 2 * S1') := by
    have hu1 : u₁ = w₁ + b ^ 2 * c ^ 2 * S1' := by linarith
    have hu2 : u₂ = w₂ + a ^ 2 * c ^ 2 * S2' := by linarith
    dsimp [B12]; rw [hu1, hu2]; ring
  have hab_A : (a ^ 2 * b ^ 2) ∣ A12 :=
    mul_dvd_of_isCoprime hab.pow_left.pow_right ha_A hb_A
  have hab_B : (a ^ 2 * b ^ 2) ∣ B12 :=
    mul_dvd_of_isCoprime hab.pow_left.pow_right ha_B hb_B
  rcases hab_A with ⟨Xc, hXc⟩
  rcases hab_B with ⟨Yc, hYc⟩
  have hc_XcYc : c ^ 2 ∣ (Xc - Yc) := by
    have hd_prod : c ^ 2 ∣ (a ^ 2 * b ^ 2) * (Xc - Yc) := by
      simpa [show (a ^ 2 * b ^ 2) * (Xc - Yc) = A12 - B12 by linarith] using hc_AB
    have hcop_cab : IsCoprime (c ^ 2) (a ^ 2 * b ^ 2) :=
      IsCoprime.mul_right hac.symm.pow_left.pow_right hbc.symm.pow_left.pow_right
    exact dvd_of_isCoprime_dvd_mul hcop_cab hd_prod
  rcases hc_XcYc with ⟨Tc, hTc⟩
  have hXc_eq : Xc = Yc + c ^ 2 * Tc := by linarith
  have hsol1 : u₁ ^ 2 - d * w₁ ^ 2 = k ^ 2 := by
    simpa [show a * (b * c) = k by dsimp [k]; ring] using S₁.hsol
  have hsol2 : u₂ ^ 2 - d * w₂ ^ 2 = k ^ 2 := by
    simpa [show b * (a * c) = k by dsimp [k]; ring] using S₂.hsol
  have hXc_norm : Xc ^ 2 - d * Yc ^ 2 = c ^ 4 := by
    have hmul : (a ^ 2 * b ^ 2) ^ 2 * (Xc ^ 2 - d * Yc ^ 2) = (a ^ 2 * b ^ 2) ^ 2 * c ^ 4 := by
      calc
        (a ^ 2 * b ^ 2) ^ 2 * (Xc ^ 2 - d * Yc ^ 2)
            = (a ^ 2 * b ^ 2 * Xc) ^ 2 - d * (a ^ 2 * b ^ 2 * Yc) ^ 2 := by ring
        _ = A12 ^ 2 - d * B12 ^ 2 := by rw [← hXc, ← hYc]
        _ = (u₁ ^ 2 - d * w₁ ^ 2) * (u₂ ^ 2 - d * w₂ ^ 2) := by dsimp [A12, B12]; ring
        _ = k ^ 2 * k ^ 2 := by rw [hsol1, hsol2]
        _ = (a ^ 2 * b ^ 2) ^ 2 * c ^ 4 := by dsimp [k]; ring
    exact mul_left_cancel₀ (by positivity : (a ^ 2 * b ^ 2) ^ 2 ≠ 0) hmul
  have hYc_rel : Yc * (2 * Tc - a ^ 2 * b ^ 2 * Yc) = c ^ 2 * (1 - Tc ^ 2) := by
    have hmul : c ^ 2 * (Yc * (2 * Tc - a ^ 2 * b ^ 2 * Yc) - c ^ 2 * (1 - Tc ^ 2)) = 0 := by
      have h1 := hXc_norm
      rw [hXc_eq, hd_eq] at h1
      linear_combination h1
    have := (mul_eq_zero.mp hmul).resolve_left (by positivity : c ^ 2 ≠ 0)
    linarith
  -- Helper completing the proof whenever c^2 ∣ (2 * Tc - a^2 * b^2 * Yc)
  have finish_from_c2_dvd : c ^ 2 ∣ (2 * Tc - a ^ 2 * b ^ 2 * Yc) → False := by
    rintro ⟨qc, hqc⟩
    let vB : ℤ := k - 1
    let uB : ℤ := k ^ 2 - vB
    let U3 : ℤ := Tc * a ^ 2 * b ^ 2 * c ^ 2 - Tc * vB + Yc * a ^ 2 * b ^ 2 * vB + Yc * a ^ 2 * b ^ 2
    let V3 : ℤ := Tc * vB + Yc * a ^ 2 * b ^ 2
    have hA3 : Xc * uB + d * Yc * vB = c ^ 2 * U3 := by
      dsimp [U3, uB]; rw [hXc_eq, hd_eq]; dsimp [k]; ring
    have hB3 : Xc * vB + Yc * uB = c ^ 2 * V3 := by
      dsimp [V3, uB]; rw [hXc_eq]; dsimp [k]; ring
    have hU3_norm : U3 ^ 2 - d * V3 ^ 2 = k ^ 2 := by
      have huB_norm : uB ^ 2 - d * vB ^ 2 = k ^ 2 := by
        dsimp [uB, vB, d]; ring
      have hmul : c ^ 4 * (U3 ^ 2 - d * V3 ^ 2) = c ^ 4 * k ^ 2 := by
        calc
          c ^ 4 * (U3 ^ 2 - d * V3 ^ 2)
              = (c ^ 2 * U3) ^ 2 - d * (c ^ 2 * V3) ^ 2 := by ring
          _ = (Xc * uB + d * Yc * vB) ^ 2 - d * (Xc * vB + Yc * uB) ^ 2 := by rw [← hA3, ← hB3]
          _ = (Xc ^ 2 - d * Yc ^ 2) * (uB ^ 2 - d * vB ^ 2) := by ring
          _ = c ^ 4 * k ^ 2 := by rw [hXc_norm, huB_norm]
      exact mul_left_cancel₀ (by positivity : c ^ 4 ≠ 0) hmul
    have hc_add : c ^ 2 ∣ (U3 + (-V3)) := by
      refine ⟨Tc * a ^ 2 * b ^ 2 - vB * qc, ?_⟩
      have hid : U3 + (-V3) = Tc * a ^ 2 * b ^ 2 * c ^ 2 - vB * (2 * Tc - a ^ 2 * b ^ 2 * Yc) := by
        dsimp [U3, V3]; ring
      rw [hid, hqc]; ring
    have hab_sub : (a * b) ^ 2 ∣ (U3 - (-V3)) := by
      refine ⟨Tc * c ^ 2 + Yc * vB + 2 * Yc, ?_⟩
      dsimp [U3, V3]; ring
    have hcop_cab : IsCoprime c (a * b) := IsCoprime.mul_right hac.symm hbc.symm
    have hsol_3 : U3 ^ 2 - ((c * (a * b)) ^ 2 + 1) * (-V3) ^ 2 = (c * (a * b)) ^ 2 := by
      simpa [show c * (a * b) = k by dsimp [k]; ring] using hU3_norm
    rcases descent_split_solution hc (by nlinarith : 2 ≤ a * b) hcop_cab hsol_3 hc_add hab_sub
      with ⟨u₃, w₃, S₃⟩
    exact no_three_splits_coprime_factors ha hb hc hab hac hbc S₁ S₂ S₃
  rcases hc_case with hc_odd | ⟨e, he_ge1, hc_pow, ha_odd, hb_odd⟩
  · -- Case A: c is odd (gcd(2, c) = 1)
    have hcop_2w : IsCoprime (2 * w₁ * w₂) (c ^ 2) := by
      have h1 : IsCoprime (2 * w₁) c := IsCoprime.mul_left hc_odd hw1_c
      have h2 : IsCoprime (2 * w₁ * w₂) c := IsCoprime.mul_left h1 hw2_c
      exact h2.pow_right
    have hcop_Bc : IsCoprime B12 (c ^ 2) := by
      rcases hcop_2w with ⟨ca, cb, hcab⟩
      refine ⟨ca, cb - ca * (w₁ * a ^ 2 * S2' + w₂ * b ^ 2 * S1'), ?_⟩
      rw [hB12_mod_c2]
      linear_combination hcab
    have hcop_Yc : IsCoprime (c ^ 2) Yc :=
      (isCoprime_of_dvd_right hcop_Bc.symm ⟨a ^ 2 * b ^ 2, by rw [hYc]; ring⟩)
    apply finish_from_c2_dvd
    exact dvd_of_isCoprime_dvd_mul hcop_Yc ⟨1 - Tc ^ 2, hYc_rel⟩
  · -- Case B: c = 2^e (e ≥ 1), a and b odd
    have hw1_2 : IsCoprime (2 : ℤ) w₁ := by
      have h2_c : (2 : ℤ) ∣ c := by
        rcases Nat.exists_eq_add_of_le he_ge1 with ⟨e', rfl⟩
        rw [hc_pow, pow_add, pow_one]
        exact ⟨(2 : ℤ) ^ e', rfl⟩
      exact (isCoprime_of_dvd_right hw1_c h2_c).symm
    have hw2_2 : IsCoprime (2 : ℤ) w₂ := by
      have h2_c : (2 : ℤ) ∣ c := by
        rcases Nat.exists_eq_add_of_le he_ge1 with ⟨e', rfl⟩
        rw [hc_pow, pow_add, pow_one]
        exact ⟨(2 : ℤ) ^ e', rfl⟩
      exact (isCoprime_of_dvd_right hw2_c h2_c).symm
    have h2_dvd_Yc : (2 : ℤ) ∣ Yc := by
      have h2_B : (2 : ℤ) ∣ a ^ 2 * b ^ 2 * Yc := by
        rw [← hYc, hB12_mod_c2, hc_pow]
        rcases Nat.exists_eq_add_of_le he_ge1 with ⟨e', rfl⟩
        rw [pow_add, pow_one]
        refine ⟨w₁ * w₂ + 2 * ((2 : ℤ) ^ e') ^ 2 * (w₁ * a ^ 2 * S2' + w₂ * b ^ 2 * S1'), ?_⟩
        ring
      have hcop_2ab : IsCoprime (2 : ℤ) (a ^ 2 * b ^ 2) :=
        IsCoprime.mul_right ha_odd.pow_right hb_odd.pow_right
      exact dvd_of_isCoprime_dvd_mul hcop_2ab h2_B
    rcases h2_dvd_Yc with ⟨Yc', hYc'⟩
    have hcop_2Yc' : IsCoprime (2 : ℤ) Yc' := by
      rcases Int.even_or_odd Yc' with ⟨r, hr⟩ | ⟨r, hr⟩
      · exfalso
        have h4_B : (4 : ℤ) ∣ B12 := ⟨a ^ 2 * b ^ 2 * r, by rw [hYc, hYc', hr]; ring⟩
        have h4_c2 : (4 : ℤ) ∣ c ^ 2 * (w₁ * a ^ 2 * S2' + w₂ * b ^ 2 * S1') := by
          rcases Nat.exists_eq_add_of_le he_ge1 with ⟨e', rfl⟩
          rw [hc_pow, pow_add, pow_one]
          exact ⟨((2 : ℤ) ^ e') ^ 2 * (w₁ * a ^ 2 * S2' + w₂ * b ^ 2 * S1'), by ring⟩
        rcases h4_B with ⟨q1, hq1⟩
        rcases h4_c2 with ⟨q2, hq2⟩
        have h2_w : (2 : ℤ) ∣ w₁ * w₂ := ⟨q1 - q2, by linarith⟩
        exact not_dvd_of_isCoprime_of_ge_two (by norm_num) (IsCoprime.mul_right hw1_2 hw2_2) h2_w
      · exact ⟨-r, 1, by rw [hr]; ring⟩
    rcases eq_or_lt_of_le he_ge1 with he_eq1 | he_ge2
    · -- Subcase e = 1 (c = 2): (Xc/2)^2 - d * (Yc')^2 = 4 contradicts no_coprime_pell_small_norm!
      have hc2 : c = 2 := by rw [hc_pow, ← he_eq1]; norm_num
      let Xc' : ℤ := Yc' + 2 * Tc
      have hXc_2 : Xc = 2 * Xc' := by dsimp [Xc']; rw [hXc_eq, hYc', hc2]; ring
      have hnorm4 : Xc' ^ 2 - (k ^ 2 + 1) * Yc' ^ 2 = 4 := by
        have hmul : 4 * (Xc' ^ 2 - d * Yc' ^ 2) = 4 * 4 := by
          calc
            4 * (Xc' ^ 2 - d * Yc' ^ 2) = (2 * Xc') ^ 2 - d * (2 * Yc') ^ 2 := by ring
            _ = Xc ^ 2 - d * Yc ^ 2 := by rw [← hXc_2, ← hYc']
            _ = c ^ 4 := hXc_norm
            _ = 4 * 4 := by rw [hc2]; norm_num
        exact mul_left_cancel₀ (by norm_num) hmul
      have hcop_2Xc' : IsCoprime (2 : ℤ) Xc' := by
        rcases hcop_2Yc' with ⟨c1, c2, hc12⟩
        exact ⟨c1 - c2 * Tc, c2, by dsimp [Xc']; linear_combination hc12⟩
      have hcop_XY' : IsCoprime Xc' Yc' := by
        have h4_Xc' : IsCoprime (4 : ℤ) Xc' := by
          simpa [show (2 : ℤ) ^ 2 = 4 by norm_num] using (hcop_2Xc'.pow_left : IsCoprime ((2 : ℤ) ^ 2) Xc')
        rcases h4_Xc' with ⟨c1, c2, hc12⟩
        refine ⟨c1 * Xc' + c2, -(c1 * (k ^ 2 + 1) * Yc'), ?_⟩
        linear_combination hc12 + c1 * hnorm4
      exact no_coprime_pell_small_norm (by omega : 1 ≤ k) hcop_XY' hnorm4
        (by norm_num) (by rw [abs_of_pos (by norm_num)]; omega)
    · -- Subcase e ≥ 2 (16 ∣ c^2): Tc must be odd, giving 8 ∣ (1 - Tc^2) and c^2 ∣ (2 Tc - a^2 b^2 Yc)
      have he2 : 2 ≤ e := he_ge2
      rcases Nat.exists_eq_add_of_le he2 with ⟨e', he_eq⟩
      have hc2_16 : ∃ r : ℤ, c ^ 2 = 16 * r := by
        refine ⟨((2 : ℤ) ^ e') ^ 2, ?_⟩
        rw [hc_pow, he_eq, pow_add]
        ring
      have hTc_odd : ∃ qt : ℤ, Tc = 2 * qt + 1 := by
        rcases Int.even_or_odd Tc with ⟨qt, hqt0⟩ | ⟨qt, hqt⟩
        · exfalso
          have hqt : Tc = 2 * qt := by linarith
          rcases hc2_16 with ⟨r, hr⟩
          have hrel4 : 4 * (Yc' * (2 * qt - a ^ 2 * b ^ 2 * Yc')) =
              4 * (4 * r * (1 - (2 * qt) ^ 2)) := by
            calc
              4 * (Yc' * (2 * qt - a ^ 2 * b ^ 2 * Yc'))
                  = (2 * Yc') * (2 * (2 * qt) - a ^ 2 * b ^ 2 * (2 * Yc')) := by ring
              _ = Yc * (2 * Tc - a ^ 2 * b ^ 2 * Yc) := by rw [← hYc', ← hqt]
              _ = c ^ 2 * (1 - Tc ^ 2) := hYc_rel
              _ = 4 * (4 * r * (1 - (2 * qt) ^ 2)) := by rw [hr, hqt]; ring
          have h2_lhs : (2 : ℤ) ∣ Yc' * (2 * qt - a ^ 2 * b ^ 2 * Yc') :=
            ⟨2 * r * (1 - (2 * qt) ^ 2), by
              have := mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0) hrel4
              linarith⟩
          have hcop_diff : IsCoprime (2 : ℤ) (2 * qt - a ^ 2 * b ^ 2 * Yc') := by
            have hcop_prod : IsCoprime (2 : ℤ) (a ^ 2 * b ^ 2 * Yc') :=
              IsCoprime.mul_right (IsCoprime.mul_right ha_odd.pow_right hb_odd.pow_right) hcop_2Yc'
            rcases hcop_prod with ⟨c1, c2, hc12⟩
            exact ⟨c1 + c2 * qt, -c2, by linear_combination hc12⟩
          exact not_dvd_of_isCoprime_of_ge_two (by norm_num)
            (IsCoprime.mul_right hcop_2Yc' hcop_diff) h2_lhs
        · exact ⟨qt, hqt⟩
      rcases hTc_odd with ⟨qt, hqt⟩
      have h8_dvd : ∃ w : ℤ, 1 - Tc ^ 2 = 8 * w := by
        rcases Int.even_or_odd qt with ⟨qw, hqw⟩ | ⟨qw, hqw⟩
        · exact ⟨-(qw * (2 * qw + 1)), by rw [hqt, hqw]; ring⟩
        · exact ⟨-((2 * qw + 1) * (qw + 1)), by rw [hqt, hqw]; ring⟩
      rcases h8_dvd with ⟨w, hw⟩
      have hc2_dvd_prod : c ^ 2 ∣ Yc' * (2 * Tc - a ^ 2 * b ^ 2 * Yc) := by
        refine ⟨4 * w, ?_⟩
        have hmul : 2 * (Yc' * (2 * Tc - a ^ 2 * b ^ 2 * Yc)) = 2 * (c ^ 2 * (4 * w)) := by
          calc
            2 * (Yc' * (2 * Tc - a ^ 2 * b ^ 2 * Yc))
                = Yc * (2 * Tc - a ^ 2 * b ^ 2 * Yc) := by rw [hYc']; ring
            _ = c ^ 2 * (1 - Tc ^ 2) := hYc_rel
            _ = 2 * (c ^ 2 * (4 * w)) := by rw [hw]; ring
        exact mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) hmul
      have hcop_c2_Yc' : IsCoprime (c ^ 2) Yc' := by
        rw [hc_pow]
        exact hcop_2Yc'.pow_left.pow_left
      apply finish_from_c2_dvd
      exact dvd_of_isCoprime_dvd_mul hcop_c2_Yc' hc2_dvd_prod

/-! ## Universal Primitive (`gcd(x, y) = 1`) Unicity for `ω(k) ≤ 3` -/

/-- A prime-power factor `f = p^m` (`p` prime, `m ≥ 1`). -/
def IsPrimePowerFactor (f : ℤ) : Prop :=
  ∃ (p : ℕ) (m : ℕ), Nat.Prime p ∧ 1 ≤ m ∧ f = (p : ℤ) ^ m

lemma two_le_of_isPrimePowerFactor {f : ℤ} (hf : IsPrimePowerFactor f) : 2 ≤ f := by
  rcases hf with ⟨p, m, hp, hm, rfl⟩
  rcases Nat.exists_eq_add_of_le hm with ⟨m', rfl⟩
  have hp2 : 2 ≤ (p : ℤ) := by exact_mod_cast hp.two_le
  have hpm : 1 ≤ (p : ℤ) ^ m' := one_le_pow₀ (by omega)
  calc
    (2 : ℤ) = 2 * 1 := by ring
    _ ≤ (p : ℤ) ^ 1 * (p : ℤ) ^ m' := by
        rw [pow_one]; exact mul_le_mul hp2 hpm (by omega) (by omega)
    _ = (p : ℤ) ^ (1 + m') := (pow_add (p : ℤ) 1 m').symm

lemma isCoprime_two_or_two_pow_of_isPrimePowerFactor {f : ℤ} (hf : IsPrimePowerFactor f) :
    IsCoprime (2 : ℤ) f ∨ (∃ e : ℕ, 1 ≤ e ∧ f = (2 : ℤ) ^ e) := by
  rcases hf with ⟨p, m, hp, hm, rfl⟩
  by_cases hp2 : p = 2
  · subst hp2; exact Or.inr ⟨m, hm, rfl⟩
  · have h := isCoprime_pow_of_distinct_natPrime Nat.prime_two hp (Ne.symm hp2) 1 m
    exact Or.inl (by simpa using h)

/-- Local sign splitting for a coprime Dujella solution `x^2 - (k^2 + 1) * y^2 = k^2` at any
prime-power factor `f = p^m` whose complementary cofactor `g` (`k = f * g`) is coprime to `f`. -/
theorem prime_power_factor_sign_split {k f g x y : ℤ}
    (hf : IsPrimePowerFactor f) (hcop_fg : IsCoprime f g) (hk : k = f * g)
    (hcop_xy : IsCoprime x y) (hsol : IsDujellaPellSolution k x y) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ f ^ 2 ∣ (x - ε * y) := by
  unfold IsDujellaPellSolution at hsol
  have hcop_yk : IsCoprime y k := by
    rcases (hcop_xy.pow_left : IsCoprime (x ^ 2) y) with ⟨a, b, hab⟩
    refine ⟨a * (k ^ 2 + 1) * y + b, a * k, ?_⟩
    have hx2 : x ^ 2 = k ^ 2 + (k ^ 2 + 1) * y ^ 2 := by linarith
    calc
      (a * (k ^ 2 + 1) * y + b) * y + a * k * k
          = a * (k ^ 2 + (k ^ 2 + 1) * y ^ 2) + b * y := by ring
      _ = a * x ^ 2 + b * y := by rw [← hx2]
      _ = 1 := hab
  have hcop_xk : IsCoprime x k := by
    have hd_k : IsCoprime (k ^ 2 + 1) k := ⟨1, -k, by ring⟩
    have hdy_k : IsCoprime ((k ^ 2 + 1) * y ^ 2) k :=
      IsCoprime.mul_left hd_k hcop_yk.pow_left
    rcases hdy_k with ⟨a, b, hab⟩
    refine ⟨a * x, b - a * k, ?_⟩
    have hdy : (k ^ 2 + 1) * y ^ 2 = x ^ 2 - k ^ 2 := by linarith
    calc
      a * x * x + (b - a * k) * k = a * (x ^ 2 - k ^ 2) + b * k := by ring
      _ = a * ((k ^ 2 + 1) * y ^ 2) + b * k := by rw [← hdy]
      _ = 1 := hab
  rcases hf with ⟨p, m, hp, hm, rfl⟩
  by_cases hp2 : p = 2
  · subst hp2
    push_cast at hk hcop_fg
    have h2_f : (2 : ℤ) ∣ (2 : ℤ) ^ m := by
      rcases Nat.exists_eq_add_of_le hm with ⟨m', rfl⟩
      rw [pow_add, pow_one]; exact ⟨(2 : ℤ) ^ m', rfl⟩
    have hg_odd : IsCoprime g (2 : ℤ) := (isCoprime_of_dvd_right hcop_fg.symm h2_f)
    have hx_odd : IsCoprime x (2 : ℤ) :=
      isCoprime_of_dvd_right hcop_xk (dvd_trans h2_f ⟨g, by rw [hk]⟩)
    have hy_odd : IsCoprime y (2 : ℤ) :=
      isCoprime_of_dvd_right hcop_yk (dvd_trans h2_f ⟨g, by rw [hk]⟩)
    have hs_odd : IsCoprime (1 : ℤ) (2 : ℤ) := ⟨1, 0, by norm_num⟩
    rcases two_pow_sign_split hm hs_odd hg_odd hk (by ring : k = 1 * k) hx_odd hy_odd hsol
      with hsub | hadd
    · exact ⟨1, Or.inl rfl, by simpa using hsub⟩
    · exact ⟨-1, Or.inr rfl, by simpa using hadd⟩
  · have hp_f : (p : ℤ) ∣ (p : ℤ) ^ m := by
      rcases Nat.exists_eq_add_of_le hm with ⟨m', rfl⟩
      rw [pow_add, pow_one]; exact ⟨(p : ℤ) ^ m', rfl⟩
    have hcop_xp : IsCoprime x (p : ℤ) :=
      isCoprime_of_dvd_right hcop_xk (dvd_trans hp_f ⟨g, by rw [hk]⟩)
    have hdvd_diff : ((p : ℤ) ^ m) ^ 2 ∣ (x ^ 2 - y ^ 2) := by
      refine ⟨g ^ 2 * (1 + y ^ 2), ?_⟩
      have : x ^ 2 - y ^ 2 = k ^ 2 * (1 + y ^ 2) := by linarith
      rw [this, hk]; ring
    rcases odd_prime_pow_sign_split hp hp2 m hcop_xp hdvd_diff with hsub | hadd
    · exact ⟨1, Or.inl rfl, by simpa using hsub⟩
    · exact ⟨-1, Or.inr rfl, by simpa using hadd⟩

private def reduced_self_of_coprime_exceptional {k x y : ℤ}
    (hexc : IsExceptionalDujellaSolution k x y) (hcop_xy : IsCoprime x y) :
    ReducedDujellaSolution k x y := by
  rcases hexc with ⟨hsol, hx, hy, hy_lt⟩
  unfold IsDujellaPellSolution at hsol
  have hk_ge : 2 ≤ k := by omega
  have hcop_yk : IsCoprime y k := by
    rcases (hcop_xy.pow_left : IsCoprime (x ^ 2) y) with ⟨a, b, hab⟩
    refine ⟨a * (k ^ 2 + 1) * y + b, a * k, ?_⟩
    have hx2 : x ^ 2 = k ^ 2 + (k ^ 2 + 1) * y ^ 2 := by linarith
    calc
      (a * (k ^ 2 + 1) * y + b) * y + a * k * k
          = a * (k ^ 2 + (k ^ 2 + 1) * y ^ 2) + b * y := by ring
      _ = a * x ^ 2 + b * y := by rw [← hx2]
      _ = 1 := hab
  have hcop_xk : IsCoprime x k := by
    have hd_k : IsCoprime (k ^ 2 + 1) k := ⟨1, -k, by ring⟩
    have hdy_k : IsCoprime ((k ^ 2 + 1) * y ^ 2) k :=
      IsCoprime.mul_left hd_k hcop_yk.pow_left
    rcases hdy_k with ⟨a, b, hab⟩
    refine ⟨a * x, b - a * k, ?_⟩
    have hdy : (k ^ 2 + 1) * y ^ 2 = x ^ 2 - k ^ 2 := by linarith
    calc
      a * x * x + (b - a * k) * k = a * (x ^ 2 - k ^ 2) + b * k := by ring
      _ = a * ((k ^ 2 + 1) * y ^ 2) + b * k := by rw [← hdy]
      _ = 1 := hab
  exact
    { s := 1
      k₁ := k
      u := x
      v := y
      hs_pos := by norm_num
      hk₁_ge := hk_ge
      hu_pos := hx
      hv_pos := hy
      hv_lt := by omega
      hk_eq := (one_mul k).symm
      hx_eq := (one_mul x).symm
      hy_eq := (one_mul y).symm
      hcop_uv := hcop_xy
      hcop_uk := hcop_xk
      hcop_vk := hcop_yk
      hsol := hsol }

/-- **Universal Primitive Unicity for `ω(k) = 3` (Odd and Even)**:
For any three pairwise coprime prime powers `a, b, c` (covering all odd `k = p^m * q^n * r^l` and
all even `k = 2^e * p^m * q^n` with `e, m, n ≥ 1`), `k = a * b * c` admits at most one coprime
exceptional solution `(x, y)` (`IsCoprime x y`, `0 < y < k - 1`) to `x^2 - (k^2 + 1) * y^2 = k^2`. -/
theorem primitive_dujella_unicity_three_prime_powers {a b c x₁ y₁ x₂ y₂ : ℤ}
    (ha : IsPrimePowerFactor a) (hb : IsPrimePowerFactor b) (hc : IsPrimePowerFactor c)
    (hab : IsCoprime a b) (hac : IsCoprime a c) (hbc : IsCoprime b c)
    (hexc₁ : IsExceptionalDujellaSolution (a * b * c) x₁ y₁) (hcop₁ : IsCoprime x₁ y₁)
    (hexc₂ : IsExceptionalDujellaSolution (a * b * c) x₂ y₂) (hcop₂ : IsCoprime x₂ y₂) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  let k : ℤ := a * b * c
  have ha2 : 2 ≤ a := two_le_of_isPrimePowerFactor ha
  have hb2 : 2 ≤ b := two_le_of_isPrimePowerFactor hb
  have hc2 : 2 ≤ c := two_le_of_isPrimePowerFactor hc
  have hk_ge : 8 ≤ k := eight_le_mul_three ha2 hb2 hc2
  let hR₁ := reduced_self_of_coprime_exceptional hexc₁ hcop₁
  let hR₂ := reduced_self_of_coprime_exceptional hexc₂ hcop₂
  -- Sign vectors for solution 1 and solution 2
  rcases prime_power_factor_sign_split ha (IsCoprime.mul_right hab hac)
    (by ring) hcop₁ hexc₁.1 with ⟨ea₁, hea₁, hda₁⟩
  rcases prime_power_factor_sign_split hb (IsCoprime.mul_right hab.symm hbc)
    (by ring) hcop₁ hexc₁.1 with ⟨eb₁, heb₁, hdb₁⟩
  rcases prime_power_factor_sign_split hc (IsCoprime.mul_right hac.symm hbc.symm)
    (by ring) hcop₁ hexc₁.1 with ⟨ec₁, hec₁, hdc₁⟩
  rcases prime_power_factor_sign_split ha (IsCoprime.mul_right hab hac)
    (by ring) hcop₂ hexc₂.1 with ⟨ea₂, hea₂, hda₂⟩
  rcases prime_power_factor_sign_split hb (IsCoprime.mul_right hab.symm hbc)
    (by ring) hcop₂ hexc₂.1 with ⟨eb₂, heb₂, hdb₂⟩
  rcases prime_power_factor_sign_split hc (IsCoprime.mul_right hac.symm hbc.symm)
    (by ring) hcop₂ hexc₂.1 with ⟨ec₂, hec₂, hdc₂⟩
  have hnot_all₁ : ¬ (ea₁ = eb₁ ∧ eb₁ = ec₁) := by
    rintro ⟨h12, h23⟩
    rw [← h12] at hdb₁
    rw [← h23, ← h12] at hdc₁
    have hab_d := mul_dvd_of_isCoprime hab.pow_left.pow_right hda₁ hdb₁
    have hk_d := mul_dvd_of_isCoprime
      (IsCoprime.mul_left hac.pow_left.pow_right hbc.pow_left.pow_right) hab_d hdc₁
    have hk_d' : hR₁.k₁ ^ 2 ∣ (hR₁.u - ea₁ * hR₁.v) := by
      change (a * b * c) ^ 2 ∣ (x₁ - ea₁ * y₁)
      simpa only [show a ^ 2 * b ^ 2 * c ^ 2 = (a * b * c) ^ 2 by ring] using hk_d
    exact not_sq_dvd_sub_or_add (by omega) hexc₁ hR₁ hea₁ hk_d'
  have hnot_all₂ : ¬ (ea₂ = eb₂ ∧ eb₂ = ec₂) := by
    rintro ⟨h12, h23⟩
    rw [← h12] at hdb₂
    rw [← h23, ← h12] at hdc₂
    have hab_d := mul_dvd_of_isCoprime hab.pow_left.pow_right hda₂ hdb₂
    have hk_d := mul_dvd_of_isCoprime
      (IsCoprime.mul_left hac.pow_left.pow_right hbc.pow_left.pow_right) hab_d hdc₂
    have hk_d' : hR₂.k₁ ^ 2 ∣ (hR₂.u - ea₂ * hR₂.v) := by
      change (a * b * c) ^ 2 ∣ (x₂ - ea₂ * y₂)
      simpa only [show a ^ 2 * b ^ 2 * c ^ 2 = (a * b * c) ^ 2 by ring] using hk_d
    exact not_sq_dvd_sub_or_add (by omega) hexc₂ hR₂ hea₂ hk_d'
  -- Helper when all three ratios (ea₁*ea₂, eb₁*eb₂, ec₁*ec₂) agree in sign s ∈ {1, -1}
  have eq_of_proportional_signs :
      (ea₁ = ea₂ ∧ eb₁ = eb₂ ∧ ec₁ = ec₂) ∨
      (ea₁ = -ea₂ ∧ eb₁ = -eb₂ ∧ ec₁ = -ec₂) →
      x₁ = x₂ ∧ y₁ = y₂ := by
    rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · -- Same signs: f^2 ∣ (x₁ * y₂ - y₁ * x₂) for f ∈ {a, b, c}
      have cross_sub : ∀ (f e : ℤ), (e = 1 ∨ e = -1) → f ^ 2 ∣ (x₁ - e * y₁) →
          f ^ 2 ∣ (x₂ - e * y₂) → f ^ 2 ∣ (x₁ * y₂ - y₁ * x₂) := by
        intro f e he ⟨q1, hq1⟩ ⟨q2, hq2⟩
        refine ⟨q1 * y₂ - q2 * y₁, ?_⟩
        calc
          x₁ * y₂ - y₁ * x₂ = (x₁ - e * y₁) * y₂ - (x₂ - e * y₂) * y₁ := by ring
          _ = f ^ 2 * (q1 * y₂ - q2 * y₁) := by rw [hq1, hq2]; ring
      have ha_c := cross_sub a ea₁ hea₁ hda₁ (by rw [← h1] at hda₂; exact hda₂)
      have hb_c := cross_sub b eb₁ heb₁ hdb₁ (by rw [← h2] at hdb₂; exact hdb₂)
      have hc_c := cross_sub c ec₁ hec₁ hdc₁ (by rw [← h3] at hdc₂; exact hdc₂)
      have hab_c := mul_dvd_of_isCoprime hab.pow_left.pow_right ha_c hb_c
      have hk_c : k ^ 2 ∣ (x₁ * y₂ - y₁ * x₂) := by
        simpa [show a ^ 2 * b ^ 2 * c ^ 2 = k ^ 2 by dsimp [k]; ring] using
          mul_dvd_of_isCoprime (IsCoprime.mul_left hac.pow_left.pow_right hbc.pow_left.pow_right)
            hab_c hc_c
      exact eq_of_dvd_cross_of_lt (by omega) hexc₁.1 hexc₂.1 hk_c
        hexc₁.2.1 hexc₂.2.1 hexc₁.2.2.1 hexc₂.2.2.1 (by linarith [hexc₁.2.2.2])
        (by linarith [hexc₂.2.2.2])
    · -- Opposite signs: f^2 ∣ (x₁ * y₂ + y₁ * x₂) for f ∈ {a, b, c}, impossible!
      exfalso
      have cross_add : ∀ (f e : ℤ), (e = 1 ∨ e = -1) → f ^ 2 ∣ (x₁ - e * y₁) →
          f ^ 2 ∣ (x₂ - (-e) * y₂) → f ^ 2 ∣ (x₁ * y₂ + y₁ * x₂) := by
        intro f e _he ⟨q1, hq1⟩ ⟨q2, hq2⟩
        refine ⟨q1 * y₂ + q2 * y₁, ?_⟩
        calc
          x₁ * y₂ + y₁ * x₂ = (x₁ - e * y₁) * y₂ + (x₂ - (-e) * y₂) * y₁ := by ring
          _ = f ^ 2 * (q1 * y₂ + q2 * y₁) := by rw [hq1, hq2]; ring
      have ha_c := cross_add a ea₁ hea₁ hda₁ (by convert hda₂ using 1; rw [h1]; ring)
      have hb_c := cross_add b eb₁ heb₁ hdb₁ (by convert hdb₂ using 1; rw [h2]; ring)
      have hc_c := cross_add c ec₁ hec₁ hdc₁ (by convert hdc₂ using 1; rw [h3]; ring)
      have hab_c := mul_dvd_of_isCoprime hab.pow_left.pow_right ha_c hb_c
      have hk_c : k ^ 2 ∣ (x₁ * y₂ + y₁ * x₂) := by
        simpa [show a ^ 2 * b ^ 2 * c ^ 2 = k ^ 2 by dsimp [k]; ring] using
          mul_dvd_of_isCoprime (IsCoprime.mul_left hac.pow_left.pow_right hbc.pow_left.pow_right)
            hab_c hc_c
      exact not_dvd_cross_add_of_exceptional (by omega) hexc₁ hexc₂ hk_c
  -- Helper building a SignedFactorSplit for an isolated factor f against (g1 * g2)
  have mk_split : ∀ (f g1 g2 x y ef : ℤ),
      f * (g1 * g2) = k → IsCoprime g1 g2 →
      IsExceptionalDujellaSolution k x y →
      (ef = 1 ∨ ef = -1) →
      f ^ 2 ∣ (x - ef * y) →
      g1 ^ 2 ∣ (x - (-ef) * y) →
      g2 ^ 2 ∣ (x - (-ef) * y) →
      SignedFactorSplit f (g1 * g2) x (-(ef * y)) := by
    intro f g1 g2 x y ef hfk hcop_g hexc hef hdf hdg1 hdg2
    have habs_ef : |ef| = 1 := by rcases hef with rfl | rfl <;> norm_num
    have hef2 : ef ^ 2 = 1 := by rcases hef with rfl | rfl <;> norm_num
    have hw_abs : |-(ef * y)| = y := by
      rw [abs_neg, abs_mul, habs_ef, one_mul, abs_of_pos hexc.2.2.1]
    refine
      { hu_pos := hexc.2.1
        hw_ge := by rw [hw_abs]; linarith [hexc.2.2.1]
        hw_le := by rw [hw_abs, hfk]; linarith [hexc.2.2.2]
        hsol := by
          have h := hexc.1
          unfold IsDujellaPellSolution at h
          rw [hfk]
          linear_combination h - ((k ^ 2 + 1) * y ^ 2) * hef2
        hdvd_add := by simpa [sub_eq_add_neg] using hdf
        hdvd_sub := by
          have h12 := mul_dvd_of_isCoprime hcop_g.pow_left.pow_right hdg1 hdg2
          convert h12 using 1 <;> ring }
  -- Helper proving c_case holds for any choice of (f1, f2, f3) permutation of (a, b, c)
  have third_factor_case : ∀ (f1 f2 f3 : ℤ),
      IsPrimePowerFactor f1 → IsPrimePowerFactor f2 → IsPrimePowerFactor f3 →
      IsCoprime f1 f3 → IsCoprime f2 f3 →
      IsCoprime (2 : ℤ) f3 ∨
        (∃ e : ℕ, 1 ≤ e ∧ f3 = (2 : ℤ) ^ e ∧ IsCoprime (2 : ℤ) f1 ∧ IsCoprime (2 : ℤ) f2) := by
    intro f1 f2 f3 hf1 hf2 hf3 hc13 hc23
    rcases isCoprime_two_or_two_pow_of_isPrimePowerFactor hf3 with hodd3 | ⟨e, he, hf3_pow⟩
    · exact Or.inl hodd3
    · right
      have h2_f3 : (2 : ℤ) ∣ f3 := by
        rcases Nat.exists_eq_add_of_le he with ⟨e', rfl⟩
        rw [hf3_pow, pow_add, pow_one]; exact ⟨(2 : ℤ) ^ e', rfl⟩
      exact ⟨e, he, hf3_pow,
        (isCoprime_of_dvd_right hc13 h2_f3).symm,
        (isCoprime_of_dvd_right hc23 h2_f3).symm⟩
  have cop_neg_eps_y : ∀ (e y f : ℤ), (e = 1 ∨ e = -1) → IsCoprime y k → f ∣ k →
      IsCoprime (-(e * y)) f := by
    intro e y f he hyk hfk
    have hyf : IsCoprime y f := isCoprime_of_dvd_right hyk hfk
    rcases he with rfl | rfl
    · simpa using hyf.neg_left
    · simpa using hyf
  -- Exhaust all 2^3 × 2^3 sign configurations cleanly!
  -- Each valid sign vector has either a isolated (eb = ec = -ea), b isolated (ea = ec = -eb),
  -- or c isolated (ea = eb = -ec).
  have classify_signs : ∀ (ea eb ec : ℤ),
      (ea = 1 ∨ ea = -1) → (eb = 1 ∨ eb = -1) → (ec = 1 ∨ ec = -1) →
      ¬ (ea = eb ∧ eb = ec) →
      (eb = -ea ∧ ec = -ea) ∨ (ea = -eb ∧ ec = -eb) ∨ (ea = -ec ∧ eb = -ec) := by
    rintro ea eb ec (rfl | rfl) (rfl | rfl) (rfl | rfl) hnot <;> simp at hnot ⊢
  have hcls1 := classify_signs ea₁ eb₁ ec₁ hea₁ heb₁ hec₁ hnot_all₁
  have hcls2 := classify_signs ea₂ eb₂ ec₂ hea₂ heb₂ hec₂ hnot_all₂
  have hy1_k : IsCoprime y₁ k := by
    simpa [hR₁, reduced_self_of_coprime_exceptional, k] using hR₁.hcop_vk
  have hy2_k : IsCoprime y₂ k := by
    simpa [hR₂, reduced_self_of_coprime_exceptional, k] using hR₂.hcop_vk
  rcases hcls1 with ⟨hb1_a, hc1_a⟩ | ⟨ha1_b, hc1_b⟩ | ⟨ha1_c, hb1_c⟩ <;>
    rcases hcls2 with ⟨hb2_a, hc2_a⟩ | ⟨ha2_b, hc2_b⟩ | ⟨ha2_c, hb2_c⟩
  · -- Both isolate a
    apply eq_of_proportional_signs
    rcases hea₁ with rfl | rfl <;> rcases hea₂ with rfl | rfl <;> simp_all
  · -- 1 isolates a, 2 isolates b (third is c)
    exfalso
    have S₁ := mk_split a b c x₁ y₁ ea₁ (by dsimp [k]; ring) hbc hexc₁ hea₁
      hda₁ (by rw [hb1_a] at hdb₁; exact hdb₁) (by rw [hc1_a] at hdc₁; exact hdc₁)
    have S₂ := mk_split b a c x₂ y₂ eb₂ (by dsimp [k]; ring) hac hexc₂ heb₂
      hdb₂ (by rw [ha2_b] at hda₂; exact hda₂) (by rw [hc2_b] at hdc₂; exact hdc₂)
    exact no_two_distinct_splits_prime_power_third ha2 hb2 hc2 hab hac hbc S₁ S₂
      (cop_neg_eps_y ea₁ y₁ c hea₁ hy1_k ⟨a * b, by dsimp [k]; ring⟩)
      (cop_neg_eps_y eb₂ y₂ c heb₂ hy2_k ⟨a * b, by dsimp [k]; ring⟩)
      (third_factor_case a b c ha hb hc hac hbc)
  · -- 1 isolates a, 2 isolates c (third is b)
    exfalso
    have S₁ := mk_split a c b x₁ y₁ ea₁ (by dsimp [k]; ring) hbc.symm hexc₁ hea₁
      hda₁ (by rw [hc1_a] at hdc₁; exact hdc₁) (by rw [hb1_a] at hdb₁; exact hdb₁)
    have S₂ := mk_split c a b x₂ y₂ ec₂ (by dsimp [k]; ring) hab hexc₂ hec₂
      hdc₂ (by rw [ha2_c] at hda₂; exact hda₂) (by rw [hb2_c] at hdb₂; exact hdb₂)
    exact no_two_distinct_splits_prime_power_third ha2 hc2 hb2 hac hab hbc.symm S₁ S₂
      (cop_neg_eps_y ea₁ y₁ b hea₁ hy1_k ⟨a * c, by dsimp [k]; ring⟩)
      (cop_neg_eps_y ec₂ y₂ b hec₂ hy2_k ⟨a * c, by dsimp [k]; ring⟩)
      (third_factor_case a c b ha hc hb hab hbc.symm)
  · -- 1 isolates b, 2 isolates a (third is c)
    exfalso
    have S₁ := mk_split b a c x₁ y₁ eb₁ (by dsimp [k]; ring) hac hexc₁ heb₁
      hdb₁ (by rw [ha1_b] at hda₁; exact hda₁) (by rw [hc1_b] at hdc₁; exact hdc₁)
    have S₂ := mk_split a b c x₂ y₂ ea₂ (by dsimp [k]; ring) hbc hexc₂ hea₂
      hda₂ (by rw [hb2_a] at hdb₂; exact hdb₂) (by rw [hc2_a] at hdc₂; exact hdc₂)
    exact no_two_distinct_splits_prime_power_third hb2 ha2 hc2 hab.symm hbc hac S₁ S₂
      (cop_neg_eps_y eb₁ y₁ c heb₁ hy1_k ⟨a * b, by dsimp [k]; ring⟩)
      (cop_neg_eps_y ea₂ y₂ c hea₂ hy2_k ⟨a * b, by dsimp [k]; ring⟩)
      (third_factor_case b a c hb ha hc hbc hac)
  · -- Both isolate b
    apply eq_of_proportional_signs
    rcases heb₁ with rfl | rfl <;> rcases heb₂ with rfl | rfl <;> simp_all
  · -- 1 isolates b, 2 isolates c (third is a)
    exfalso
    have S₁ := mk_split b c a x₁ y₁ eb₁ (by dsimp [k]; ring) hac.symm hexc₁ heb₁
      hdb₁ (by rw [hc1_b] at hdc₁; exact hdc₁) (by rw [ha1_b] at hda₁; exact hda₁)
    have S₂ := mk_split c b a x₂ y₂ ec₂ (by dsimp [k]; ring) hab.symm hexc₂ hec₂
      hdc₂ (by rw [hb2_c] at hdb₂; exact hdb₂) (by rw [ha2_c] at hda₂; exact hda₂)
    exact no_two_distinct_splits_prime_power_third hb2 hc2 ha2 hbc hab.symm hac.symm S₁ S₂
      (cop_neg_eps_y eb₁ y₁ a heb₁ hy1_k ⟨b * c, by dsimp [k]; ring⟩)
      (cop_neg_eps_y ec₂ y₂ a hec₂ hy2_k ⟨b * c, by dsimp [k]; ring⟩)
      (third_factor_case b c a hb hc ha hab.symm hac.symm)
  · -- 1 isolates c, 2 isolates a (third is b)
    exfalso
    have S₁ := mk_split c a b x₁ y₁ ec₁ (by dsimp [k]; ring) hab hexc₁ hec₁
      hdc₁ (by rw [ha1_c] at hda₁; exact hda₁) (by rw [hb1_c] at hdb₁; exact hdb₁)
    have S₂ := mk_split a c b x₂ y₂ ea₂ (by dsimp [k]; ring) hbc.symm hexc₂ hea₂
      hda₂ (by rw [hc2_a] at hdc₂; exact hdc₂) (by rw [hb2_a] at hdb₂; exact hdb₂)
    exact no_two_distinct_splits_prime_power_third hc2 ha2 hb2 hac.symm hbc.symm hab S₁ S₂
      (cop_neg_eps_y ec₁ y₁ b hec₁ hy1_k ⟨a * c, by dsimp [k]; ring⟩)
      (cop_neg_eps_y ea₂ y₂ b hea₂ hy2_k ⟨a * c, by dsimp [k]; ring⟩)
      (third_factor_case c a b hc ha hb hbc.symm hab)
  · -- 1 isolates c, 2 isolates b (third is a)
    exfalso
    have S₁ := mk_split c b a x₁ y₁ ec₁ (by dsimp [k]; ring) hab.symm hexc₁ hec₁
      hdc₁ (by rw [hb1_c] at hdb₁; exact hdb₁) (by rw [ha1_c] at hda₁; exact hda₁)
    have S₂ := mk_split b c a x₂ y₂ eb₂ (by dsimp [k]; ring) hac.symm hexc₂ heb₂
      hdb₂ (by rw [hc2_b] at hdc₂; exact hdc₂) (by rw [ha2_b] at hda₂; exact hda₂)
    exact no_two_distinct_splits_prime_power_third hc2 hb2 ha2 hbc.symm hac.symm hab.symm S₁ S₂
      (cop_neg_eps_y ec₁ y₁ a hec₁ hy1_k ⟨b * c, by dsimp [k]; ring⟩)
      (cop_neg_eps_y eb₂ y₂ a heb₂ hy2_k ⟨b * c, by dsimp [k]; ring⟩)
      (third_factor_case c b a hc hb ha hac.symm hab.symm)
  · -- Both isolate c
    apply eq_of_proportional_signs
    rcases hec₁ with rfl | rfl <;> rcases hec₂ with rfl | rfl <;> simp_all

/-- **Primitive Unicity for All Even Three-Prime-Power Parameters `k = 2^a * p^m * q^n`**:
For any distinct odd primes `p ≠ q` and any exponents `a ≥ 1, m ≥ 1, n ≥ 1`, Dujella's Pellian
equation at `k = 2^a * p^m * q^n` admits at most one coprime exceptional solution `(x, y)`
(`IsCoprime x y`, `0 < y < k - 1`). -/
theorem primitive_dujella_unicity_even_three_primes {p q a m n : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hp_odd : p ≠ 2) (hq_odd : q ≠ 2) (hpq : p ≠ q)
    (ha : 1 ≤ a) (hm : 1 ≤ m) (hn : 1 ≤ n)
    {x₁ y₁ x₂ y₂ : ℤ}
    (hexc₁ : IsExceptionalDujellaSolution ((2 : ℤ) ^ a * (p : ℤ) ^ m * (q : ℤ) ^ n) x₁ y₁)
    (hcop₁ : IsCoprime x₁ y₁)
    (hexc₂ : IsExceptionalDujellaSolution ((2 : ℤ) ^ a * (p : ℤ) ^ m * (q : ℤ) ^ n) x₂ y₂)
    (hcop₂ : IsCoprime x₂ y₂) :
    x₁ = x₂ ∧ y₁ = y₂ :=
  primitive_dujella_unicity_three_prime_powers
    ⟨2, a, Nat.prime_two, ha, rfl⟩
    ⟨p, m, hp, hm, rfl⟩
    ⟨q, n, hq, hn, rfl⟩
    (isCoprime_pow_of_distinct_natPrime Nat.prime_two hp (Ne.symm hp_odd) a m)
    (isCoprime_pow_of_distinct_natPrime Nat.prime_two hq (Ne.symm hq_odd) a n)
    (isCoprime_pow_of_distinct_natPrime hp hq hpq m n)
    hexc₁ hcop₁ hexc₂ hcop₂

/-- **Primitive Unicity for All Odd Three-Prime-Power Parameters `k = p^m * q^n * r^l`**:
For any pairwise distinct odd primes `p, q, r` and any exponents `m, n, l ≥ 1`, Dujella's Pellian
equation at `k = p^m * q^n * r^l` admits at most one coprime exceptional solution `(x, y)`. -/
theorem primitive_dujella_unicity_odd_three_primes {p q r m n l : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hr : Nat.Prime r)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hl : 1 ≤ l)
    {x₁ y₁ x₂ y₂ : ℤ}
    (hexc₁ : IsExceptionalDujellaSolution ((p : ℤ) ^ m * (q : ℤ) ^ n * (r : ℤ) ^ l) x₁ y₁)
    (hcop₁ : IsCoprime x₁ y₁)
    (hexc₂ : IsExceptionalDujellaSolution ((p : ℤ) ^ m * (q : ℤ) ^ n * (r : ℤ) ^ l) x₂ y₂)
    (hcop₂ : IsCoprime x₂ y₂) :
    x₁ = x₂ ∧ y₁ = y₂ :=
  primitive_dujella_unicity_three_prime_powers
    ⟨p, m, hp, hm, rfl⟩
    ⟨q, n, hq, hn, rfl⟩
    ⟨r, l, hr, hl, rfl⟩
    (isCoprime_pow_of_distinct_natPrime hp hq hpq m n)
    (isCoprime_pow_of_distinct_natPrime hp hr hpr m l)
    (isCoprime_pow_of_distinct_natPrime hq hr hqr n l)
    hexc₁ hcop₁ hexc₂ hcop₂

end TruthMines.DujellaPellianUnicity
