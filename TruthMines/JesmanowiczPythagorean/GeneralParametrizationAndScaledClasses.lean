import TruthMines.JesmanowiczPythagorean.LuInfiniteFamilyAndTeraiObstruction
import Mathlib.Data.Int.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# General Euclid Parametrization `(u^2 - v^2, 2 u v, u^2 + v^2)` and Scaled Jeśmanowicz Classes (`n > 1`)

This module extends Stage 1 (`ParityHypotenuseAndScaledReduction` and
`LuInfiniteFamilyAndTeraiObstruction`) along three directions:

1. **Full Euclid Parametrization and Residue Constraints (`euclid_primitive_parametrization`,
   `primitive_of_euclid_params`, `euclid_param_congruence_constraints`)**:
   - Proves the exact bijection between normalized primitive Pythagorean triples `(a, b, c)`
     (`Even b`) and Euclid parameters `(u, v)` with `1 ≤ v < u`, `Nat.Coprime u v`, and
     `¬ (2 ∣ u + v)`, via `a = u^2 - v^2`, `b = 2 u v`, `c = u^2 + v^2`.
   - Proves parity-splitting `mod 4` rules (`2 ∣ u ∧ Odd v ⟹ a % 4 = 3 ∧ Even x`) and prime
     divisor congruence constraints modulo any `p ∣ u` (`(-1)^x v^{2x} ≡ v^{2z} (mod p)`).

2. **General Scaled-Equation Structure Theorems (`n ≥ 1`)**:
   - `scaled_z_ge_two`: `2 ≤ z` for every `(a n)^x + (b n)^y = (c n)^z`.
   - `scaled_max_le_z_iff`: if `x ≤ z` and `y ≤ z` then `(x, y, z) = (2, 2, 2)` unconditionally
     for every Pythagorean triple and every `n ≥ 1`.
   - `scaled_two_of_three_eq_two`: any two of `x, y, z` equaling `2` forces the third to equal `2`.
   - `scaled_prime_not_dvd_abc_cases` and `scaled_even_scale_x_le_y`: `p`-adic valuation forcing
     from any prime `p ∣ n` not dividing `a * b * c` (restricting any non-`(2, 2, 2)` solution to
     `x = z < y` or `y = z < x` with `3 ≤ z`), and `2 ∣ n ∧ x ≤ y ⟹ x = z` (hence `x = y ⟹ (2,2,2)`).

3. **Unconditional Scaled Settlements (`n > 1`)**:
   - `jesmanowicz_sierpinski_scaled_coprime_prime`: proves `(3 n)^x + (4 n)^y = (5 n)^z ↔ (x,y,z) = (2,2,2)`
     for **every** `n ≥ 1` (even or odd) possessing a prime factor `p ∣ n` with `p ∉ {2, 3, 5}`
     (e.g. any `n > 1` coprime to `30`, or any even/3-divisible/5-divisible multiple thereof), via
     `2`-adic and `3`-adic valuation upper bounds on `5^{2u} - 3^{2u}` and `25^w - 16^w`.
   - `jesmanowicz_lu_family_scaled_constraints`: for Lu's infinite family
     `(4^k - 1, 2^{k+1}, 4^k + 1)` (`k ≥ 1`) with any `n ≥ 1` having a prime factor `p ∣ n` not
     dividing `(4^k - 1) * 2 * (4^k + 1)`, unconditionally rules out `x = z < y` and restricts
     `y = z < x` to `Even y` with `4 ≤ y < x`.
-/

set_option autoImplicit false

namespace TruthMines.JesmanowiczPythagorean

/-! ## Section 1: Elementary Difference-of-Squares & Euclid Parametrization `(u^2 - v^2, 2 u v, u^2 + v^2)` -/

private theorem nat_sq_sub_sq {u v : ℕ} (hle : v ≤ u) :
    u ^ 2 - v ^ 2 = (u + v) * (u - v) := by
  have huv : v + (u - v) = u := Nat.add_sub_of_le hle
  have h1 : (u + v) * (u - v) + v ^ 2 = u ^ 2 := by
    calc (u + v) * (u - v) + v ^ 2
        = (v + (u - v) + v) * (u - v) + v ^ 2 := by rw [huv]
      _ = (v + (u - v)) ^ 2 := by ring
      _ = u ^ 2 := by rw [huv]
  omega

private theorem pythagorean_legs_ge_two {a b c : ℕ} (h : PythagoreanTripleNat a b c) :
    2 ≤ a ∧ 2 ≤ b ∧ 2 ≤ c := by
  rcases h with ⟨ha1, hb1, hc1, hsq⟩
  have hbc : b < c := by
    by_contra hge
    have hle : c ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have ha2 : 1 ≤ a ^ 2 := Nat.one_le_pow 2 a ha1
    omega
  have hac : a < c := by
    by_contra hge
    have hle : c ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hb2 : 1 ≤ b ^ 2 := Nat.one_le_pow 2 b hb1
    omega
  have ha2 : 2 ≤ a := by
    by_contra hlt
    have ha_eq : a = 1 := by omega
    have hbc1 : b + 1 ≤ c := by omega
    have hsq_le : (b + 1) ^ 2 ≤ c ^ 2 := Nat.pow_le_pow_left hbc1 2
    have hexp : (b + 1) ^ 2 = b ^ 2 + 2 * b + 1 := by ring
    subst ha_eq
    omega
  have hb2 : 2 ≤ b := by
    by_contra hlt
    have hb_eq : b = 1 := by omega
    have hac1 : a + 1 ≤ c := by omega
    have hsq_le : (a + 1) ^ 2 ≤ c ^ 2 := Nat.pow_le_pow_left hac1 2
    have hexp : (a + 1) ^ 2 = a ^ 2 + 2 * a + 1 := by ring
    subst hb_eq
    omega
  exact ⟨ha2, hb2, by omega⟩

private theorem sq_factor_of_coprime_mul :
    ∀ s t k : ℕ, s * t = k ^ 2 → Nat.Coprime s t → ∃ u : ℕ, s = u ^ 2 := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro t k hmul hcop
    by_cases hs0 : s = 0
    · exact ⟨0, by simp [hs0]⟩
    by_cases hs1 : s = 1
    · exact ⟨1, by simp [hs1]⟩
    obtain ⟨p, hp_prime, hps⟩ : ∃ p : ℕ, Nat.Prime p ∧ p ∣ s :=
      ⟨s.minFac, Nat.minFac_prime hs1, Nat.minFac_dvd s⟩
    have hpk2 : p ∣ k ^ 2 := dvd_trans hps ⟨t, hmul.symm⟩
    have hpk : p ∣ k := hp_prime.dvd_of_dvd_pow hpk2
    rcases hpk with ⟨k', rfl⟩
    have hp_not_t : ¬ (p ∣ t) := by
      intro hpt
      have hpg : p ∣ Nat.gcd s t := Nat.dvd_gcd hps hpt
      rw [hcop] at hpg
      exact hp_prime.not_dvd_one hpg
    have hcop_p2_t : Nat.Coprime (p ^ 2) t :=
      (hp_prime.coprime_iff_not_dvd.2 hp_not_t).pow_left 2
    have hp2_st : p ^ 2 ∣ s * t := by
      refine ⟨k' ^ 2, ?_⟩
      rw [hmul]
      ring
    have hp2_s : p ^ 2 ∣ s := hcop_p2_t.dvd_of_dvd_mul_right hp2_st
    rcases hp2_s with ⟨s', rfl⟩
    have hp_two : 2 ≤ p := hp_prime.two_le
    have hp2_gt1 : 1 < p ^ 2 :=
      lt_of_lt_of_le (by decide : 1 < 2 ^ 2) (Nat.pow_le_pow_left hp_two 2)
    have hs'_pos : 0 < s' := by
      by_contra h0
      have hs'0 : s' = 0 := by omega
      subst hs'0
      simp at hs0
    have hs'_lt : s' < p ^ 2 * s' := lt_mul_of_one_lt_left hs'_pos hp2_gt1
    have hmul' : s' * t = k' ^ 2 := by
      have hp2_pos : 0 < p ^ 2 := pow_pos hp_prime.pos 2
      have h1 : p ^ 2 * (s' * t) = p ^ 2 * k' ^ 2 := by
        calc p ^ 2 * (s' * t) = p ^ 2 * s' * t := by ring
          _ = (p * k') ^ 2 := hmul
          _ = p ^ 2 * k' ^ 2 := by ring
      exact Nat.mul_left_cancel hp2_pos h1
    have hcop' : Nat.Coprime s' t := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      let g := Nat.gcd s' t
      have hg1 : g ≠ 1 := hne
      have hg_dvd_s' : g ∣ s' := Nat.gcd_dvd_left s' t
      have hg_dvd_t : g ∣ t := Nat.gcd_dvd_right s' t
      have hg_dvd_s : g ∣ p ^ 2 * s' := dvd_mul_of_dvd_right hg_dvd_s' (p ^ 2)
      have hg_dvd_gcd : g ∣ Nat.gcd (p ^ 2 * s') t := Nat.dvd_gcd hg_dvd_s hg_dvd_t
      rw [hcop] at hg_dvd_gcd
      have := Nat.le_of_dvd (by decide) hg_dvd_gcd
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left t hs'_pos
      omega
    obtain ⟨u', hu'⟩ := ih s' hs'_lt t k' hmul' hcop'
    refine ⟨p * u', ?_⟩
    rw [hu']
    ring

/-- Every normalized primitive Pythagorean triple `(a, b, c)` (`Even b`) admits Euclid
parameters `1 ≤ v < u` with `Nat.Coprime u v` and `¬ (2 ∣ u + v)` such that
`a = u^2 - v^2`, `b = 2 * u * v`, and `c = u^2 + v^2`. -/
theorem euclid_primitive_parametrization {a b c : ℕ}
    (hprim : PrimitivePythagoreanTripleNat a b c) :
    ∃ u v : ℕ, 1 ≤ v ∧ v < u ∧ Nat.Coprime u v ∧ ¬ (2 ∣ u + v) ∧
      a = u ^ 2 - v ^ 2 ∧ b = 2 * u * v ∧ c = u ^ 2 + v ^ 2 := by
  rcases primitive_pythagorean_mod_four_and_leg_parity hprim with
    ⟨ha_odd, h4b, hc_odd, hcac, _, _, _, _, _, _⟩
  rcases hprim with ⟨⟨_, hb1, _, hsq⟩, _, _⟩
  have hlt_ac : a < c := by
    by_contra hge
    have hle : c ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hb2 : 1 ≤ b ^ 2 := Nat.one_le_pow 2 b hb1
    omega
  have hc_sub_a_even : Even (c - a) := by
    rcases hc_odd with ⟨kc, rfl⟩
    rcases ha_odd with ⟨ka, rfl⟩
    refine ⟨kc - ka, by omega⟩
  have hc_add_a_even : Even (c + a) := by
    rcases hc_odd with ⟨kc, rfl⟩
    rcases ha_odd with ⟨ka, rfl⟩
    refine ⟨kc + ka + 1, by omega⟩
  rcases hc_sub_a_even with ⟨t, ht⟩
  rcases hc_add_a_even with ⟨s, hs⟩
  have ha_st : a = s - t := by omega
  have hc_st : c = s + t := by omega
  have hts : t < s := by omega
  have ht_pos : 1 ≤ t := by omega
  have hb_even : 2 ∣ b := dvd_trans (by decide : 2 ∣ 4) h4b
  rcases hb_even with ⟨k, rfl⟩
  have hst_k2 : s * t = k ^ 2 := by
    have has : a + t = s := by omega
    have hac_t : a + 2 * t = c := by omega
    have h1 : a ^ 2 + 4 * (s * t) = c ^ 2 := by
      rw [← hac_t, ← has]; ring
    have h2 : a ^ 2 + 4 * k ^ 2 = c ^ 2 := by
      calc a ^ 2 + 4 * k ^ 2 = a ^ 2 + (2 * k) ^ 2 := by ring
        _ = c ^ 2 := hsq
    omega
  have hcop_st : Nat.Coprime s t := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    let g := Nat.gcd s t
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left t (by omega)
    have hgs : g ∣ s := Nat.gcd_dvd_left s t
    have hgt : g ∣ t := Nat.gcd_dvd_right s t
    have hgc : g ∣ c := by rw [hc_st]; exact dvd_add hgs hgt
    have hga : g ∣ a := by rw [ha_st]; exact Nat.dvd_sub hgs hgt
    have hgg : g ∣ Nat.gcd a c := Nat.dvd_gcd hga hgc
    rw [hcac] at hgg
    have := Nat.le_of_dvd (by decide) hgg
    omega
  obtain ⟨u, hu⟩ := sq_factor_of_coprime_mul s t k hst_k2 hcop_st
  obtain ⟨v, hv⟩ := sq_factor_of_coprime_mul t s k (by rw [mul_comm]; exact hst_k2) hcop_st.symm
  have hv_pos : 1 ≤ v := by
    by_contra h0
    have hv0 : v = 0 := by omega
    subst hv0
    simp at hv
    omega
  have hvu : v < u := by
    by_contra hge
    have hle : u ^ 2 ≤ v ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hcop_uv : Nat.Coprime u v := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    let g := Nat.gcd u v
    have hgu : g ∣ u := Nat.gcd_dvd_left u v
    have hgv : g ∣ v := Nat.gcd_dvd_right u v
    have hgs : g ∣ s := by rw [hu, pow_two]; exact dvd_mul_of_dvd_left hgu u
    have hgt : g ∣ t := by rw [hv, pow_two]; exact dvd_mul_of_dvd_left hgv v
    have hgg : g ∣ Nat.gcd s t := Nat.dvd_gcd hgs hgt
    rw [hcop_st] at hgg
    have := Nat.le_of_dvd (by decide) hgg
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left v (by omega)
    omega
  have ha_uv : a = u ^ 2 - v ^ 2 := by rw [ha_st, hu, hv]
  have hc_uv : c = u ^ 2 + v ^ 2 := by rw [hc_st, hu, hv]
  have hb_uv : 2 * k = 2 * u * v := by
    have hk2 : k ^ 2 = (u * v) ^ 2 := by
      calc k ^ 2 = s * t := hst_k2.symm
        _ = u ^ 2 * v ^ 2 := by rw [hu, hv]
        _ = (u * v) ^ 2 := by ring
    have hkuv : k = u * v := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0); omega
      · have := Nat.pow_lt_pow_left hgt (by decide : 2 ≠ 0); omega
    rw [hkuv]
    ring
  have hnot2 : ¬ (2 ∣ u + v) := by
    intro h2uv
    have ha_even : 2 ∣ a := by
      rw [ha_uv, nat_sq_sub_sq (Nat.le_of_lt hvu)]
      exact dvd_mul_of_dvd_left h2uv _
    rcases ha_odd with ⟨ka, hka⟩
    rcases ha_even with ⟨m, hm⟩
    omega
  exact ⟨u, v, hv_pos, hvu, hcop_uv, hnot2, ha_uv, hb_uv, hc_uv⟩

/-- Converse Euclid parametrization: any `1 ≤ v < u` with `Nat.Coprime u v` and `¬ (2 ∣ u + v)`
produces a normalized primitive Pythagorean triple `(u^2 - v^2, 2 u v, u^2 + v^2)`. -/
theorem primitive_of_euclid_params {u v : ℕ}
    (hv1 : 1 ≤ v) (hvu : v < u) (hcop : Nat.Coprime u v) (hpar : ¬ (2 ∣ u + v)) :
    PrimitivePythagoreanTripleNat (u ^ 2 - v ^ 2) (2 * u * v) (u ^ 2 + v ^ 2) := by
  have hv2_lt : v ^ 2 < u ^ 2 := Nat.pow_lt_pow_left hvu (by decide : 2 ≠ 0)
  have ha1 : 1 ≤ u ^ 2 - v ^ 2 := by omega
  have hb1 : 1 ≤ 2 * u * v := by nlinarith only [hv1, hvu]
  have hc1 : 1 ≤ u ^ 2 + v ^ 2 := by
    have : 1 ≤ v ^ 2 := Nat.one_le_pow 2 v hv1
    omega
  have hsq : (u ^ 2 - v ^ 2) ^ 2 + (2 * u * v) ^ 2 = (u ^ 2 + v ^ 2) ^ 2 := by
    let d := u - v
    have hu_eq : u = v + d := by omega
    have hsub_eq : u ^ 2 - v ^ 2 = 2 * v * d + d ^ 2 := by
      have hexp : u ^ 2 = v ^ 2 + (2 * v * d + d ^ 2) := by rw [hu_eq]; ring
      omega
    rw [hsub_eq, hu_eq]
    ring
  have hbeven : Even (2 * u * v) := ⟨u * v, by ring⟩
  have ha_odd : ¬ (2 ∣ u ^ 2 - v ^ 2) := by
    intro h2a
    rw [nat_sq_sub_sq (Nat.le_of_lt hvu)] at h2a
    rcases Nat.prime_two.dvd_mul.1 h2a with h2add | h2sub
    · exact hpar h2add
    · exact hpar (by
        rcases h2sub with ⟨m, hm⟩
        exact ⟨m + v, by omega⟩)
  have hcop_ab : Nat.Coprime (u ^ 2 - v ^ 2) (2 * u * v) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    let p := (Nat.gcd (u ^ 2 - v ^ 2) (2 * u * v)).minFac
    have hp : Nat.Prime p := Nat.minFac_prime hne
    have hpdvd : p ∣ Nat.gcd (u ^ 2 - v ^ 2) (2 * u * v) := Nat.minFac_dvd _
    have hpa : p ∣ u ^ 2 - v ^ 2 := dvd_trans hpdvd (Nat.gcd_dvd_left _ _)
    have hpb : p ∣ 2 * u * v := dvd_trans hpdvd (Nat.gcd_dvd_right _ _)
    have hp_ne2 : p ≠ 2 := by
      intro hp2
      rw [hp2] at hpa
      exact ha_odd hpa
    have hpb' : p ∣ u * v := by
      have h2uv : p ∣ 2 * (u * v) := by simpa [mul_assoc] using hpb
      refine (hp.dvd_mul.1 h2uv).resolve_left ?_
      intro hp2
      rcases (Nat.dvd_prime Nat.prime_two).1 hp2 with h1 | h2
      · exact hp.ne_one h1
      · exact hp_ne2 h2
    rcases hp.dvd_mul.1 hpb' with hpu | hpv
    · have hpu2 : p ∣ u ^ 2 := by rw [pow_two]; exact dvd_mul_of_dvd_left hpu u
      have hpv2 : p ∣ v ^ 2 := by
        have hv2_eq : v ^ 2 = u ^ 2 - (u ^ 2 - v ^ 2) := by omega
        rw [hv2_eq]
        exact Nat.dvd_sub hpu2 hpa
      have hpv' : p ∣ v := hp.dvd_of_dvd_pow hpv2
      have hpg : p ∣ Nat.gcd u v := Nat.dvd_gcd hpu hpv'
      rw [hcop] at hpg
      exact hp.not_dvd_one hpg
    · have hpv2 : p ∣ v ^ 2 := by rw [pow_two]; exact dvd_mul_of_dvd_left hpv v
      have hpu2 : p ∣ u ^ 2 := by
        have hu2_eq : u ^ 2 = (u ^ 2 - v ^ 2) + v ^ 2 := by omega
        rw [hu2_eq]
        exact dvd_add hpa hpv2
      have hpu' : p ∣ u := hp.dvd_of_dvd_pow hpu2
      have hpg : p ∣ Nat.gcd u v := Nat.dvd_gcd hpu' hpv
      rw [hcop] at hpg
      exact hp.not_dvd_one hpg
  exact ⟨⟨ha1, hb1, hc1, hsq⟩, hcop_ab, hbeven⟩

/-- Congruence constraints in `ZMod p` and `mod 4` on Euclid-parametrized triples
`(u^2 - v^2, 2 u v, u^2 + v^2)`. -/
theorem euclid_param_congruence_constraints {u v x y z : ℕ}
    (hv1 : 1 ≤ v) (hvu : v < u) (hcop : Nat.Coprime u v) (hpar : ¬ (2 ∣ u + v))
    (hy1 : 1 ≤ y)
    (hEq : (u ^ 2 - v ^ 2) ^ x + (2 * u * v) ^ y = (u ^ 2 + v ^ 2) ^ z) :
    ((2 ∣ u ∧ Odd v) → (u ^ 2 - v ^ 2) % 4 = 3 ∧ Even x) ∧
    ((Odd u ∧ 2 ∣ v) → (u ^ 2 - v ^ 2) % 4 = 1) ∧
    (∀ p : ℕ, Nat.Prime p → p ∣ u →
      (-1 : ZMod p) ^ x * (v : ZMod p) ^ (2 * x) = (v : ZMod p) ^ (2 * z)) := by
  have hprim := primitive_of_euclid_params hv1 hvu hcop hpar
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨⟨ku, rfl⟩, ⟨kv, rfl⟩⟩
    have ha4 : ((2 * ku) ^ 2 - (2 * kv + 1) ^ 2) % 4 = 3 := by
      have hle : (2 * kv + 1) ^ 2 ≤ (2 * ku) ^ 2 := Nat.pow_le_pow_left (Nat.le_of_lt hvu) 2
      have h1 : (2 * ku) ^ 2 = 4 * ku ^ 2 := by ring
      have h2 : (2 * kv + 1) ^ 2 = 4 * (kv ^ 2 + kv) + 1 := by ring
      omega
    have hleg := (primitive_pythagorean_mod_four_and_leg_parity hprim).2.2.2.2.2.2.2.2.2 x y z hy1 hEq
    exact ⟨ha4, hleg.2 ha4⟩
  · rintro ⟨⟨ku, rfl⟩, ⟨kv, rfl⟩⟩
    have hle : (2 * kv) ^ 2 ≤ (2 * ku + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_of_lt hvu) 2
    have h1 : (2 * ku + 1) ^ 2 = 4 * (ku ^ 2 + ku) + 1 := by ring
    have h2 : (2 * kv) ^ 2 = 4 * kv ^ 2 := by ring
    omega
  · intro p _ hpu
    have hle : v ^ 2 ≤ u ^ 2 := Nat.pow_le_pow_left (Nat.le_of_lt hvu) 2
    have hu0 : (u : ZMod p) = 0 := by
      rcases hpu with ⟨q, rfl⟩
      push_cast
      simp
    have ha_z : ((u ^ 2 - v ^ 2 : ℕ) : ZMod p) = -(v : ZMod p) ^ 2 := by
      rw [Nat.cast_sub hle]
      push_cast
      rw [hu0]
      ring
    have hb_z : ((2 * u * v : ℕ) : ZMod p) = 0 := by
      push_cast
      rw [hu0]
      ring
    have hc_z : ((u ^ 2 + v ^ 2 : ℕ) : ZMod p) = (v : ZMod p) ^ 2 := by
      push_cast
      rw [hu0]
      ring
    have hcast := congr_arg (Nat.cast : ℕ → ZMod p) hEq
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow,
      ha_z, hb_z, hc_z, zero_pow (by omega), add_zero] at hcast
    have hpow1 : (-(v : ZMod p) ^ 2) ^ x = (-1 : ZMod p) ^ x * (v : ZMod p) ^ (2 * x) := by
      rw [show -(v : ZMod p) ^ 2 = (-1 : ZMod p) * (v : ZMod p) ^ 2 by ring, mul_pow, ← pow_mul]
    have hpow2 : ((v : ZMod p) ^ 2) ^ z = (v : ZMod p) ^ (2 * z) := by rw [← pow_mul]
    rw [hpow1, hpow2] at hcast
    exact hcast

/-! ## Section 2: General Scaled-Equation Structure Theorems (`n ≥ 1`) -/

/-- Every solution `(a * n)^x + (b * n)^y = (c * n)^z` (`n, x, y, z ≥ 1`) of a Pythagorean
triple satisfies `2 ≤ z`. -/
theorem scaled_z_ge_two {a b c n x y z : ℕ}
    (hpyth : PythagoreanTripleNat a b c)
    (hn1 : 1 ≤ n) (hx1 : 1 ≤ x) (hy1 : 1 ≤ y) (hz1 : 1 ≤ z)
    (hEq : (a * n) ^ x + (b * n) ^ y = (c * n) ^ z) :
    2 ≤ z := by
  by_contra hz_lt
  have hz_eq1 : z = 1 := by omega
  subst hz_eq1
  rcases hpyth with ⟨ha1, hb1, hc1, hsq⟩
  have htri : c < a + b := by nlinarith only [ha1, hb1, hc1, hsq]
  have hax : a * n ≤ (a * n) ^ x := Nat.le_self_pow (by omega) (a * n)
  have hby : b * n ≤ (b * n) ^ y := Nat.le_self_pow (by omega) (b * n)
  have hsum : a * n + b * n ≤ c * n := by
    calc a * n + b * n ≤ (a * n) ^ x + (b * n) ^ y := by omega
      _ = (c * n) ^ 1 := hEq
      _ = c * n := pow_one _
  nlinarith only [htri, hn1, hsum]

/-- **Max-Exponent Domination Theorem (All Pythagorean Triples, All Scales `n ≥ 1`)**:
If `(a * n)^x + (b * n)^y = (c * n)^z` with `x ≤ z` and `y ≤ z`, then `(x, y, z) = (2, 2, 2)`. -/
theorem scaled_max_le_z_iff {a b c n x y z : ℕ}
    (hpyth : PythagoreanTripleNat a b c)
    (hn1 : 1 ≤ n) (hx1 : 1 ≤ x) (hy1 : 1 ≤ y) (hz1 : 1 ≤ z)
    (hxz : x ≤ z) (hyz : y ≤ z)
    (hEq : (a * n) ^ x + (b * n) ^ y = (c * n) ^ z) :
    x = 2 ∧ y = 2 ∧ z = 2 := by
  rcases pythagorean_legs_ge_two hpyth with ⟨ha_ge2, hb_ge2, hc_ge2⟩
  rcases hpyth with ⟨ha1, hb1, hc1, hsq⟩
  have han2 : 2 ≤ a * n := by nlinarith only [ha_ge2, hn1]
  have hbn2 : 2 ≤ b * n := by nlinarith only [hb_ge2, hn1]
  have hz2 : 2 ≤ z := scaled_z_ge_two ⟨ha1, hb1, hc1, hsq⟩ hn1 hx1 hy1 hz1 hEq
  by_cases hz_eq2 : z = 2
  · subst hz_eq2
    have h2 : (a * n) ^ x + (b * n) ^ y = (a * n) ^ 2 + (b * n) ^ 2 := by
      calc (a * n) ^ x + (b * n) ^ y = (c * n) ^ 2 := hEq
        _ = (a ^ 2 + b ^ 2) * n ^ 2 := by rw [mul_pow, ← hsq]
        _ = (a * n) ^ 2 + (b * n) ^ 2 := by ring
    have hx_eq2 : x = 2 := by
      by_contra hx2
      have hx_eq1 : x = 1 := by omega
      have hax_lt : (a * n) ^ x < (a * n) ^ 2 := by
        rw [hx_eq1, pow_one]
        nlinarith only [han2]
      have hby_le : (b * n) ^ y ≤ (b * n) ^ 2 := Nat.pow_le_pow_right (by omega) hyz
      omega
    have hy_eq2 : y = 2 := by
      by_contra hy2
      have hy_eq1 : y = 1 := by omega
      have hby_lt : (b * n) ^ y < (b * n) ^ 2 := by
        rw [hy_eq1, pow_one]
        nlinarith only [hbn2]
      rw [hx_eq2] at h2
      omega
    exact ⟨hx_eq2, hy_eq2, rfl⟩
  · exfalso
    have hz3 : 3 ≤ z := by omega
    have hax_le : (a * n) ^ x ≤ (a * n) ^ z := Nat.pow_le_pow_right (by omega) hxz
    have hby_le : (b * n) ^ y ≤ (b * n) ^ z := Nat.pow_le_pow_right (by omega) hyz
    have hle_nz : (c * n) ^ z ≤ (a ^ z + b ^ z) * n ^ z := by
      calc (c * n) ^ z = (a * n) ^ x + (b * n) ^ y := hEq.symm
        _ ≤ (a * n) ^ z + (b * n) ^ z := by omega
        _ = (a ^ z + b ^ z) * n ^ z := by rw [mul_pow, mul_pow]; ring
    have hnz_pos : 0 < n ^ z := pow_pos hn1 z
    have hle_c : c ^ z ≤ a ^ z + b ^ z := by
      rw [mul_pow] at hle_nz
      exact Nat.le_of_mul_le_mul_right hle_nz hnz_pos
    have hac : a < c := by
      by_contra hge
      have hle : c ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have hb2_pos : 1 ≤ b ^ 2 := Nat.one_le_pow 2 b hb1
      omega
    have hbc : b < c := by
      by_contra hge
      have hle : c ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have ha2_pos : 1 ≤ a ^ 2 := Nat.one_le_pow 2 a ha1
      omega
    have ha_lt : a ^ z * c ^ 2 < a ^ 2 * c ^ z := by
      have h1 : a ^ (z - 2) < c ^ (z - 2) := Nat.pow_lt_pow_left hac (by omega)
      have hac_pos : 0 < a ^ 2 * c ^ 2 := Nat.mul_pos (pow_pos ha1 2) (pow_pos hc1 2)
      calc a ^ z * c ^ 2 = a ^ 2 * a ^ (z - 2) * c ^ 2 := by
            rw [← pow_add, show 2 + (z - 2) = z by omega]
        _ = a ^ 2 * c ^ 2 * a ^ (z - 2) := by ring
        _ < a ^ 2 * c ^ 2 * c ^ (z - 2) := Nat.mul_lt_mul_of_pos_left h1 hac_pos
        _ = a ^ 2 * (c ^ 2 * c ^ (z - 2)) := by ring
        _ = a ^ 2 * c ^ z := by rw [← pow_add, show 2 + (z - 2) = z by omega]
    have hb_lt : b ^ z * c ^ 2 < b ^ 2 * c ^ z := by
      have h1 : b ^ (z - 2) < c ^ (z - 2) := Nat.pow_lt_pow_left hbc (by omega)
      have hbc_pos : 0 < b ^ 2 * c ^ 2 := Nat.mul_pos (pow_pos hb1 2) (pow_pos hc1 2)
      calc b ^ z * c ^ 2 = b ^ 2 * b ^ (z - 2) * c ^ 2 := by
            rw [← pow_add, show 2 + (z - 2) = z by omega]
        _ = b ^ 2 * c ^ 2 * b ^ (z - 2) := by ring
        _ < b ^ 2 * c ^ 2 * c ^ (z - 2) := Nat.mul_lt_mul_of_pos_left h1 hbc_pos
        _ = b ^ 2 * (c ^ 2 * c ^ (z - 2)) := by ring
        _ = b ^ 2 * c ^ z := by rw [← pow_add, show 2 + (z - 2) = z by omega]
    have hsum_lt : (a ^ z + b ^ z) * c ^ 2 < c ^ z * c ^ 2 := by
      calc (a ^ z + b ^ z) * c ^ 2 = a ^ z * c ^ 2 + b ^ z * c ^ 2 := by ring
        _ < a ^ 2 * c ^ z + b ^ 2 * c ^ z := by omega
        _ = (a ^ 2 + b ^ 2) * c ^ z := by ring
        _ = c ^ 2 * c ^ z := by rw [hsq]
        _ = c ^ z * c ^ 2 := by ring
    have hstrict : a ^ z + b ^ z < c ^ z := Nat.lt_of_mul_lt_mul_right hsum_lt
    have _ := hc_ge2
    omega

/-- Any two exponents among `(x, y, z)` equaling `2` forces the third to equal `2`
for every Pythagorean triple `(a, b, c)` and every scale `n ≥ 1`. -/
theorem scaled_two_of_three_eq_two {a b c n x y z : ℕ}
    (hpyth : PythagoreanTripleNat a b c)
    (hn1 : 1 ≤ n) (hx1 : 1 ≤ x) (hy1 : 1 ≤ y) (hz1 : 1 ≤ z)
    (hEq : (a * n) ^ x + (b * n) ^ y = (c * n) ^ z) :
    (x = 2 ∧ y = 2 → z = 2) ∧
    (x = 2 ∧ z = 2 → y = 2) ∧
    (y = 2 ∧ z = 2 → x = 2) := by
  rcases pythagorean_legs_ge_two hpyth with ⟨ha_ge2, hb_ge2, hc_ge2⟩
  rcases hpyth with ⟨_, _, _, hsq⟩
  have _ := hx1; have _ := hy1; have _ := hz1
  have h2sq : (a * n) ^ 2 + (b * n) ^ 2 = (c * n) ^ 2 := by
    calc (a * n) ^ 2 + (b * n) ^ 2 = (a ^ 2 + b ^ 2) * n ^ 2 := by ring
      _ = (c * n) ^ 2 := by rw [hsq, mul_pow]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨rfl, rfl⟩
    have hpow : (c * n) ^ z = (c * n) ^ 2 := by omega
    have hcn : 2 ≤ c * n := by nlinarith only [hc_ge2, hn1]
    by_contra hz2
    rcases lt_or_gt_of_ne hz2 with hlt | hgt
    · have := Nat.pow_lt_pow_right (by omega : 1 < c * n) hlt; omega
    · have := Nat.pow_lt_pow_right (by omega : 1 < c * n) hgt; omega
  · rintro ⟨rfl, rfl⟩
    have hpow : (b * n) ^ y = (b * n) ^ 2 := by omega
    have hbn : 2 ≤ b * n := by nlinarith only [hb_ge2, hn1]
    by_contra hy2
    rcases lt_or_gt_of_ne hy2 with hlt | hgt
    · have := Nat.pow_lt_pow_right (by omega : 1 < b * n) hlt; omega
    · have := Nat.pow_lt_pow_right (by omega : 1 < b * n) hgt; omega
  · rintro ⟨rfl, rfl⟩
    have hpow : (a * n) ^ x = (a * n) ^ 2 := by omega
    have han : 2 ≤ a * n := by nlinarith only [ha_ge2, hn1]
    by_contra hx2
    rcases lt_or_gt_of_ne hx2 with hlt | hgt
    · have := Nat.pow_lt_pow_right (by omega : 1 < a * n) hlt; omega
    · have := Nat.pow_lt_pow_right (by omega : 1 < a * n) hgt; omega

private theorem padic_exact_pow_dvd {p n : ℕ} (hp : Nat.Prime p) (hpn : p ∣ n) (hn0 : n ≠ 0) :
    ∃ e m : ℕ, 1 ≤ e ∧ ¬ (p ∣ m) ∧ n = p ^ e * m := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases hpn with ⟨n', rfl⟩
    have hn'0 : n' ≠ 0 := by
      intro h0; subst h0; simp at hn0
    have hn'_lt : n' < p * n' := by
      have hp2 := hp.two_le
      have hn'pos := Nat.pos_of_ne_zero hn'0
      nlinarith only [hp2, hn'pos]
    by_cases hpn' : p ∣ n'
    · obtain ⟨e', m, he', hpm, hEq⟩ := ih n' hn'_lt hpn' hn'0
      refine ⟨e' + 1, m, by omega, hpm, ?_⟩
      rw [hEq, pow_succ']
      ring
    · exact ⟨1, n', by omega, hpn', by ring⟩

/-- If `n` has a prime factor `p ∣ n` with `¬ (p ∣ c)`, then any equal-leg scaled solution
`(a * n)^x + (b * n)^x = (c * n)^z` satisfies `x = 2 ∧ z = 2`. -/
theorem scaled_prime_not_dvd_c_equal_legs {a b c n x z : ℕ}
    (hpyth : PythagoreanTripleNat a b c)
    (hn1 : 1 ≤ n) (hx1 : 1 ≤ x) (hz1 : 1 ≤ z)
    (hp_exists : ∃ p : ℕ, Nat.Prime p ∧ p ∣ n ∧ ¬ (p ∣ c))
    (hEq : (a * n) ^ x + (b * n) ^ x = (c * n) ^ z) :
    x = 2 ∧ z = 2 := by
  by_cases hxz : x = z
  · subst hxz
    have hn0 : 0 < n ^ x := pow_pos hn1 x
    have hpow : (a ^ x + b ^ x) * n ^ x = c ^ x * n ^ x := by
      calc (a ^ x + b ^ x) * n ^ x = (a * n) ^ x + (b * n) ^ x := by rw [mul_pow, mul_pow]; ring
        _ = (c * n) ^ x := hEq
        _ = c ^ x * n ^ x := mul_pow c n x
    have hbase : a ^ x + b ^ x = c ^ x := Nat.mul_right_cancel hn0 hpow
    have hx2 : x = 2 := (pythagorean_diagonal_exp_iff hpyth x).1 hbase
    exact ⟨hx2, hx2⟩
  · exfalso
    rcases lt_or_gt_of_ne hxz with hlt | hgt
    · have h22 := scaled_max_le_z_iff hpyth hn1 hx1 hx1 hz1 (Nat.le_of_lt hlt) (Nat.le_of_lt hlt) hEq
      omega
    · obtain ⟨p, hp, hpn, hpc⟩ := hp_exists
      have hdiv : n ^ (x - z) ∣ c ^ z := by
        have hnz_pos : 0 < n ^ z := pow_pos hn1 z
        have h1 : (a ^ x + b ^ x) * n ^ (x - z) * n ^ z = c ^ z * n ^ z := by
          calc (a ^ x + b ^ x) * n ^ (x - z) * n ^ z
              = (a ^ x + b ^ x) * n ^ x := by
                  rw [mul_assoc, ← pow_add, show x - z + z = x by omega]
            _ = (a * n) ^ x + (b * n) ^ x := by rw [mul_pow, mul_pow]; ring
            _ = (c * n) ^ z := hEq
            _ = c ^ z * n ^ z := mul_pow c n z
        have h2 : (a ^ x + b ^ x) * n ^ (x - z) = c ^ z := Nat.mul_right_cancel hnz_pos h1
        exact ⟨a ^ x + b ^ x, by rw [← h2]; ring⟩
      have hpn_pow : p ∣ n ^ (x - z) := dvd_trans hpn (dvd_pow_self n (by omega))
      have hpc_pow : p ∣ c ^ z := dvd_trans hpn_pow hdiv
      exact hpc (hp.dvd_of_dvd_pow hpc_pow)

/-- If `n` has a prime factor `p ∣ n` dividing none of `a, b, c`, then any solution
`(a * n)^x + (b * n)^y = (c * n)^z` either equals `(2, 2, 2)`, or satisfies `x = z < y` with
`3 ≤ x`, or satisfies `y = z < x` with `3 ≤ y`. -/
theorem scaled_prime_not_dvd_abc_cases {a b c n x y z : ℕ}
    (hpyth : PythagoreanTripleNat a b c)
    (hn1 : 1 ≤ n) (hx1 : 1 ≤ x) (hy1 : 1 ≤ y) (hz1 : 1 ≤ z)
    (hp_exists : ∃ p : ℕ, Nat.Prime p ∧ p ∣ n ∧ ¬ (p ∣ a) ∧ ¬ (p ∣ b) ∧ ¬ (p ∣ c))
    (hEq : (a * n) ^ x + (b * n) ^ y = (c * n) ^ z) :
    (x = 2 ∧ y = 2 ∧ z = 2) ∨ (x = z ∧ 3 ≤ x ∧ x < y) ∨ (y = z ∧ 3 ≤ y ∧ y < x) := by
  obtain ⟨p, hp, hpn, hpa, hpb, hpc⟩ := hp_exists
  obtain ⟨e, m, he1, hpm, rfl⟩ := padic_exact_pow_dvd hp hpn (by omega)
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have hxz : x = z := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hpe_le_z : e * x + 1 ≤ e * z := by nlinarith only [he1, hlt]
        have hpe_le_y : e * x + 1 ≤ e * y := by nlinarith only [he1, hxy]
        have hdz : p ^ (e * x + 1) ∣ (c * (p ^ e * m)) ^ z := by
          rw [mul_pow, mul_pow, ← pow_mul]
          exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (Nat.pow_dvd_pow p hpe_le_z) _) _
        have hdy : p ^ (e * x + 1) ∣ (b * (p ^ e * m)) ^ y := by
          rw [mul_pow, mul_pow, ← pow_mul]
          exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (Nat.pow_dvd_pow p hpe_le_y) _) _
        have hdx : p ^ (e * x + 1) ∣ (a * (p ^ e * m)) ^ x := by
          have : (a * (p ^ e * m)) ^ x = (c * (p ^ e * m)) ^ z - (b * (p ^ e * m)) ^ y := by omega
          rw [this]
          exact Nat.dvd_sub hdz hdy
        rw [mul_pow, mul_pow, ← pow_mul, pow_succ] at hdx
        have hdx' : p ^ (e * x) * p ∣ p ^ (e * x) * (a ^ x * m ^ x) := by
          calc p ^ (e * x) * p ∣ a ^ x * (p ^ (e * x) * m ^ x) := hdx
            _ = p ^ (e * x) * (a ^ x * m ^ x) := by ring
        have hp_pos : 0 < p ^ (e * x) := pow_pos hp.pos (e * x)
        have hp_am : p ∣ a ^ x * m ^ x := Nat.dvd_of_mul_dvd_mul_left hp_pos hdx'
        rcases hp.dvd_mul.1 hp_am with hpa_pow | hpm_pow
        · exact hpa (hp.dvd_of_dvd_pow hpa_pow)
        · exact hpm (hp.dvd_of_dvd_pow hpm_pow)
      · have hpe_le_x : e * z + 1 ≤ e * x := by nlinarith only [he1, hgt]
        have hpe_le_y : e * z + 1 ≤ e * y := by nlinarith only [he1, hgt, hxy]
        have hdx : p ^ (e * z + 1) ∣ (a * (p ^ e * m)) ^ x := by
          rw [mul_pow, mul_pow, ← pow_mul]
          exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (Nat.pow_dvd_pow p hpe_le_x) _) _
        have hdy : p ^ (e * z + 1) ∣ (b * (p ^ e * m)) ^ y := by
          rw [mul_pow, mul_pow, ← pow_mul]
          exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (Nat.pow_dvd_pow p hpe_le_y) _) _
        have hdz : p ^ (e * z + 1) ∣ (c * (p ^ e * m)) ^ z := by
          rw [← hEq]
          exact dvd_add hdx hdy
        rw [mul_pow, mul_pow, ← pow_mul, pow_succ] at hdz
        have hdz' : p ^ (e * z) * p ∣ p ^ (e * z) * (c ^ z * m ^ z) := by
          calc p ^ (e * z) * p ∣ c ^ z * (p ^ (e * z) * m ^ z) := hdz
            _ = p ^ (e * z) * (c ^ z * m ^ z) := by ring
        have hp_pos : 0 < p ^ (e * z) := pow_pos hp.pos (e * z)
        have hp_cm : p ∣ c ^ z * m ^ z := Nat.dvd_of_mul_dvd_mul_left hp_pos hdz'
        rcases hp.dvd_mul.1 hp_cm with hpc_pow | hpm_pow
        · exact hpc (hp.dvd_of_dvd_pow hpc_pow)
        · exact hpm (hp.dvd_of_dvd_pow hpm_pow)
    subst hxz
    have hx2 : 2 ≤ x := scaled_z_ge_two hpyth hn1 hx1 hy1 hx1 hEq
    by_cases hx_eq2 : x = 2
    · exfalso
      have hy_eq2 := (scaled_two_of_three_eq_two hpyth hn1 hx1 hy1 hx1 hEq).2.1 ⟨hx_eq2, hx_eq2⟩
      omega
    · right; left; exact ⟨rfl, by omega, hxy⟩
  · left
    have h22 := scaled_prime_not_dvd_c_equal_legs hpyth hn1 hx1 hz1 ⟨p, hp, hpn, hpc⟩ hEq
    exact ⟨h22.1, h22.1, h22.2⟩
  · have hyz : y = z := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hpe_le_z : e * y + 1 ≤ e * z := by nlinarith only [he1, hlt]
        have hpe_le_x : e * y + 1 ≤ e * x := by nlinarith only [he1, hyx]
        have hdz : p ^ (e * y + 1) ∣ (c * (p ^ e * m)) ^ z := by
          rw [mul_pow, mul_pow, ← pow_mul]
          exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (Nat.pow_dvd_pow p hpe_le_z) _) _
        have hdx : p ^ (e * y + 1) ∣ (a * (p ^ e * m)) ^ x := by
          rw [mul_pow, mul_pow, ← pow_mul]
          exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (Nat.pow_dvd_pow p hpe_le_x) _) _
        have hdy : p ^ (e * y + 1) ∣ (b * (p ^ e * m)) ^ y := by
          have : (b * (p ^ e * m)) ^ y = (c * (p ^ e * m)) ^ z - (a * (p ^ e * m)) ^ x := by omega
          rw [this]
          exact Nat.dvd_sub hdz hdx
        rw [mul_pow, mul_pow, ← pow_mul, pow_succ] at hdy
        have hdy' : p ^ (e * y) * p ∣ p ^ (e * y) * (b ^ y * m ^ y) := by
          calc p ^ (e * y) * p ∣ b ^ y * (p ^ (e * y) * m ^ y) := hdy
            _ = p ^ (e * y) * (b ^ y * m ^ y) := by ring
        have hp_pos : 0 < p ^ (e * y) := pow_pos hp.pos (e * y)
        have hp_bm : p ∣ b ^ y * m ^ y := Nat.dvd_of_mul_dvd_mul_left hp_pos hdy'
        rcases hp.dvd_mul.1 hp_bm with hpb_pow | hpm_pow
        · exact hpb (hp.dvd_of_dvd_pow hpb_pow)
        · exact hpm (hp.dvd_of_dvd_pow hpm_pow)
      · have hpe_le_x : e * z + 1 ≤ e * x := by nlinarith only [he1, hgt, hyx]
        have hpe_le_y : e * z + 1 ≤ e * y := by nlinarith only [he1, hgt]
        have hdx : p ^ (e * z + 1) ∣ (a * (p ^ e * m)) ^ x := by
          rw [mul_pow, mul_pow, ← pow_mul]
          exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (Nat.pow_dvd_pow p hpe_le_x) _) _
        have hdy : p ^ (e * z + 1) ∣ (b * (p ^ e * m)) ^ y := by
          rw [mul_pow, mul_pow, ← pow_mul]
          exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (Nat.pow_dvd_pow p hpe_le_y) _) _
        have hdz : p ^ (e * z + 1) ∣ (c * (p ^ e * m)) ^ z := by
          rw [← hEq]
          exact dvd_add hdx hdy
        rw [mul_pow, mul_pow, ← pow_mul, pow_succ] at hdz
        have hdz' : p ^ (e * z) * p ∣ p ^ (e * z) * (c ^ z * m ^ z) := by
          calc p ^ (e * z) * p ∣ c ^ z * (p ^ (e * z) * m ^ z) := hdz
            _ = p ^ (e * z) * (c ^ z * m ^ z) := by ring
        have hp_pos : 0 < p ^ (e * z) := pow_pos hp.pos (e * z)
        have hp_cm : p ∣ c ^ z * m ^ z := Nat.dvd_of_mul_dvd_mul_left hp_pos hdz'
        rcases hp.dvd_mul.1 hp_cm with hpc_pow | hpm_pow
        · exact hpc (hp.dvd_of_dvd_pow hpc_pow)
        · exact hpm (hp.dvd_of_dvd_pow hpm_pow)
    subst hyz
    have hy2 : 2 ≤ y := scaled_z_ge_two hpyth hn1 hx1 hy1 hy1 hEq
    by_cases hy_eq2 : y = 2
    · exfalso
      have hx_eq2 := (scaled_two_of_three_eq_two hpyth hn1 hx1 hy1 hy1 hEq).2.2 ⟨hy_eq2, hy_eq2⟩
      omega
    · right; right; exact ⟨rfl, by omega, hyx⟩

/-- If `2 ∣ n` (even scale) and `x ≤ y`, then `(a * n)^x + (b * n)^y = (c * n)^z` forces `x = z`
(and hence `x = y ⟹ x = 2 ∧ y = 2 ∧ z = 2`). -/
theorem scaled_even_scale_x_le_y {a b c n x y z : ℕ}
    (hprim : PrimitivePythagoreanTripleNat a b c)
    (hn1 : 1 ≤ n) (h2n : 2 ∣ n) (hx1 : 1 ≤ x) (hy1 : 1 ≤ y) (hz1 : 1 ≤ z)
    (hxy : x ≤ y)
    (hEq : (a * n) ^ x + (b * n) ^ y = (c * n) ^ z) :
    x = z ∧ (x = y → x = 2 ∧ y = 2 ∧ z = 2) := by
  rcases primitive_pythagorean_mod_four_and_leg_parity hprim with
    ⟨ha_odd, h4b, hc_odd, _, _, _, _, _, _, _⟩
  obtain ⟨e, m, he1, hm_odd, rfl⟩ := padic_exact_pow_dvd Nat.prime_two h2n (by omega)
  have hxz : x = z := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h2z : 2 ^ (e * x + 1) ∣ (c * (2 ^ e * m)) ^ z := by
        have hle : e * x + 1 ≤ e * z := by nlinarith only [he1, hlt]
        rw [mul_pow, mul_pow, ← pow_mul]
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hle) _) _
      have h2y : 2 ^ (e * x + 1) ∣ (b * (2 ^ e * m)) ^ y := by
        rcases h4b with ⟨b', rfl⟩
        have hle : e * x + 1 ≤ (e + 2) * y := by nlinarith only [he1, hy1, hxy]
        calc 2 ^ (e * x + 1) ∣ 2 ^ ((e + 2) * y) := Nat.pow_dvd_pow 2 hle
          _ = (2 ^ 2 * 2 ^ e) ^ y := by rw [← pow_add, pow_mul]; ring_nf
          _ ∣ (4 * b' * (2 ^ e * m)) ^ y := by
              have hdiv : 2 ^ 2 * 2 ^ e ∣ 4 * b' * (2 ^ e * m) := ⟨b' * m, by ring⟩
              exact pow_dvd_pow_of_dvd hdiv y
      have h2x : 2 ^ (e * x + 1) ∣ (a * (2 ^ e * m)) ^ x := by
        have : (a * (2 ^ e * m)) ^ x = (c * (2 ^ e * m)) ^ z - (b * (2 ^ e * m)) ^ y := by omega
        rw [this]
        exact Nat.dvd_sub h2z h2y
      rw [mul_pow, mul_pow, ← pow_mul, pow_succ] at h2x
      have h2x' : 2 ^ (e * x) * 2 ∣ 2 ^ (e * x) * (a ^ x * m ^ x) := by
        calc 2 ^ (e * x) * 2 ∣ a ^ x * (2 ^ (e * x) * m ^ x) := h2x
          _ = 2 ^ (e * x) * (a ^ x * m ^ x) := by ring
      have h2_pos : 0 < 2 ^ (e * x) := pow_pos (by decide) (e * x)
      have h2_am : 2 ∣ a ^ x * m ^ x := Nat.dvd_of_mul_dvd_mul_left h2_pos h2x'
      rcases Nat.prime_two.dvd_mul.1 h2_am with h2a | h2m
      · have : 2 ∣ a := Nat.prime_two.dvd_of_dvd_pow h2a
        rcases ha_odd with ⟨ka, hka⟩; rcases this with ⟨ma, hma⟩; omega
      · exact hm_odd (Nat.prime_two.dvd_of_dvd_pow h2m)
    · have h2x : 2 ^ (e * z + 1) ∣ (a * (2 ^ e * m)) ^ x := by
        have hle : e * z + 1 ≤ e * x := by nlinarith only [he1, hgt]
        rw [mul_pow, mul_pow, ← pow_mul]
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hle) _) _
      have h2y : 2 ^ (e * z + 1) ∣ (b * (2 ^ e * m)) ^ y := by
        rcases h4b with ⟨b', rfl⟩
        have hle : e * z + 1 ≤ (e + 2) * y := by nlinarith only [he1, hy1, hgt, hxy]
        calc 2 ^ (e * z + 1) ∣ 2 ^ ((e + 2) * y) := Nat.pow_dvd_pow 2 hle
          _ = (2 ^ 2 * 2 ^ e) ^ y := by rw [← pow_add, pow_mul]; ring_nf
          _ ∣ (4 * b' * (2 ^ e * m)) ^ y := by
              have hdiv : 2 ^ 2 * 2 ^ e ∣ 4 * b' * (2 ^ e * m) := ⟨b' * m, by ring⟩
              exact pow_dvd_pow_of_dvd hdiv y
      have h2z : 2 ^ (e * z + 1) ∣ (c * (2 ^ e * m)) ^ z := by
        rw [← hEq]
        exact dvd_add h2x h2y
      rw [mul_pow, mul_pow, ← pow_mul, pow_succ] at h2z
      have h2z' : 2 ^ (e * z) * 2 ∣ 2 ^ (e * z) * (c ^ z * m ^ z) := by
        calc 2 ^ (e * z) * 2 ∣ c ^ z * (2 ^ (e * z) * m ^ z) := h2z
          _ = 2 ^ (e * z) * (c ^ z * m ^ z) := by ring
      have h2_pos : 0 < 2 ^ (e * z) := pow_pos (by decide) (e * z)
      have h2_cm : 2 ∣ c ^ z * m ^ z := Nat.dvd_of_mul_dvd_mul_left h2_pos h2z'
      rcases Nat.prime_two.dvd_mul.1 h2_cm with h2c | h2m
      · have : 2 ∣ c := Nat.prime_two.dvd_of_dvd_pow h2c
        rcases hc_odd with ⟨kc, hkc⟩; rcases this with ⟨mc, hmc⟩; omega
      · exact hm_odd (Nat.prime_two.dvd_of_dvd_pow h2m)
  refine ⟨hxz, ?_⟩
  intro heq
  subst heq
  exact scaled_max_le_z_iff hprim.1 hn1 hx1 hx1 hz1 (by omega) (by omega) hEq

/-! ## Section 3: Unconditional Scaled Settlements (`n > 1`) for Sierpiński & Lu Families -/

private theorem int_base_add_pow_mod_of_sq_dvd (a d m : ℤ) (hm : m ∣ d ^ 2) :
    ∀ u : ℕ, 1 ≤ u → (a + d) ^ u ≡ a ^ u + (u : ℤ) * a ^ (u - 1) * d [ZMOD m]
  | 0, hu => by omega
  | 1, _ => by simp
  | u + 2, _ => by
      have ih := int_base_add_pow_mod_of_sq_dvd a d m hm (u + 1) (by omega)
      have hmul : (a + d) ^ (u + 2) = (a + d) ^ (u + 1) * (a + d) := by rw [pow_succ]
      rw [hmul]
      have h1 : (a + d) ^ (u + 1) * (a + d) ≡
          (a ^ (u + 1) + ((u + 1 : ℕ) : ℤ) * a ^ u * d) * (a + d) [ZMOD m] :=
        ih.mul_right (a + d)
      have h2 : (a ^ (u + 1) + ((u + 1 : ℕ) : ℤ) * a ^ u * d) * (a + d) =
          a ^ (u + 2) + ((u + 2 : ℕ) : ℤ) * a ^ (u + 1) * d +
            ((u + 1 : ℕ) : ℤ) * a ^ u * d ^ 2 := by
        push_cast
        rw [pow_succ a (u + 1), pow_succ a u]
        ring
      have h3 : a ^ (u + 2) + ((u + 2 : ℕ) : ℤ) * a ^ (u + 1) * d +
          ((u + 1 : ℕ) : ℤ) * a ^ u * d ^ 2 ≡
          a ^ (u + 2) + ((u + 2 : ℕ) : ℤ) * a ^ (u + 1) * d [ZMOD m] := by
        rw [Int.modEq_iff_dvd]
        rcases hm with ⟨q, hq⟩
        refine ⟨-((u + 1 : ℕ) : ℤ) * a ^ u * q, ?_⟩
        rw [hq]
        ring
      rw [h2] at h1
      simpa using h1.trans h3

private theorem int_one_add_pow_mod_of_sq_dvd (d m : ℤ) (hm : m ∣ d ^ 2) (u : ℕ) (hu1 : 1 ≤ u) :
    (1 + d) ^ u ≡ 1 + (u : ℤ) * d [ZMOD m] := by
  simpa using int_base_add_pow_mod_of_sq_dvd 1 d m hm u hu1

private theorem two_pow_k_add_one_sq_sub_mul_add_two_valuation {k : ℕ} (hk1 : 1 ≤ k) :
    ∀ u : ℕ, 1 ≤ u →
      ¬ (2 ^ (2 * k + 2 + u) ∣ (4 ^ k + 1) ^ (2 * u) - (4 ^ k - 1) ^ (2 * u)) := by
  intro u hu1 hdvd
  induction u using Nat.strong_induction_on with
  | h u ih =>
    rcases Nat.even_or_odd u with ⟨u', hu'⟩ | ⟨u', hu'⟩
    · have hu'_pos : 1 ≤ u' := by omega
      have hu'_lt : u' < u := by omega
      have h4k_split : 4 ^ k = 4 * 4 ^ (k - 1) := by
        rw [← pow_succ', show k - 1 + 1 = k by omega]
      have h4k_sub_pos : 1 ≤ 4 ^ (k - 1) := Nat.one_le_pow (k - 1) 4 (by decide)
      have hsub_le : (4 ^ k - 1) ^ (2 * u') ≤ (4 ^ k + 1) ^ (2 * u') :=
        Nat.pow_le_pow_left (by omega) _
      have hprod :
          (4 ^ k + 1) ^ (2 * u) - (4 ^ k - 1) ^ (2 * u) =
            ((4 ^ k + 1) ^ (2 * u') - (4 ^ k - 1) ^ (2 * u')) *
              ((4 ^ k + 1) ^ (2 * u') + (4 ^ k - 1) ^ (2 * u')) := by
        have he1 : (4 ^ k + 1) ^ (2 * u) = ((4 ^ k + 1) ^ (2 * u')) ^ 2 := by
          rw [← pow_mul, show 2 * u' * 2 = 2 * u by omega]
        have he2 : (4 ^ k - 1) ^ (2 * u) = ((4 ^ k - 1) ^ (2 * u')) ^ 2 := by
          rw [← pow_mul, show 2 * u' * 2 = 2 * u by omega]
        rw [he1, he2, nat_sq_sub_sq hsub_le, mul_comm]
      have ha_mod : (4 ^ k - 1) % 4 = 3 := by omega
      have hc_mod : (4 ^ k + 1) % 4 = 1 := by omega
      have ha2 : (4 ^ k - 1) ^ (2 * u') % 4 = 1 := by
        have hsq_mod : (4 ^ k - 1) ^ 2 % 4 = 1 := by rw [Nat.pow_mod, ha_mod]
        rw [pow_mul, Nat.pow_mod, hsq_mod, Nat.one_pow]
      have hc2 : (4 ^ k + 1) ^ (2 * u') % 4 = 1 := by
        rw [Nat.pow_mod, hc_mod, Nat.one_pow]
      have hsum_mod4 : ((4 ^ k + 1) ^ (2 * u') + (4 ^ k - 1) ^ (2 * u')) % 4 = 2 := by omega
      have hnot4_sum : ¬ (4 ∣ (4 ^ k + 1) ^ (2 * u') + (4 ^ k - 1) ^ (2 * u')) := by omega
      have hdiv_step : 2 ^ (2 * k + 2 + u') ∣ (4 ^ k + 1) ^ (2 * u') - (4 ^ k - 1) ^ (2 * u') := by
        have hle_exp : 2 * k + 2 + u' + 1 ≤ 2 * k + 2 + u := by omega
        have hdvd' : 2 ^ (2 * k + 2 + u' + 1) ∣
            ((4 ^ k + 1) ^ (2 * u') - (4 ^ k - 1) ^ (2 * u')) *
              ((4 ^ k + 1) ^ (2 * u') + (4 ^ k - 1) ^ (2 * u')) := by
          rw [← hprod]
          exact dvd_trans (Nat.pow_dvd_pow 2 hle_exp) hdvd
        have h2_sum : 2 ∣ (4 ^ k + 1) ^ (2 * u') + (4 ^ k - 1) ^ (2 * u') := by omega
        rcases h2_sum with ⟨S', hS'⟩
        have hS'_odd : ¬ (2 ∣ S') := by
          intro h2S'
          rcases h2S' with ⟨q, rfl⟩
          apply hnot4_sum
          exact ⟨q, by omega⟩
        rw [hS'] at hdvd'
        have hdvd'' : 2 * 2 ^ (2 * k + 2 + u') ∣
            2 * (((4 ^ k + 1) ^ (2 * u') - (4 ^ k - 1) ^ (2 * u')) * S') := by
          calc 2 * 2 ^ (2 * k + 2 + u') = 2 ^ (2 * k + 2 + u' + 1) := by rw [pow_succ']
            _ ∣ _ := hdvd'
            _ = _ := by ring
        have hdvd3 : 2 ^ (2 * k + 2 + u') ∣
            ((4 ^ k + 1) ^ (2 * u') - (4 ^ k - 1) ^ (2 * u')) * S' :=
          Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hdvd''
        have hcop_2_S' : Nat.Coprime (2 ^ (2 * k + 2 + u')) S' :=
          (Nat.prime_two.coprime_iff_not_dvd.2 hS'_odd).pow_left _
        exact hcop_2_S'.dvd_of_dvd_mul_right hdvd3
      exact ih u' hu'_lt hu'_pos hdiv_step
    · have hle_exp : 2 * k + 3 ≤ 2 * k + 2 + u := by omega
      have hdvd_2k3 : 2 ^ (2 * k + 3) ∣ (4 ^ k + 1) ^ (2 * u) - (4 ^ k - 1) ^ (2 * u) :=
        dvd_trans (Nat.pow_dvd_pow 2 hle_exp) hdvd
      let j := k - 1
      have hkj : k = j + 1 := by omega
      let m : ℤ := (2 : ℤ) ^ (2 * k + 3)
      let dP : ℤ := 2 * (4 ^ k : ℤ) + (4 ^ k : ℤ) ^ 2
      let dM : ℤ := -2 * (4 ^ k : ℤ) + (4 ^ k : ℤ) ^ 2
      have hm_eq : m = 32 * (4 : ℤ) ^ j := by
        dsimp [m]
        rw [hkj, show 2 * (j + 1) + 3 = 2 * j + 5 by omega, pow_add, pow_mul]
        norm_num
        ring
      have h4k_j : (4 ^ k : ℤ) = 4 * (4 : ℤ) ^ j := by
        rw [hkj, pow_succ']
      have hm_dP2 : m ∣ dP ^ 2 := by
        refine ⟨2 * (4 : ℤ) ^ j * (1 + 2 * (4 : ℤ) ^ j) ^ 2, ?_⟩
        dsimp [dP]
        rw [hm_eq, h4k_j]
        ring
      have hm_dM2 : m ∣ dM ^ 2 := by
        refine ⟨2 * (4 : ℤ) ^ j * (2 * (4 : ℤ) ^ j - 1) ^ 2, ?_⟩
        dsimp [dM]
        rw [hm_eq, h4k_j]
        ring
      have hP_mod := int_one_add_pow_mod_of_sq_dvd dP m hm_dP2 u hu1
      have hM_mod := int_one_add_pow_mod_of_sq_dvd dM m hm_dM2 u hu1
      have hP_eq : ((4 ^ k + 1 : ℤ) ^ (2 * u)) = (1 + dP) ^ u := by
        rw [pow_mul]; congr 1; dsimp [dP]; ring
      have hM_eq : ((4 ^ k - 1 : ℤ) ^ (2 * u)) = (1 + dM) ^ u := by
        rw [pow_mul]; congr 1; dsimp [dM]; ring
      have h4k_2 : (4 ^ k : ℤ) = (2 : ℤ) ^ (2 * k) := by
        rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul]
      have hdiff_mod : ((4 ^ k + 1 : ℤ) ^ (2 * u) - (4 ^ k - 1 : ℤ) ^ (2 * u)) ≡
          (u : ℤ) * (2 : ℤ) ^ (2 * k + 2) [ZMOD m] := by
        rw [hP_eq, hM_eq]
        have hsub := hP_mod.sub hM_mod
        have hsimp : (1 + (u : ℤ) * dP) - (1 + (u : ℤ) * dM) = (u : ℤ) * (2 : ℤ) ^ (2 * k + 2) := by
          dsimp [dP, dM]
          rw [h4k_2, show (2 : ℤ) ^ (2 * k + 2) = 4 * (2 : ℤ) ^ (2 * k) by
            rw [show 2 * k + 2 = 2 + 2 * k by omega, pow_add]; norm_num]
          ring
        simpa [hsimp] using hsub
      have h4k1_ge : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      have hsub_nat_le : (4 ^ k - 1) ^ (2 * u) ≤ (4 ^ k + 1) ^ (2 * u) :=
        Nat.pow_le_pow_left (by omega) _
      have hdvd_z : m ∣ ((4 ^ k + 1 : ℤ) ^ (2 * u) - (4 ^ k - 1 : ℤ) ^ (2 * u)) := by
        have hz : ((2 ^ (2 * k + 3) : ℕ) : ℤ) ∣
            (((4 ^ k + 1) ^ (2 * u) - (4 ^ k - 1) ^ (2 * u) : ℕ) : ℤ) :=
          Int.natCast_dvd_natCast.2 hdvd_2k3
        rw [Nat.cast_sub hsub_nat_le] at hz
        simpa [m, Nat.cast_sub h4k1_ge] using hz
      have hdvd_rhs : m ∣ (u : ℤ) * (2 : ℤ) ^ (2 * k + 2) :=
        Int.modEq_zero_iff_dvd.1 (hdiff_mod.symm.trans (Int.modEq_zero_iff_dvd.2 hdvd_z))
      rcases hdvd_rhs with ⟨q, hq⟩
      have h2k2_pos : (0 : ℤ) < (2 : ℤ) ^ (2 * k + 2) := by positivity
      have hmul_eq : (2 : ℤ) ^ (2 * k + 2) * (u : ℤ) = (2 : ℤ) ^ (2 * k + 2) * (2 * q) := by
        calc (2 : ℤ) ^ (2 * k + 2) * (u : ℤ) = (u : ℤ) * (2 : ℤ) ^ (2 * k + 2) := by ring
          _ = m * q := hq
          _ = (2 : ℤ) ^ (2 * k + 2) * (2 * q) := by
              dsimp [m]; rw [pow_succ]; ring
      have hu_even : (u : ℤ) = 2 * q := mul_left_cancel₀ (ne_of_gt h2k2_pos) hmul_eq
      omega

private theorem pow_25_eq_pow_16_mod9 : ∀ n : ℕ, 25 ^ n % 9 = 16 ^ n % 9
  | 0 => rfl
  | n + 1 => by
      rw [pow_succ, pow_succ, Nat.mul_mod, Nat.mul_mod (16 ^ n) 16 9, pow_25_eq_pow_16_mod9 n]

private theorem pow_16_mod9_cases : ∀ n : ℕ, 16 ^ n % 9 = 1 ∨ 16 ^ n % 9 = 7 ∨ 16 ^ n % 9 = 4
  | 0 => Or.inl rfl
  | n + 1 => by
      rw [pow_succ, Nat.mul_mod, show 16 % 9 = 7 by decide]
      rcases pow_16_mod9_cases n with h1 | h7 | h4 <;> [rw [h1]; rw [h7]; rw [h4]] <;> decide

private theorem three_pow_not_dvd_25_sub_16 :
    ∀ w : ℕ, 1 ≤ w → ¬ (3 ^ (w + 2) ∣ 25 ^ w - 16 ^ w) := by
  intro w
  induction w using Nat.strong_induction_on with
  | h w ih =>
    intro hw1 hdvd
    by_cases h3w : 3 ∣ w
    · rcases h3w with ⟨w', rfl⟩
      have hw'_pos : 1 ≤ w' := by omega
      have hw'_lt : w' < 3 * w' := by omega
      have hle : 16 ^ w' ≤ 25 ^ w' := Nat.pow_le_pow_left (by decide) _
      have hfact : 25 ^ (3 * w') - 16 ^ (3 * w') =
          (25 ^ w' - 16 ^ w') * (25 ^ (2 * w') + 25 ^ w' * 16 ^ w' + 16 ^ (2 * w')) := by
        let A := 25 ^ w'
        let B := 16 ^ w'
        have hAB : B + (A - B) = A := Nat.add_sub_of_le hle
        have hA3 : 25 ^ (3 * w') = A ^ 3 := by rw [mul_comm 3 w', pow_mul]
        have hB3 : 16 ^ (3 * w') = B ^ 3 := by rw [mul_comm 3 w', pow_mul]
        have hA2 : 25 ^ (2 * w') = A ^ 2 := by rw [mul_comm 2 w', pow_mul]
        have hB2 : 16 ^ (2 * w') = B ^ 2 := by rw [mul_comm 2 w', pow_mul]
        rw [hA3, hB3, hA2, hB2]
        have hcube : (A - B) * (A ^ 2 + A * B + B ^ 2) + B ^ 3 = A ^ 3 := by
          calc (A - B) * (A ^ 2 + A * B + B ^ 2) + B ^ 3
              = (A - B) * ((B + (A - B)) ^ 2 + (B + (A - B)) * B + B ^ 2) + B ^ 3 := by rw [hAB]
            _ = (B + (A - B)) ^ 3 := by ring
            _ = A ^ 3 := by rw [hAB]
        dsimp only [A, B] at hcube ⊢
        omega
      have hmod9 : (25 ^ (2 * w') + 25 ^ w' * 16 ^ w' + 16 ^ (2 * w')) % 9 = 3 := by
        have hA2 : 25 ^ (2 * w') = (25 ^ w') * (25 ^ w') := by
          rw [mul_comm 2 w', pow_mul, pow_two]
        have hB2 : 16 ^ (2 * w') = (16 ^ w') * (16 ^ w') := by
          rw [mul_comm 2 w', pow_mul, pow_two]
        rw [hA2, hB2, Nat.add_mod, Nat.add_mod (25 ^ w' * 25 ^ w'),
          Nat.mul_mod (25 ^ w') (25 ^ w'), Nat.mul_mod (25 ^ w') (16 ^ w'),
          Nat.mul_mod (16 ^ w') (16 ^ w'), pow_25_eq_pow_16_mod9 w']
        rcases pow_16_mod9_cases w' with h1 | h7 | h4
        · rw [h1]
        · rw [h7]
        · rw [h4]
      have h3_S : 3 ∣ (25 ^ (2 * w') + 25 ^ w' * 16 ^ w' + 16 ^ (2 * w')) := by omega
      rcases h3_S with ⟨S', hS'⟩
      have hS'_not3 : ¬ (3 ∣ S') := by
        intro h3S'
        rcases h3S' with ⟨q, rfl⟩
        omega
      have hle_exp : w' + 3 ≤ 3 * w' + 2 := by omega
      have hdvd' : 3 ^ (w' + 3) ∣ (25 ^ w' - 16 ^ w') * (3 * S') := by
        rw [← hS', ← hfact]
        exact dvd_trans (Nat.pow_dvd_pow 3 hle_exp) hdvd
      have hdvd'' : 3 * 3 ^ (w' + 2) ∣ 3 * ((25 ^ w' - 16 ^ w') * S') := by
        have hpow3 : 3 * 3 ^ (w' + 2) = 3 ^ (w' + 3) := (pow_succ' 3 (w' + 2)).symm
        rw [hpow3]
        calc 3 ^ (w' + 3) ∣ (25 ^ w' - 16 ^ w') * (3 * S') := hdvd'
          _ = 3 * ((25 ^ w' - 16 ^ w') * S') := by ring
      have hdvd3 : 3 ^ (w' + 2) ∣ (25 ^ w' - 16 ^ w') * S' :=
        Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) hdvd''
      have hcop : Nat.Coprime (3 ^ (w' + 2)) S' :=
        (Nat.prime_three.coprime_iff_not_dvd.2 hS'_not3).pow_left _
      exact ih w' hw'_lt hw'_pos (hcop.dvd_of_dvd_mul_right hdvd3)
    · have h27_step : ((25 : ℤ) ^ w) ≡
          (16 : ℤ) ^ w + (w : ℤ) * (16 : ℤ) ^ (w - 1) * 9 [ZMOD 27] := by
        have h9 : (27 : ℤ) ∣ (9 : ℤ) ^ 2 := by decide
        have := int_base_add_pow_mod_of_sq_dvd 16 9 27 h9 w hw1
        simpa [show (16 + 9 : ℤ) = 25 by norm_num] using this
      have hdiff : ((25 : ℤ) ^ w - (16 : ℤ) ^ w) ≡
          9 * ((w : ℤ) * (16 : ℤ) ^ (w - 1)) [ZMOD 27] := by
        have hsub := h27_step.sub (Int.ModEq.refl ((16 : ℤ) ^ w))
        have hsimp : (16 : ℤ) ^ w + (w : ℤ) * (16 : ℤ) ^ (w - 1) * 9 - (16 : ℤ) ^ w =
            9 * ((w : ℤ) * (16 : ℤ) ^ (w - 1)) := by ring
        simpa [hsimp] using hsub
      have hle_exp : 3 ≤ w + 2 := by omega
      have hdvd27 : 27 ∣ 25 ^ w - 16 ^ w :=
        dvd_trans (Nat.pow_dvd_pow 3 hle_exp) hdvd
      have hdvd27_z : (27 : ℤ) ∣ ((25 : ℤ) ^ w - (16 : ℤ) ^ w) := by
        have hle_w : 16 ^ w ≤ 25 ^ w := Nat.pow_le_pow_left (by decide) w
        have hz := Int.natCast_dvd_natCast.2 hdvd27
        rw [Nat.cast_sub hle_w] at hz
        simpa using hz
      have hdvd_rhs : (27 : ℤ) ∣ 9 * ((w : ℤ) * (16 : ℤ) ^ (w - 1)) :=
        Int.modEq_zero_iff_dvd.1 (hdiff.symm.trans (Int.modEq_zero_iff_dvd.2 hdvd27_z))
      rcases hdvd_rhs with ⟨q, hq⟩
      have hmul : 9 * ((w : ℤ) * (16 : ℤ) ^ (w - 1)) = 9 * (3 * q) := by linarith only [hq]
      have hw16_z : (w : ℤ) * (16 : ℤ) ^ (w - 1) = 3 * q :=
        mul_left_cancel₀ (by decide : (9 : ℤ) ≠ 0) hmul
      have h3_nat : 3 ∣ w * 16 ^ (w - 1) := by
        have hz : ((3 : ℕ) : ℤ) ∣ ((w * 16 ^ (w - 1) : ℕ) : ℤ) := by
          push_cast
          exact ⟨q, hw16_z⟩
        exact Int.natCast_dvd_natCast.1 hz
      rcases Nat.prime_three.dvd_mul.1 h3_nat with h3w' | h3_16
      · exact h3w h3w'
      · have h3_16' : 3 ∣ 16 := Nat.prime_three.dvd_of_dvd_pow h3_16
        exact absurd h3_16' (by decide)

/-- **Unconditional Settlement of `(3 n)^x + (4 n)^y = (5 n)^z` for All Scales `n ≥ 1` (Even or
Odd) Having Any Prime Factor `p ∉ {2, 3, 5}` (Including All `n > 1` Coprime to `30`)**:
For any `n ≥ 1` with a prime divisor `p ∣ n` (`p ≠ 2, 3, 5`), `(3 n)^x + (4 n)^y = (5 n)^z`
holds iff `(x, y, z) = (2, 2, 2)`. -/
theorem jesmanowicz_sierpinski_scaled_coprime_prime {n x y z : ℕ}
    (hn1 : 1 ≤ n)
    (hp_exists : ∃ p : ℕ, Nat.Prime p ∧ p ∣ n ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5)
    (hx1 : 1 ≤ x) (hy1 : 1 ≤ y) (hz1 : 1 ≤ z)
    (hEq : (3 * n) ^ x + (4 * n) ^ y = (5 * n) ^ z) :
    x = 2 ∧ y = 2 ∧ z = 2 := by
  have hprim : PrimitivePythagoreanTripleNat 3 4 5 := by
    refine ⟨⟨by decide, by decide, by decide, by decide⟩, by decide, ⟨2, by decide⟩⟩
  have hp_abc : ∃ p : ℕ, Nat.Prime p ∧ p ∣ n ∧ ¬ (p ∣ 3) ∧ ¬ (p ∣ 4) ∧ ¬ (p ∣ 5) := by
    rcases hp_exists with ⟨p, hp, hpn, hp2, hp3, hp5⟩
    refine ⟨p, hp, hpn, ?_, ?_, ?_⟩
    · intro hd
      rcases (Nat.dvd_prime Nat.prime_three).1 hd with h1 | h3
      · exact hp.ne_one h1
      · exact hp3 h3
    · intro hd
      have hd2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by simpa using hd)
      rcases (Nat.dvd_prime Nat.prime_two).1 hd2 with h1 | h2
      · exact hp.ne_one h1
      · exact hp2 h2
    · intro hd
      have hp5_prime : Nat.Prime 5 := by decide
      rcases (Nat.dvd_prime hp5_prime).1 hd with h1 | h5
      · exact hp.ne_one h1
      · exact hp5 h5
  rcases scaled_prime_not_dvd_abc_cases hprim.1 hn1 hx1 hy1 hz1 hp_abc hEq with
    h222 | ⟨rfl, hx3, hxy⟩ | ⟨rfl, hy3, hyx⟩
  · exact h222
  · exfalso
    have hnz_pos : 0 < n ^ x := pow_pos hn1 x
    have hpow : (3 ^ x + 4 ^ y * n ^ (y - x)) * n ^ x = 5 ^ x * n ^ x := by
      calc (3 ^ x + 4 ^ y * n ^ (y - x)) * n ^ x
          = 3 ^ x * n ^ x + 4 ^ y * (n ^ (y - x) * n ^ x) := by ring
        _ = (3 * n) ^ x + 4 ^ y * n ^ y := by
            rw [mul_pow 3 n x, ← pow_add, show y - x + x = y by omega]
        _ = (3 * n) ^ x + (4 * n) ^ y := by rw [mul_pow 4 n y]
        _ = (5 * n) ^ x := hEq
        _ = 5 ^ x * n ^ x := mul_pow 5 n x
    have hbase : 3 ^ x + 4 ^ y * n ^ (y - x) = 5 ^ x := Nat.mul_right_cancel hnz_pos hpow
    have hmod4 : 3 ^ x % 4 = 1 := by
      have h4y : 4 ∣ 4 ^ y * n ^ (y - x) := dvd_mul_of_dvd_left (dvd_pow_self 4 (by omega)) _
      have h5x : 5 ^ x % 4 = 1 := by rw [Nat.pow_mod]; norm_num
      have hm := congr_arg (· % 4) hbase
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd h4y, add_zero, Nat.mod_mod, h5x] at hm
      exact hm
    have hx_even : Even x := by
      rcases Nat.even_or_odd x with h | ⟨u, hx_odd⟩
      · exact h
      · exfalso
        have h3pow : 3 ^ (2 * u + 1) % 4 = 3 := by
          rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
          norm_num
        rw [hx_odd, h3pow] at hmod4
        exact absurd hmod4 (by decide)
    rcases hx_even with ⟨u, rfl⟩
    rw [show u + u = 2 * u by omega] at hbase hxy hx3
    have hsub : 4 ^ y * n ^ (y - 2 * u) = 5 ^ (2 * u) - 3 ^ (2 * u) := by omega
    have h2_2y : 2 ^ (2 * y) ∣ 5 ^ (2 * u) - 3 ^ (2 * u) := by
      rw [← hsub]
      refine dvd_mul_of_dvd_left ?_ _
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
    have hle_exp : 2 * 1 + 2 + u ≤ 2 * y := by omega
    have hdvd_bad : 2 ^ (2 * 1 + 2 + u) ∣ (4 ^ 1 + 1) ^ (2 * u) - (4 ^ 1 - 1) ^ (2 * u) := by
      simpa using dvd_trans (Nat.pow_dvd_pow 2 hle_exp) h2_2y
    exact two_pow_k_add_one_sq_sub_mul_add_two_valuation (by decide : 1 ≤ 1) u (by omega) hdvd_bad
  · exfalso
    have hnz_pos : 0 < n ^ y := pow_pos hn1 y
    have hpow : (3 ^ x * n ^ (x - y) + 4 ^ y) * n ^ y = 5 ^ y * n ^ y := by
      calc (3 ^ x * n ^ (x - y) + 4 ^ y) * n ^ y
          = 3 ^ x * (n ^ (x - y) * n ^ y) + 4 ^ y * n ^ y := by ring
        _ = 3 ^ x * n ^ x + (4 * n) ^ y := by
            rw [← pow_add, show x - y + y = x by omega, mul_pow 4 n y]
        _ = (3 * n) ^ x + (4 * n) ^ y := by rw [mul_pow 3 n x]
        _ = (5 * n) ^ y := hEq
        _ = 5 ^ y * n ^ y := mul_pow 5 n y
    have hbase : 3 ^ x * n ^ (x - y) + 4 ^ y = 5 ^ y := Nat.mul_right_cancel hnz_pos hpow
    have h3x_dvd : 3 ^ x ∣ 5 ^ y - 4 ^ y := ⟨n ^ (x - y), by omega⟩
    rcases Nat.even_or_odd y with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · rw [show w + w = 2 * w by omega] at h3x_dvd hy3 hyx
      have h3_2w : 3 ^ (w + 2) ∣ 25 ^ w - 16 ^ w := by
        have hle_exp : w + 2 ≤ x := by omega
        have h1 : 3 ^ (w + 2) ∣ 3 ^ x := Nat.pow_dvd_pow 3 hle_exp
        have h2 := dvd_trans h1 h3x_dvd
        simpa [show 5 ^ (2 * w) = 25 ^ w by rw [pow_mul]; norm_num,
               show 4 ^ (2 * w) = 16 ^ w by rw [pow_mul]; norm_num] using h2
      exact three_pow_not_dvd_25_sub_16 w (by omega) h3_2w
    · have h3_1 : 3 ∣ 5 ^ (2 * w + 1) - 4 ^ (2 * w + 1) :=
        dvd_trans (show 3 ^ 1 ∣ 3 ^ x from Nat.pow_dvd_pow 3 (by omega : 1 ≤ x)) h3x_dvd
      have h5_mod : 5 ^ (2 * w + 1) % 3 = 2 := by
        rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
        norm_num
      have h4_mod : 4 ^ (2 * w + 1) % 3 = 1 := by
        rw [Nat.pow_mod]; norm_num
      have hle_pow : 4 ^ (2 * w + 1) ≤ 5 ^ (2 * w + 1) := Nat.pow_le_pow_left (by decide) _
      omega

/-- **Scaled Lu Infinite Family Constraints (`n ≥ 1`)**:
For Lu's infinite family `(4^k - 1, 2^{k+1}, 4^k + 1)` (`k ≥ 1`) with any `n ≥ 1` (even or odd)
having a prime factor `p ∣ n` not dividing `(4^k - 1) * 2 * (4^k + 1)`:
- `x = z < y` is unconditionally impossible;
- every non-`(2, 2, 2)` solution must satisfy `y = z`, `Even y`, and `4 ≤ y < x`. -/
theorem jesmanowicz_lu_family_scaled_constraints {k n x y z : ℕ}
    (hk1 : 1 ≤ k) (hn1 : 1 ≤ n)
    (hp_exists : ∃ p : ℕ, Nat.Prime p ∧ p ∣ n ∧
      ¬ (p ∣ 4 ^ k - 1) ∧ ¬ (p ∣ 2 ^ (k + 1)) ∧ ¬ (p ∣ 4 ^ k + 1))
    (hx1 : 1 ≤ x) (hy1 : 1 ≤ y) (hz1 : 1 ≤ z)
    (hEq : ((4 ^ k - 1) * n) ^ x + (2 ^ (k + 1) * n) ^ y = ((4 ^ k + 1) * n) ^ z) :
    (x = 2 ∧ y = 2 ∧ z = 2) ∨ (y = z ∧ Even y ∧ 4 ≤ y ∧ y < x) := by
  have hprim := lu_family_primitivePythagorean hk1
  rcases scaled_prime_not_dvd_abc_cases hprim.1 hn1 hx1 hy1 hz1 hp_exists hEq with
    h222 | ⟨rfl, hx3, hxy⟩ | ⟨rfl, hy3, hyx⟩
  · exact Or.inl h222
  · exfalso
    have hnz_pos : 0 < n ^ x := pow_pos hn1 x
    have hpow : ((4 ^ k - 1) ^ x + (2 ^ (k + 1)) ^ y * n ^ (y - x)) * n ^ x =
        (4 ^ k + 1) ^ x * n ^ x := by
      calc ((4 ^ k - 1) ^ x + (2 ^ (k + 1)) ^ y * n ^ (y - x)) * n ^ x
          = (4 ^ k - 1) ^ x * n ^ x + (2 ^ (k + 1)) ^ y * (n ^ (y - x) * n ^ x) := by ring
        _ = ((4 ^ k - 1) * n) ^ x + (2 ^ (k + 1) * n) ^ y := by
            rw [mul_pow (4 ^ k - 1) n x, ← pow_add, show y - x + x = y by omega,
              mul_pow (2 ^ (k + 1)) n y]
        _ = ((4 ^ k + 1) * n) ^ x := hEq
        _ = (4 ^ k + 1) ^ x * n ^ x := mul_pow _ _ _
    have hbase : (4 ^ k - 1) ^ x + (2 ^ (k + 1)) ^ y * n ^ (y - x) = (4 ^ k + 1) ^ x :=
      Nat.mul_right_cancel hnz_pos hpow
    have h4k_split : 4 ^ k = 4 * 4 ^ (k - 1) := by
      rw [← pow_succ', show k - 1 + 1 = k by omega]
    have h4k_sub_pos : 1 ≤ 4 ^ (k - 1) := Nat.one_le_pow (k - 1) 4 (by decide)
    have ha4 : (4 ^ k - 1) % 4 = 3 := by omega
    have hc4 : (4 ^ k + 1) % 4 = 1 := by omega
    have hmod4 : (4 ^ k - 1) ^ x % 4 = 1 := by
      have hby_4 : 4 ∣ (2 ^ (k + 1)) ^ y * n ^ (y - x) := by
        refine dvd_mul_of_dvd_left ?_ _
        have h2y_ge : 2 ≤ (k + 1) * y := by nlinarith only [hk1, hy1]
        rw [← pow_mul]
        calc 4 = 2 ^ 2 := by decide
          _ ∣ 2 ^ ((k + 1) * y) := Nat.pow_dvd_pow 2 h2y_ge
      have hcx : (4 ^ k + 1) ^ x % 4 = 1 := by rw [Nat.pow_mod, hc4, Nat.one_pow]
      have hm := congr_arg (· % 4) hbase
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hby_4, add_zero, Nat.mod_mod, hcx] at hm
      exact hm
    have hx_even : Even x := by
      rcases Nat.even_or_odd x with h | ⟨u, hx_odd⟩
      · exact h
      · exfalso
        have hsq_mod : (4 ^ k - 1) ^ 2 % 4 = 1 := by rw [Nat.pow_mod, ha4]
        have hpow_3 : (4 ^ k - 1) ^ (2 * u + 1) % 4 = 3 := by
          rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, hsq_mod, Nat.one_pow, ha4]
        rw [hx_odd, hpow_3] at hmod4
        exact absurd hmod4 (by decide)
    rcases hx_even with ⟨u, rfl⟩
    rw [show u + u = 2 * u by omega] at hbase hxy hx3
    have hsub : (2 ^ (k + 1)) ^ y * n ^ (y - 2 * u) =
        (4 ^ k + 1) ^ (2 * u) - (4 ^ k - 1) ^ (2 * u) := by omega
    have h2_ky : 2 ^ ((k + 1) * y) ∣ (4 ^ k + 1) ^ (2 * u) - (4 ^ k - 1) ^ (2 * u) := by
      rw [← hsub, ← pow_mul]
      exact dvd_mul_of_dvd_left (dvd_refl _) _
    have hle_exp : 2 * k + 2 + u ≤ (k + 1) * y := by
      have h1 : (k + 1) * (2 * u + 1) ≤ (k + 1) * y := Nat.mul_le_mul_left (k + 1) (by omega)
      nlinarith only [hk1, hx3, h1]
    have hdvd_bad : 2 ^ (2 * k + 2 + u) ∣ (4 ^ k + 1) ^ (2 * u) - (4 ^ k - 1) ^ (2 * u) :=
      dvd_trans (Nat.pow_dvd_pow 2 hle_exp) h2_ky
    exact two_pow_k_add_one_sq_sub_mul_add_two_valuation hk1 u (by omega) hdvd_bad
  · right
    have hnz_pos : 0 < n ^ y := pow_pos hn1 y
    have hpow : ((4 ^ k - 1) ^ x * n ^ (x - y) + (2 ^ (k + 1)) ^ y) * n ^ y =
        (4 ^ k + 1) ^ y * n ^ y := by
      calc ((4 ^ k - 1) ^ x * n ^ (x - y) + (2 ^ (k + 1)) ^ y) * n ^ y
          = (4 ^ k - 1) ^ x * (n ^ (x - y) * n ^ y) + (2 ^ (k + 1)) ^ y * n ^ y := by ring
        _ = ((4 ^ k - 1) * n) ^ x + (2 ^ (k + 1) * n) ^ y := by
            rw [← pow_add, show x - y + y = x by omega, mul_pow (4 ^ k - 1) n x,
              mul_pow (2 ^ (k + 1)) n y]
        _ = ((4 ^ k + 1) * n) ^ y := hEq
        _ = (4 ^ k + 1) ^ y * n ^ y := mul_pow _ _ _
    have hbase : (4 ^ k - 1) ^ x * n ^ (x - y) + (2 ^ (k + 1)) ^ y = (4 ^ k + 1) ^ y :=
      Nat.mul_right_cancel hnz_pos hpow
    have hy_even : Even y := by
      by_contra hy_odd
      have hy_odd' : Odd y := Nat.not_even_iff_odd.1 hy_odd
      rcases hy_odd' with ⟨w, rfl⟩
      have hdvd_2k1 : (2 ^ k + 1 : ℤ) ∣
          ((4 ^ k + 1 : ℤ) ^ (2 * w + 1) - (2 ^ (k + 1) : ℤ) ^ (2 * w + 1)) := by
        have h4k1 : 2 ^ k + 1 ∣ 4 ^ k - 1 := by
          refine ⟨2 ^ k - 1, ?_⟩
          have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
          have h4k_sq : 4 ^ k - 1 = (2 ^ k) ^ 2 - 1 ^ 2 := by
            rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, mul_comm 2 k, pow_mul]
            rfl
          rw [h4k_sq, nat_sq_sub_sq h1]
        have h_a_dvd : 4 ^ k - 1 ∣ (4 ^ k + 1) ^ (2 * w + 1) - (2 ^ (k + 1)) ^ (2 * w + 1) := by
          refine ⟨(4 ^ k - 1) ^ (x - 1) * n ^ (x - (2 * w + 1)), ?_⟩
          have h1 : (4 ^ k - 1) ^ x = (4 ^ k - 1) * (4 ^ k - 1) ^ (x - 1) := by
            rw [← pow_succ', show x - 1 + 1 = x by omega]
          rw [h1, mul_assoc] at hbase
          omega
        have h_n_dvd := dvd_trans h4k1 h_a_dvd
        have hle_bc : (2 ^ (k + 1)) ^ (2 * w + 1) ≤ (4 ^ k + 1) ^ (2 * w + 1) := by
          have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
          have h2k : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
          have h4k : 4 ^ k = 2 ^ k * 2 ^ k := by
            rw [show (4 : ℕ) = 2 * 2 by decide, mul_pow]
          have hle_base : 2 ^ (k + 1) ≤ 4 ^ k + 1 := by nlinarith only [h1, h2k, h4k]
          exact Nat.pow_le_pow_left hle_base _
        have hz := Int.natCast_dvd_natCast.2 h_n_dvd
        rw [Nat.cast_sub hle_bc] at hz
        simpa using hz
      have hc_mod : ((4 ^ k + 1 : ℤ)) ≡ (2 : ℤ) [ZMOD (2 ^ k + 1 : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        refine ⟨-((2 : ℤ) ^ k - 1), ?_⟩
        have h4 : (4 : ℤ) ^ k = ((2 : ℤ) ^ k) ^ 2 := by
          rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 k, pow_mul]
        rw [h4]
        ring
      have hb_mod : ((2 ^ (k + 1) : ℤ)) ≡ (-2 : ℤ) [ZMOD (2 ^ k + 1 : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        refine ⟨-2, ?_⟩
        rw [pow_succ']
        ring
      have hdiff_mod := (hc_mod.pow (2 * w + 1)).sub (hb_mod.pow (2 * w + 1))
      have hpow_neg : (-2 : ℤ) ^ (2 * w + 1) = -((2 : ℤ) ^ (2 * w + 1)) := by
        rw [pow_add, pow_one, pow_mul, show (-2 : ℤ) ^ 2 = (2 : ℤ) ^ 2 by norm_num, ← pow_mul]
        ring
      rw [hpow_neg] at hdiff_mod
      have hmod0 : ((4 ^ k + 1 : ℤ) ^ (2 * w + 1) - (2 ^ (k + 1) : ℤ) ^ (2 * w + 1)) ≡
          0 [ZMOD (2 ^ k + 1 : ℤ)] := Int.modEq_zero_iff_dvd.2 hdvd_2k1
      have hdvd_pow2 : (2 ^ k + 1 : ℤ) ∣ (2 : ℤ) ^ (2 * w + 2) := by
        have h1 := hdiff_mod.symm.trans hmod0
        have hsimp : (2 : ℤ) ^ (2 * w + 1) - -((2 : ℤ) ^ (2 * w + 1)) = (2 : ℤ) ^ (2 * w + 2) := by
          rw [pow_succ]; ring
        rw [hsimp] at h1
        exact Int.modEq_zero_iff_dvd.1 h1
      have hdvd_nat : 2 ^ k + 1 ∣ 2 ^ (2 * w + 2) := by
        have hdvd_z' : ((2 ^ k + 1 : ℕ) : ℤ) ∣ ((2 ^ (2 * w + 2) : ℕ) : ℤ) := by
          push_cast
          exact hdvd_pow2
        exact Int.natCast_dvd_natCast.1 hdvd_z'
      have hcop : Nat.Coprime (2 ^ k + 1) (2 ^ (2 * w + 2)) := by
        refine Nat.Coprime.pow_right _ ?_
        rw [Nat.coprime_two_right]
        have h2k_even : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
        rcases h2k_even with ⟨m, hm⟩
        exact ⟨m, by omega⟩
      have hle1 : 2 ^ k + 1 ∣ 1 :=
        hcop.dvd_of_dvd_mul_right (show 2 ^ k + 1 ∣ 1 * 2 ^ (2 * w + 2) by simpa using hdvd_nat)
      have h2k_ge2 : 2 ≤ 2 ^ k := by
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk1
        simpa using this
      have := Nat.le_of_dvd (by decide) hle1
      omega
    exact ⟨rfl, hy_even, by rcases hy_even with ⟨w, rfl⟩; omega, hyx⟩

end TruthMines.JesmanowiczPythagorean
