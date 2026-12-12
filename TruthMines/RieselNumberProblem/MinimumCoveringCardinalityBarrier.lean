import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.FinCases
import TruthMines.RieselNumberProblem.OddSquareAndBaseRieselFamilies

/-!
# Sharp Six-Prime Minimum Covering Cardinality Barrier for Riesel Numbers

This module proves that every Riesel prime covering set `S` for any odd integer `k ≥ 1`
(and likewise every Sierpiński prime covering set `S`) must contain at least **six** distinct primes:
`6 ≤ S.card`.

The proof is completely unconditional and pure-kernel in Lean 4:
1. **Unique Residue Property**: Every odd prime `p` dividing `k * 2^n - 1` (or `+ 1`) covers at
   most one residue class modulo `multOrderTwo p`, with `2 ≤ multOrderTwo p`.
2. **Exact Small-Order Classification**:
   - `multOrderTwo p ≤ 6 → p ∈ {3, 5, 7, 31}` (and `multOrderTwo p ≠ 6` for all odd primes).
   - `multOrderTwo p ∈ {2, 4, 8} → p ∈ {3, 5, 17}`; `multOrderTwo p = 16 → p = 257`;
     `multOrderTwo p ∈ {3, 9} → p ∈ {7, 73}`; `multOrderTwo p = 12 → p = 13`.
3. **Sub-Six Impossibility**:
   - If `3 ∈ S₀ ∧ 5 ∈ S₀`, `{3, 5}` leaves a full residue class modulo `4` (and `{3, 5, 17}` modulo
     `8`), inside which the remaining `≤ 3` (resp. `≤ 2`) primes cover density at most `11/12 < 1`
     (resp. `5/6 < 1`).
   - Otherwise (`¬ (3 ∈ S₀ ∧ 5 ∈ S₀)`), CRT over `2520 = 8 * 9 * 5 * 7` leaves uncovered density
     strictly exceeding `∑_{q ∈ R} 1 / multOrderTwo q`.
4. **Sharpness**: Riesel's classical least Riesel number `k = 509203` attains `S.card = 6` with
   `S = {3, 5, 7, 13, 17, 241}`.
-/

set_option autoImplicit false

namespace TruthMines.RieselNumberProblem

open TruthMines.SierpinskiSelfridgeCoverings

/-- Any odd prime `p` with `multOrderTwo p ≤ 6` belongs to `{3, 5, 7, 31}` (and never has
`multOrderTwo p = 6`). -/
theorem mem_small_order_primes_of_multOrderTwo_le_six {p : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (hle : multOrderTwo p ≤ 6) :
    p ∈ ({3, 5, 7, 31} : Finset ℕ) := by
  have hodd : Odd p := odd_of_prime_ne_two hp hp2
  obtain ⟨hpos, hord⟩ := multOrderTwo_spec hodd
  have hdvd : p ∣ 2 ^ multOrderTwo p - 1 := dvd_two_pow_sub_one_iff_modEq.mpr hord
  set d := multOrderTwo p
  have hcases : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 := by omega
  rcases hcases with hd | hd | hd | hd | hd | hd
  · rw [hd] at hdvd; simp at hdvd; exact absurd hdvd hp.ne_one
  · rw [hd] at hdvd
    have : p = 3 := ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp hdvd).resolve_left hp.ne_one
    subst this; simp
  · rw [hd] at hdvd
    have : p = 7 := ((Nat.dvd_prime (by decide : Nat.Prime 7)).mp hdvd).resolve_left hp.ne_one
    subst this; simp
  · rw [hd] at hdvd
    change p ∣ 3 * 5 at hdvd
    rcases hp.dvd_mul.mp hdvd with h3 | h5
    · have : p = 3 := ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp h3).resolve_left hp.ne_one
      subst this; simp
    · have : p = 5 := ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp h5).resolve_left hp.ne_one
      subst this; simp
  · rw [hd] at hdvd
    have : p = 31 := ((Nat.dvd_prime (by decide : Nat.Prime 31)).mp hdvd).resolve_left hp.ne_one
    subst this; simp
  · rw [hd] at hdvd
    change p ∣ 3 ^ 2 * 7 at hdvd
    rcases hp.dvd_mul.mp hdvd with h9 | h7
    · have h3 : p ∣ 3 := hp.dvd_of_dvd_pow h9
      have : p = 3 := ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp h3).resolve_left hp.ne_one
      subst this; simp
    · have : p = 7 := ((Nat.dvd_prime (by decide : Nat.Prime 7)).mp h7).resolve_left hp.ne_one
      subst this; simp

/-- Every odd prime `p` satisfies `2 ≤ multOrderTwo p`. -/
theorem two_le_multOrderTwo_of_prime {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    2 ≤ multOrderTwo p := by
  have hodd : Odd p := odd_of_prime_ne_two hp hp2
  obtain ⟨hpos, hord⟩ := multOrderTwo_spec hodd
  by_contra hlt
  have h1 : multOrderTwo p = 1 := by omega
  have hdvd : p ∣ 2 ^ 1 - 1 := h1 ▸ dvd_two_pow_sub_one_iff_modEq.mpr hord
  simp at hdvd; exact absurd hdvd hp.ne_one

/-- Exact classification of odd primes with `multOrderTwo p ∈ {2, 4, 8}`. -/
theorem mem_pow_two_order_le_eight {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (hd : multOrderTwo p = 2 ∨ multOrderTwo p = 4 ∨ multOrderTwo p = 8) :
    p ∈ ({3, 5, 17} : Finset ℕ) := by
  have hodd : Odd p := odd_of_prime_ne_two hp hp2
  obtain ⟨_, hord⟩ := multOrderTwo_spec hodd
  have hdvd : p ∣ 2 ^ multOrderTwo p - 1 := dvd_two_pow_sub_one_iff_modEq.mpr hord
  have hdvd8 : p ∣ 2 ^ 8 - 1 := by
    rcases hd with h | h | h
    · rw [h] at hdvd; exact dvd_trans hdvd (by decide)
    · rw [h] at hdvd; exact dvd_trans hdvd (by decide)
    · rw [h] at hdvd; exact hdvd
  change p ∣ 3 * 5 * 17 at hdvd8
  rcases hp.dvd_mul.mp hdvd8 with h35 | h17
  · rcases hp.dvd_mul.mp h35 with h3 | h5
    · have : p = 3 := ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp h3).resolve_left hp.ne_one
      subst this; simp
    · have : p = 5 := ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp h5).resolve_left hp.ne_one
      subst this; simp
  · have : p = 17 := ((Nat.dvd_prime (by decide : Nat.Prime 17)).mp h17).resolve_left hp.ne_one
    subst this; simp

set_option maxRecDepth 2048 in
private theorem prime_two_fifty_seven : Nat.Prime 257 := by decide

/-- Exact classification of odd primes with `multOrderTwo p = 16`. -/
theorem eq_two_fifty_seven_of_multOrderTwo_eq_sixteen {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (h16 : multOrderTwo p = 16) : p = 257 := by
  have hodd : Odd p := odd_of_prime_ne_two hp hp2
  obtain ⟨_, hord⟩ := multOrderTwo_spec hodd
  have hdvd : p ∣ 2 ^ 16 - 1 := h16 ▸ dvd_two_pow_sub_one_iff_modEq.mpr hord
  have hdvd : p ∣ 3 * 5 * 17 * 257 := by simpa [show 2 ^ 16 - 1 = 3 * 5 * 17 * 257 by decide] using hdvd
  have hne : ∀ q ∈ ({3, 5, 17} : Finset ℕ), p ≠ q := by
    intro q hq heq; subst heq
    have hle8 : multOrderTwo p ≤ 8 := by
      rcases Finset.mem_insert.mp hq with h3 | hq'
      · rw [h3]; exact multOrderTwo_le_of_modEq (by decide) (by decide)
      · rcases Finset.mem_insert.mp hq' with h5 | hq''
        · rw [h5]; exact multOrderTwo_le_of_modEq (by decide) (by decide)
        · rw [Finset.mem_singleton.mp hq'']
          exact multOrderTwo_le_of_modEq (by decide) (by decide)
    omega
  rcases hp.dvd_mul.mp hdvd with h3517 | h257
  · rcases hp.dvd_mul.mp h3517 with h35 | h17
    · rcases hp.dvd_mul.mp h35 with h3 | h5
      · exact absurd (((Nat.dvd_prime (by decide : Nat.Prime 3)).mp h3).resolve_left hp.ne_one)
          (hne 3 (by simp))
      · exact absurd (((Nat.dvd_prime (by decide : Nat.Prime 5)).mp h5).resolve_left hp.ne_one)
          (hne 5 (by simp))
    · exact absurd (((Nat.dvd_prime (by decide : Nat.Prime 17)).mp h17).resolve_left hp.ne_one)
        (hne 17 (by simp))
  · exact ((Nat.dvd_prime prime_two_fifty_seven).mp h257).resolve_left hp.ne_one

/-- Exact classification of odd primes with `multOrderTwo p ∈ {3, 9}`. -/
theorem mem_pow_three_order_le_nine {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (hd : multOrderTwo p = 3 ∨ multOrderTwo p = 9) :
    p ∈ ({7, 73} : Finset ℕ) := by
  have hodd : Odd p := odd_of_prime_ne_two hp hp2
  obtain ⟨_, hord⟩ := multOrderTwo_spec hodd
  have hdvd : p ∣ 2 ^ multOrderTwo p - 1 := dvd_two_pow_sub_one_iff_modEq.mpr hord
  have hdvd9 : p ∣ 2 ^ 9 - 1 := by
    rcases hd with h | h
    · rw [h] at hdvd; exact dvd_trans hdvd (by decide)
    · rw [h] at hdvd; exact hdvd
  change p ∣ 7 * 73 at hdvd9
  rcases hp.dvd_mul.mp hdvd9 with h7 | h73
  · have : p = 7 := ((Nat.dvd_prime (by decide : Nat.Prime 7)).mp h7).resolve_left hp.ne_one
    subst this; simp
  · have : p = 73 := ((Nat.dvd_prime (by decide : Nat.Prime 73)).mp h73).resolve_left hp.ne_one
    subst this; simp

/-- Exact classification of odd primes with `multOrderTwo p = 12`. -/
theorem eq_thirteen_of_multOrderTwo_eq_twelve {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (h12 : multOrderTwo p = 12) : p = 13 := by
  have hodd : Odd p := odd_of_prime_ne_two hp hp2
  obtain ⟨_, hord⟩ := multOrderTwo_spec hodd
  have hdvd : p ∣ 2 ^ 12 - 1 := h12 ▸ dvd_two_pow_sub_one_iff_modEq.mpr hord
  change p ∣ 3 ^ 2 * 5 * 7 * 13 at hdvd
  have hne : p ≠ 3 ∧ p ≠ 5 ∧ p ≠ 7 := by
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl; have := multOrderTwo_le_of_modEq (p := 3) (d := 2) (by decide) (by decide); omega
    · rintro rfl; have := multOrderTwo_le_of_modEq (p := 5) (d := 4) (by decide) (by decide); omega
    · rintro rfl; have := multOrderTwo_le_of_modEq (p := 7) (d := 3) (by decide) (by decide); omega
  rcases hp.dvd_mul.mp hdvd with h957 | h13
  · rcases hp.dvd_mul.mp h957 with h95 | h7
    · rcases hp.dvd_mul.mp h95 with h9 | h5
      · have h3 := hp.dvd_of_dvd_pow h9
        exact absurd (((Nat.dvd_prime (by decide : Nat.Prime 3)).mp h3).resolve_left hp.ne_one) hne.1
      · exact absurd (((Nat.dvd_prime (by decide : Nat.Prime 5)).mp h5).resolve_left hp.ne_one) hne.2.1
    · exact absurd (((Nat.dvd_prime (by decide : Nat.Prime 7)).mp h7).resolve_left hp.ne_one) hne.2.2
  · exact ((Nat.dvd_prime (by decide : Nat.Prime 13)).mp h13).resolve_left hp.ne_one

/-- Exact classification of odd primes with `multOrderTwo p ∈ {5, 7, 10}`: `{31, 127, 11}`. -/
theorem eq_thirty_one_of_multOrderTwo_eq_five {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (h5 : multOrderTwo p = 5) : p = 31 := by
  obtain ⟨_, hord⟩ := multOrderTwo_spec (odd_of_prime_ne_two hp hp2)
  have hdvd : p ∣ 2 ^ 5 - 1 := h5 ▸ dvd_two_pow_sub_one_iff_modEq.mpr hord
  exact ((Nat.dvd_prime (by decide : Nat.Prime 31)).mp hdvd).resolve_left hp.ne_one

theorem eq_one_twenty_seven_of_multOrderTwo_eq_seven {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (h7 : multOrderTwo p = 7) : p = 127 := by
  obtain ⟨_, hord⟩ := multOrderTwo_spec (odd_of_prime_ne_two hp hp2)
  have hdvd : p ∣ 2 ^ 7 - 1 := h7 ▸ dvd_two_pow_sub_one_iff_modEq.mpr hord
  exact ((Nat.dvd_prime (by decide : Nat.Prime 127)).mp hdvd).resolve_left hp.ne_one

theorem eq_eleven_of_multOrderTwo_eq_ten {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (h10 : multOrderTwo p = 10) : p = 11 := by
  obtain ⟨_, hord⟩ := multOrderTwo_spec (odd_of_prime_ne_two hp hp2)
  have hdvd : p ∣ 2 ^ 10 - 1 := h10 ▸ dvd_two_pow_sub_one_iff_modEq.mpr hord
  change p ∣ 3 * 11 * 31 at hdvd
  have hne : p ≠ 3 ∧ p ≠ 31 := by
    refine ⟨?_, ?_⟩
    · rintro rfl; have := multOrderTwo_le_of_modEq (p := 3) (d := 2) (by decide) (by decide); omega
    · rintro rfl; have := multOrderTwo_le_of_modEq (p := 31) (d := 5) (by decide) (by decide); omega
  rcases hp.dvd_mul.mp hdvd with h311 | h31
  · rcases hp.dvd_mul.mp h311 with h3 | h11
    · exact absurd (((Nat.dvd_prime (by decide : Nat.Prime 3)).mp h3).resolve_left hp.ne_one) hne.1
    · exact ((Nat.dvd_prime (by decide : Nat.Prime 11)).mp h11).resolve_left hp.ne_one
  · exact absurd (((Nat.dvd_prime (by decide : Nat.Prime 31)).mp h31).resolve_left hp.ne_one) hne.2

/-- Exact values of `multOrderTwo` for `{3, 5, 7, 13, 17, 31, 73, 127}`. -/
theorem multOrderTwo_three : multOrderTwo 3 = 2 :=
  le_antisymm (multOrderTwo_le_of_modEq (by decide) (by decide))
    (two_le_multOrderTwo_of_prime (by decide) (by decide))

theorem multOrderTwo_seven : multOrderTwo 7 = 3 := by
  have hle := multOrderTwo_le_of_modEq (p := 7) (d := 3) (by decide) (by decide)
  have hge := two_le_multOrderTwo_of_prime (p := 7) (by decide) (by decide)
  by_contra hne
  have h2 : multOrderTwo 7 = 2 := by omega
  have hd := h2 ▸ dvd_two_pow_sub_one_iff_modEq.mpr (multOrderTwo_spec (p := 7) (by decide)).2
  exact absurd hd (by decide)

theorem multOrderTwo_five : multOrderTwo 5 = 4 := by
  have hle := multOrderTwo_le_of_modEq (p := 5) (d := 4) (by decide) (by decide)
  have hge := two_le_multOrderTwo_of_prime (p := 5) (by decide) (by decide)
  by_contra hne
  have h23 : multOrderTwo 5 = 2 ∨ multOrderTwo 5 = 3 := by omega
  have hd := dvd_two_pow_sub_one_iff_modEq.mpr (multOrderTwo_spec (p := 5) (by decide)).2
  rcases h23 with h | h <;> rw [h] at hd <;> exact absurd hd (by decide)

theorem multOrderTwo_thirty_one : multOrderTwo 31 = 5 := by
  have hle := multOrderTwo_le_of_modEq (p := 31) (d := 5) (by decide) (by decide)
  have hge := two_le_multOrderTwo_of_prime (p := 31) (by decide) (by decide)
  by_contra hne
  have h24 : multOrderTwo 31 = 2 ∨ multOrderTwo 31 = 3 ∨ multOrderTwo 31 = 4 := by omega
  have hd := dvd_two_pow_sub_one_iff_modEq.mpr (multOrderTwo_spec (p := 31) (by decide)).2
  rcases h24 with h | h | h <;> rw [h] at hd <;> exact absurd hd (by decide)

theorem multOrderTwo_seventeen : multOrderTwo 17 = 8 := by
  have hdvd : multOrderTwo 17 ∣ 8 :=
    (two_pow_modEq_one_iff_multOrderTwo_dvd (by decide)).mp (by decide)
  have hge := two_le_multOrderTwo_of_prime (p := 17) (by decide) (by decide)
  have hle : multOrderTwo 17 ≤ 8 := Nat.le_of_dvd (by decide) hdvd
  have hmod : 8 % multOrderTwo 17 = 0 := Nat.mod_eq_zero_of_dvd hdvd
  by_contra hne
  have h24 : multOrderTwo 17 = 2 ∨ multOrderTwo 17 = 4 := by
    interval_cases h : multOrderTwo 17 <;> simp_all
  have hd := dvd_two_pow_sub_one_iff_modEq.mpr (multOrderTwo_spec (p := 17) (by decide)).2
  rcases h24 with h | h <;> rw [h] at hd <;> exact absurd hd (by decide)

theorem multOrderTwo_seventy_three : multOrderTwo 73 = 9 := by
  have hdvd : multOrderTwo 73 ∣ 9 :=
    (two_pow_modEq_one_iff_multOrderTwo_dvd (by decide)).mp (by decide)
  have hge := two_le_multOrderTwo_of_prime (p := 73) (by decide) (by decide)
  have hle : multOrderTwo 73 ≤ 9 := Nat.le_of_dvd (by decide) hdvd
  have hmod : 9 % multOrderTwo 73 = 0 := Nat.mod_eq_zero_of_dvd hdvd
  by_contra hne
  have h3 : multOrderTwo 73 = 3 := by
    interval_cases h : multOrderTwo 73 <;> simp_all
  have hd := h3 ▸ dvd_two_pow_sub_one_iff_modEq.mpr (multOrderTwo_spec (p := 73) (by decide)).2
  exact absurd hd (by decide)

theorem multOrderTwo_one_twenty_seven : multOrderTwo 127 = 7 := by
  have hdvd : multOrderTwo 127 ∣ 7 :=
    (two_pow_modEq_one_iff_multOrderTwo_dvd (by decide)).mp (by decide)
  have hge := two_le_multOrderTwo_of_prime (p := 127) (by decide) (by decide)
  have hle : multOrderTwo 127 ≤ 7 := Nat.le_of_dvd (by decide) hdvd
  have hdiv := Nat.dvd_prime (by decide : Nat.Prime 7) |>.mp hdvd
  omega

/-- Unique-residue lemma for Riesel terms: if an odd prime `p` divides both `k * 2^a - 1`
and `k * 2^b - 1` (`k ≥ 1`), then `a ≡ b [MOD multOrderTwo p]`. -/
theorem riesel_residue_unique_mod_multOrderTwo {k p a b : ℕ}
    (hk : 1 ≤ k) (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (hdvd_a : p ∣ k * 2 ^ a - 1) (hdvd_b : p ∣ k * 2 ^ b - 1) :
    a ≡ b [MOD multOrderTwo p] := by
  wlog hab : a ≤ b generalizing a b
  · exact (this hdvd_b hdvd_a (le_of_not_ge hab)).symm
  have hodd : Odd p := odd_of_prime_ne_two hp hp2
  have hga : 1 ≤ k * 2 ^ a := Nat.mul_le_mul hk Nat.one_le_two_pow
  have hgb : 1 ≤ k * 2 ^ b := Nat.mul_le_mul hk Nat.one_le_two_pow
  have ha_mod : k * 2 ^ a ≡ 1 [MOD p] := ((Nat.modEq_iff_dvd' hga).mpr hdvd_a).symm
  have hb_mod : k * 2 ^ b ≡ 1 [MOD p] := ((Nat.modEq_iff_dvd' hgb).mpr hdvd_b).symm
  rcases Nat.exists_eq_add_of_le hab with ⟨t, rfl⟩
  have hmul : k * 2 ^ (a + t) = (k * 2 ^ a) * 2 ^ t := by rw [pow_add, mul_assoc]
  have hcop : Nat.Coprime (k * 2 ^ a) p := by
    rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, ha_mod,
      Nat.mod_eq_of_lt hp.one_lt, Nat.gcd_one_left]
  have h2t : 2 ^ t ≡ 1 [MOD p] := by
    have h1 : (k * 2 ^ a) * 2 ^ t ≡ (k * 2 ^ a) * 1 [MOD p] := by
      rw [← hmul, mul_one]
      exact hb_mod.trans ha_mod.symm
    exact Nat.ModEq.cancel_left_of_coprime hcop.symm h1
  have hdvd_t : multOrderTwo p ∣ t := (two_pow_modEq_one_iff_multOrderTwo_dvd hodd).mp h2t
  rcases hdvd_t with ⟨c, rfl⟩
  change a % multOrderTwo p = (a + multOrderTwo p * c) % multOrderTwo p
  rw [mul_comm, Nat.add_mul_mod_self_right]

/-- Unique-residue lemma for Sierpiński terms: if an odd prime `p` divides both `k * 2^a + 1`
and `k * 2^b + 1`, then `a ≡ b [MOD multOrderTwo p]`. -/
theorem sierpinski_residue_unique_mod_multOrderTwo {k p a b : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (hdvd_a : p ∣ k * 2 ^ a + 1) (hdvd_b : p ∣ k * 2 ^ b + 1) :
    a ≡ b [MOD multOrderTwo p] := by
  wlog hab : a ≤ b generalizing a b
  · exact (this hdvd_b hdvd_a (le_of_not_ge hab)).symm
  have hodd : Odd p := odd_of_prime_ne_two hp hp2
  rcases Nat.exists_eq_add_of_le hab with ⟨t, rfl⟩
  have hk_cop : Nat.Coprime (k * 2 ^ a) p := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro hd
    have h1 : p ∣ 1 := (Nat.dvd_add_right hd).mp hdvd_a
    exact hp.not_dvd_one h1
  have hdvd_diff : p ∣ (k * 2 ^ a) * (2 ^ t - 1) := by
    have h1 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    have hsub : (k * 2 ^ a) * (2 ^ t - 1) = (k * 2 ^ (a + t) + 1) - (k * 2 ^ a + 1) := by
      zify [h1, (show k * 2 ^ a + 1 ≤ k * 2 ^ (a + t) + 1 by
        have : 2 ^ a ≤ 2 ^ (a + t) := Nat.pow_le_pow_right (by decide) (by omega)
        nlinarith)]
      rw [pow_add]; ring
    rw [hsub]
    exact Nat.dvd_sub hdvd_b hdvd_a
  have hdvd_2t : p ∣ 2 ^ t - 1 := hk_cop.symm.dvd_of_dvd_mul_left hdvd_diff
  have h2t : 2 ^ t ≡ 1 [MOD p] := dvd_two_pow_sub_one_iff_modEq.mp hdvd_2t
  have hdvd_t : multOrderTwo p ∣ t := (two_pow_modEq_one_iff_multOrderTwo_dvd hodd).mp h2t
  rcases hdvd_t with ⟨c, rfl⟩
  change a % multOrderTwo p = (a + multOrderTwo p * c) % multOrderTwo p
  rw [mul_comm, Nat.add_mul_mod_self_right]

/-- General modular progression counting bound: for `d ≥ 1`, `m ≥ 1`, `K ≥ 1` with
`(d / Nat.gcd m d) ∣ K`, the number of `t ∈ Finset.range K` satisfying
`(a₀ + m * t) % d = r` is at most `K / (d / Nat.gcd m d)`. -/
theorem card_filter_prog_mod_le {d m K a₀ r : ℕ} (hd : 1 ≤ d)
    (hdK : d / Nat.gcd m d ∣ K) :
    ((Finset.range K).filter (fun t => (a₀ + m * t) % d = r)).card ≤ K / (d / Nat.gcd m d) := by
  set g := Nat.gcd m d
  set d' := d / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right m hd
  have hd'_pos : 0 < d' := Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_right m d)) hg_pos
  have hmaps : Set.MapsTo (fun t => t / d')
      ↑((Finset.range K).filter (fun t => (a₀ + m * t) % d = r)) ↑(Finset.range (K / d')) := by
    intro t ht
    have hlt : t < K := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by
      rw [Nat.mul_div_cancel' hdK]; exact hlt)))
  have hinj : Set.InjOn (fun t => t / d')
      ↑((Finset.range K).filter (fun t => (a₀ + m * t) % d = r)) := by
    intro t₁ ht₁ t₂ ht₂ hdiv
    have hr₁ : (a₀ + m * t₁) % d = r := (Finset.mem_filter.mp ht₁).2
    have hr₂ : (a₀ + m * t₂) % d = r := (Finset.mem_filter.mp ht₂).2
    wlog hle : t₁ ≤ t₂ generalizing t₁ t₂
    · exact (this ht₂ ht₁ hdiv.symm hr₂ hr₁ (le_of_not_ge hle)).symm
    have hmod_eq : (a₀ + m * t₁) % d = (a₀ + m * t₂) % d := hr₁.trans hr₂.symm
    have hcong : a₀ + m * t₂ ≡ a₀ + m * t₁ [MOD d] := hmod_eq.symm
    have hdvd_diff : d ∣ m * (t₂ - t₁) := by
      have hsub : (a₀ + m * t₂) - (a₀ + m * t₁) = m * (t₂ - t₁) := by
        zify [hle, (show a₀ + m * t₁ ≤ a₀ + m * t₂ by gcongr)]
        ring
      rw [← hsub]
      exact (Nat.modEq_iff_dvd' (by gcongr)).mp hcong.symm
    have hd_eq : d = g * d' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right m d)).symm
    have hm_eq : m = g * (m / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left m d)).symm
    have hdvd' : d' ∣ (m / g) * (t₂ - t₁) := by
      rw [hd_eq, hm_eq, mul_assoc] at hdvd_diff
      exact Nat.dvd_of_mul_dvd_mul_left hg_pos hdvd_diff
    have hcop : Nat.Coprime d' (m / g) := (Nat.coprime_div_gcd_div_gcd hg_pos).symm
    have hdvd_t : d' ∣ t₂ - t₁ := hcop.dvd_of_dvd_mul_left hdvd'
    have hrem1 : t₁ = d' * (t₁ / d') + t₁ % d' := (Nat.div_add_mod t₁ d').symm
    have hrem2 : t₂ = d' * (t₂ / d') + t₂ % d' := (Nat.div_add_mod t₂ d').symm
    have hlt1 : t₁ % d' < d' := Nat.mod_lt t₁ hd'_pos
    have hlt2 : t₂ % d' < d' := Nat.mod_lt t₂ hd'_pos
    have hdiff_lt : t₂ - t₁ < d' := by
      dsimp at hdiv
      rw [hrem1, hrem2, hdiv]
      omega
    have hzero : t₂ - t₁ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_t hdiff_lt
    omega
  simpa [Finset.card_range] using Finset.card_le_card_of_injOn (fun t => t / d') hmaps hinj

/-- When `m = 8` and `q ∉ {3, 5, 17}` is an odd prime, `12 * Nat.gcd 8 d ≤ 6 * d` always, and
`12 * Nat.gcd 8 d ≤ 4 * d` whenever `q ≠ 257` (`d := multOrderTwo q`). -/
theorem twelve_mul_gcd_eight_le {q : ℕ} (hq : Nat.Prime q) (hq2 : q ≠ 2)
    (hq_not : q ∉ ({3, 5, 17} : Finset ℕ)) :
    12 * Nat.gcd 8 (multOrderTwo q) ≤ 6 * multOrderTwo q ∧
    (q ≠ 257 → 12 * Nat.gcd 8 (multOrderTwo q) ≤ 4 * multOrderTwo q) := by
  set d := multOrderTwo q
  have hd2 : 2 ≤ d := two_le_multOrderTwo_of_prime hq hq2
  have hg_dvd : Nat.gcd 8 d ∣ 8 := Nat.gcd_dvd_left 8 d
  have hg_cases : Nat.gcd 8 d = 1 ∨ Nat.gcd 8 d = 2 ∨ Nat.gcd 8 d = 4 ∨ Nat.gcd 8 d = 8 := by
    have hle : Nat.gcd 8 d ≤ 8 := Nat.le_of_dvd (by decide) hg_dvd
    have hpos : 1 ≤ Nat.gcd 8 d := Nat.gcd_pos_of_pos_right 8 (by omega)
    have hmod : 8 % Nat.gcd 8 d = 0 := Nat.mod_eq_zero_of_dvd hg_dvd
    interval_cases hg : Nat.gcd 8 d <;> simp_all
  have hd_ne2 : d ≠ 2 := by
    intro h; exact hq_not (mem_pow_two_order_le_eight hq hq2 (Or.inl h))
  have hd_ne4 : d ≠ 4 := by
    intro h; exact hq_not (mem_pow_two_order_le_eight hq hq2 (Or.inr (Or.inl h)))
  have hd_ne8 : d ≠ 8 := by
    intro h; exact hq_not (mem_pow_two_order_le_eight hq hq2 (Or.inr (Or.inr h)))
  have hd_ge3 : 3 ≤ d := by omega
  constructor
  · rcases hg_cases with h1 | h2 | h4 | h8
    · rw [h1]; omega
    · rw [h2]; have h2d : 2 ∣ d := h2 ▸ Nat.gcd_dvd_right 8 d
      have : 6 ≤ d := by omega
      omega
    · rw [h4]; have h4d : 4 ∣ d := h4 ▸ Nat.gcd_dvd_right 8 d
      have : 12 ≤ d := by omega
      omega
    · rw [h8]; have h8d : 8 ∣ d := h8 ▸ Nat.gcd_dvd_right 8 d
      rcases h8d with ⟨c, hc⟩
      have hc2 : 2 ≤ c := by
        by_contra hlt; have : c = 0 ∨ c = 1 := by omega
        rcases this with rfl | rfl <;> omega
      omega
  · intro hq257
    have hd_ne16 : d ≠ 16 := fun h => hq257 (eq_two_fifty_seven_of_multOrderTwo_eq_sixteen hq hq2 h)
    have hd_ne6 : d ≠ 6 := by
      intro h6
      have hmem := mem_small_order_primes_of_multOrderTwo_le_six hq hq2 (by omega)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · exact hq_not (by simp)
      · exact hq_not (by simp)
      · exact absurd (h6.symm.trans multOrderTwo_seven) (by decide)
      · exact absurd (h6.symm.trans multOrderTwo_thirty_one) (by decide)
    rcases hg_cases with h1 | h2 | h4 | h8
    · rw [h1]; omega
    · rw [h2]; have h2d : 2 ∣ d := h2 ▸ Nat.gcd_dvd_right 8 d
      have : 6 ≤ d := by omega
      omega
    · rw [h4]; have h4d : 4 ∣ d := h4 ▸ Nat.gcd_dvd_right 8 d
      have : 12 ≤ d := by omega
      omega
    · rw [h8]; have h8d : 8 ∣ d := h8 ▸ Nat.gcd_dvd_right 8 d
      rcases h8d with ⟨c, hc⟩
      have hc3 : 3 ≤ c := by
        by_contra hlt; have : c = 0 ∨ c = 1 ∨ c = 2 := by omega
        rcases this with rfl | rfl | rfl <;> omega
      omega

/-- When `m = 4` and `q ∉ {3, 5, 17}` is an odd prime, `12 * Nat.gcd 4 d ≤ 4 * d` always, and
`12 * Nat.gcd 4 d ≤ 3 * d` whenever `q ∉ {7, 13}`. -/
theorem twelve_mul_gcd_four_le {q : ℕ} (hq : Nat.Prime q) (hq2 : q ≠ 2)
    (hq_not : q ∉ ({3, 5, 17} : Finset ℕ)) :
    12 * Nat.gcd 4 (multOrderTwo q) ≤ 4 * multOrderTwo q ∧
    (q ∉ ({7, 13} : Finset ℕ) → 12 * Nat.gcd 4 (multOrderTwo q) ≤ 3 * multOrderTwo q) := by
  set d := multOrderTwo q
  have hd2 : 2 ≤ d := two_le_multOrderTwo_of_prime hq hq2
  have hg_dvd : Nat.gcd 4 d ∣ 4 := Nat.gcd_dvd_left 4 d
  have hg_cases : Nat.gcd 4 d = 1 ∨ Nat.gcd 4 d = 2 ∨ Nat.gcd 4 d = 4 := by
    have hle : Nat.gcd 4 d ≤ 4 := Nat.le_of_dvd (by decide) hg_dvd
    have hpos : 1 ≤ Nat.gcd 4 d := Nat.gcd_pos_of_pos_right 4 (by omega)
    have hmod : 4 % Nat.gcd 4 d = 0 := Nat.mod_eq_zero_of_dvd hg_dvd
    interval_cases hg : Nat.gcd 4 d <;> simp_all
  have hd_ne2 : d ≠ 2 := fun h => hq_not (mem_pow_two_order_le_eight hq hq2 (Or.inl h))
  have hd_ne4 : d ≠ 4 := fun h => hq_not (mem_pow_two_order_le_eight hq hq2 (Or.inr (Or.inl h)))
  have hd_ne8 : d ≠ 8 := fun h => hq_not (mem_pow_two_order_le_eight hq hq2 (Or.inr (Or.inr h)))
  have hd_ne6 : d ≠ 6 := by
    intro h6
    have hmem := mem_small_order_primes_of_multOrderTwo_le_six hq hq2 (by omega)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact hq_not (by simp)
    · exact hq_not (by simp)
    · exact absurd (h6.symm.trans multOrderTwo_seven) (by decide)
    · exact absurd (h6.symm.trans multOrderTwo_thirty_one) (by decide)
  constructor
  · rcases hg_cases with h1 | h2 | h4
    · rw [h1]; omega
    · rw [h2]; have h2d : 2 ∣ d := h2 ▸ Nat.gcd_dvd_right 4 d; omega
    · rw [h4]; have h4d : 4 ∣ d := h4 ▸ Nat.gcd_dvd_right 4 d; omega
  · intro hq713
    have hq7 : q ≠ 7 := fun h => hq713 (by simp [h])
    have hq13 : q ≠ 13 := fun h => hq713 (by simp [h])
    have hd_ne3 : d ≠ 3 := fun h =>
      hq7 (by
        have hmem := mem_pow_three_order_le_nine hq hq2 (Or.inl h)
        rcases Finset.mem_insert.mp hmem with rfl | h73
        · rfl
        · have h73' := Finset.mem_singleton.mp h73
          have hq_ord : multOrderTwo 73 = 3 := h73' ▸ h
          exact absurd (hq_ord.symm.trans multOrderTwo_seventy_three) (by decide))
    have hd_ne12 : d ≠ 12 := fun h => hq13 (eq_thirteen_of_multOrderTwo_eq_twelve hq hq2 h)
    rcases hg_cases with h1 | h2 | h4
    · rw [h1]; omega
    · rw [h2]; have h2d : 2 ∣ d := h2 ▸ Nat.gcd_dvd_right 4 d
      rcases h2d with ⟨c, hc⟩
      have hc5 : 5 ≤ c := by
        by_contra hlt; have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl <;> omega
      omega
    · rw [h4]; have h4d : 4 ∣ d := h4 ▸ Nat.gcd_dvd_right 4 d
      rcases h4d with ⟨c, hc⟩
      have hc4 : 4 ≤ c := by
        by_contra hlt; have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> omega
      omega

/-- Subcase A (`3 ∈ S₀ ∧ 5 ∈ S₀`): no `≤ 5`-element odd-prime covering set can cover all `n ≥ 1`. -/
theorem subcase_three_five_impossible {S₀ : Finset ℕ} {r : ℕ → ℕ}
    (hprime : ∀ p ∈ S₀, Nat.Prime p ∧ p ≠ 2)
    (hcov : ∀ n : ℕ, 1 ≤ n → ∃ p ∈ S₀, n % multOrderTwo p = r p)
    (hcard : S₀.card ≤ 5) (h3 : 3 ∈ S₀) (h5 : 5 ∈ S₀) : False := by
  have h3_uncov : ∃ c₂ < 2, c₂ ≠ r 3 := by
    by_cases h0 : r 3 = 0
    · exact ⟨1, by decide, by omega⟩
    · exact ⟨0, by decide, fun h => h0 h.symm⟩
  rcases h3_uncov with ⟨c₂, hc₂_lt, hc₂_ne⟩
  have h4_uncov : ∃ c₄ < 4, c₄ % 2 = c₂ ∧ c₄ ≠ r 5 := by
    by_cases h5eq : c₂ = r 5
    · exact ⟨c₂ + 2, by omega, by omega, by omega⟩
    · exact ⟨c₂, by omega, Nat.mod_eq_of_lt hc₂_lt, h5eq⟩
  rcases h4_uncov with ⟨c₄, hc₄_lt, hc₄_mod2, hc₄_ne5⟩
  have hnot35 : ∀ t : ℕ, (c₄ + 4 * t) % 2 ≠ r 3 ∧ (c₄ + 4 * t) % 4 ≠ r 5 := by
    intro t
    refine ⟨?_, ?_⟩
    · rw [show c₄ + 4 * t = c₄ + 2 * (2 * t) by ring, Nat.add_mul_mod_self_left, hc₄_mod2]
      exact hc₂_ne
    · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc₄_lt]
      exact hc₄_ne5
  by_cases h17 : 17 ∈ S₀
  · have h8_uncov : ∃ c₈ < 8, c₈ % 4 = c₄ ∧ c₈ ≠ r 17 := by
      by_cases h17eq : c₄ = r 17
      · exact ⟨c₄ + 4, by omega, by omega, by omega⟩
      · exact ⟨c₄, by omega, Nat.mod_eq_of_lt hc₄_lt, h17eq⟩
    rcases h8_uncov with ⟨c₈, hc₈_lt, hc₈_mod4, hc₈_ne17⟩
    set R := S₀ \ ({3, 5, 17} : Finset ℕ)
    have hR_card : R.card ≤ 2 := by
      have hsub : ({3, 5, 17} : Finset ℕ) ⊆ S₀ := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have h3517 : ({3, 5, 17} : Finset ℕ).card = 3 := by decide
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, h3517]; omega
    set K := ∏ q ∈ R, multOrderTwo q
    have hK_pos : 0 < K := Finset.prod_pos fun q hq =>
      lt_of_lt_of_le (by decide) (two_le_multOrderTwo_of_prime (hprime q (Finset.mem_sdiff.mp hq).1).1
        (hprime q (Finset.mem_sdiff.mp hq).1).2)
    have hcov_R : ∀ t ∈ Finset.range K, ∃ q ∈ R, ((c₈ + 8) + 8 * t) % multOrderTwo q = r q := by
      intro t _
      have hge1 : 1 ≤ (c₈ + 8) + 8 * t := by omega
      rcases hcov ((c₈ + 8) + 8 * t) hge1 with ⟨p, hpS, hp_eq⟩
      have hp_not3 : p ≠ 3 := by
        rintro rfl
        have h2 : ((c₈ + 8) + 8 * t) % 2 = (c₄ + 4 * (2 * t + 2)) % 2 := by
          have : c₈ + 8 + 8 * t = (c₈ % 4 + 4 * (c₈ / 4 + 2 + 2 * t)) := by omega
          rw [← hc₈_mod4]; omega
        rw [multOrderTwo_three] at hp_eq
        have := (hnot35 (c₈ / 4 + 2 + 2 * t)).1
        have heq_mod : ((c₈ + 8) + 8 * t) % 2 = (c₄ + 4 * (c₈ / 4 + 2 + 2 * t)) % 2 := by
          have hdiv := Nat.div_add_mod c₈ 4
          rw [hc₈_mod4] at hdiv
          have : c₈ + 8 + 8 * t = c₄ + 4 * (c₈ / 4 + 2 + 2 * t) := by omega
          rw [this]
        rw [heq_mod] at hp_eq
        exact this hp_eq
      have hp_not5 : p ≠ 5 := by
        rintro rfl
        rw [multOrderTwo_five] at hp_eq
        have hdiv := Nat.div_add_mod c₈ 4
        rw [hc₈_mod4] at hdiv
        have heq : c₈ + 8 + 8 * t = c₄ + 4 * (c₈ / 4 + 2 + 2 * t) := by omega
        rw [heq] at hp_eq
        exact (hnot35 (c₈ / 4 + 2 + 2 * t)).2 hp_eq
      have hp_not17 : p ≠ 17 := by
        rintro rfl
        rw [multOrderTwo_seventeen] at hp_eq
        rw [show c₈ + 8 + 8 * t = c₈ + 8 * (1 + t) by ring, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hc₈_lt] at hp_eq
        exact hc₈_ne17 hp_eq
      exact ⟨p, Finset.mem_sdiff.mpr ⟨hpS, by simp [hp_not3, hp_not5, hp_not17]⟩, hp_eq⟩
    have hle_sum : K ≤ ∑ q ∈ R, K / (multOrderTwo q / Nat.gcd 8 (multOrderTwo q)) := by
      have hsub : Finset.range K ⊆
          R.biUnion (fun q => (Finset.range K).filter (fun t => ((c₈ + 8) + 8 * t) % multOrderTwo q = r q)) := by
        intro t ht
        rcases hcov_R t ht with ⟨q, hqR, hq_eq⟩
        exact Finset.mem_biUnion.mpr ⟨q, hqR, Finset.mem_filter.mpr ⟨ht, hq_eq⟩⟩
      calc
        K = (Finset.range K).card := (Finset.card_range K).symm
        _ ≤ (R.biUnion (fun q => (Finset.range K).filter
              (fun t => ((c₈ + 8) + 8 * t) % multOrderTwo q = r q))).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ q ∈ R, ((Finset.range K).filter
              (fun t => ((c₈ + 8) + 8 * t) % multOrderTwo q = r q)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ q ∈ R, K / (multOrderTwo q / Nat.gcd 8 (multOrderTwo q)) := by
            refine Finset.sum_le_sum fun q hq => ?_
            have hqp := hprime q (Finset.mem_sdiff.mp hq).1
            have hd1 : 1 ≤ multOrderTwo q := le_trans (by decide) (two_le_multOrderTwo_of_prime hqp.1 hqp.2)
            have hdK : multOrderTwo q / Nat.gcd 8 (multOrderTwo q) ∣ K :=
              dvd_trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right 8 _)) (Finset.dvd_prod_of_mem _ hq)
            exact card_filter_prog_mod_le hd1 hdK
    have hmul_12 : 12 * K ≤ ∑ q ∈ R, (if q = 257 then 6 * K else 4 * K) := by
      calc
        12 * K ≤ ∑ q ∈ R, 12 * (K / (multOrderTwo q / Nat.gcd 8 (multOrderTwo q))) := by
            rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left 12 hle_sum
        _ ≤ ∑ q ∈ R, (if q = 257 then 6 * K else 4 * K) := by
            refine Finset.sum_le_sum fun q hq => ?_
            have hqp := hprime q (Finset.mem_sdiff.mp hq).1
            have hqnot : q ∉ ({3, 5, 17} : Finset ℕ) := (Finset.mem_sdiff.mp hq).2
            obtain ⟨h6, h4⟩ := twelve_mul_gcd_eight_le hqp.1 hqp.2 hqnot
            set d := multOrderTwo q
            set g := Nat.gcd 8 d
            have hd_pos : 0 < d := lt_of_lt_of_le (by decide) (two_le_multOrderTwo_of_prime hqp.1 hqp.2)
            have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right 8 hd_pos
            have hd'K : d / g ∣ K :=
              dvd_trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right 8 d)) (Finset.dvd_prod_of_mem _ hq)
            have h12_eq : 12 * (K / (d / g)) * d = 12 * g * K := by
              have h1 : (K / (d / g)) * (d / g) = K := Nat.div_mul_cancel hd'K
              have h2 : g * (d / g) = d := Nat.mul_div_cancel' (Nat.gcd_dvd_right 8 d)
              calc
                12 * (K / (d / g)) * d = 12 * (K / (d / g)) * (g * (d / g)) := by rw [h2]
                _ = 12 * g * ((K / (d / g)) * (d / g)) := by ring
                _ = 12 * g * K := by rw [h1]
            by_cases hq257 : q = 257
            · simp only [hq257, ↓reduceIte]
              refine Nat.le_of_mul_le_mul_right ?_ hd_pos
              rw [h12_eq]
              calc
                12 * g * K ≤ (6 * d) * K := Nat.mul_le_mul_right K h6
                _ = 6 * K * d := by ring
            · simp only [hq257, ↓reduceIte]
              refine Nat.le_of_mul_le_mul_right ?_ hd_pos
              rw [h12_eq]
              calc
                12 * g * K ≤ (4 * d) * K := Nat.mul_le_mul_right K (h4 hq257)
                _ = 4 * K * d := by ring
    have hsum_ub : ∑ q ∈ R, (if q = 257 then 6 * K else 4 * K) ≤ 10 * K := by
      by_cases h257 : 257 ∈ R
      · have hR1 : (R.erase 257).card ≤ 1 := by
          rw [Finset.card_erase_of_mem h257]; omega
        rw [← Finset.add_sum_erase _ _ h257]; simp only [↓reduceIte]
        have hrest : ∑ q ∈ R.erase 257, (if q = 257 then 6 * K else 4 * K) ≤ 4 * K := by
          have hle4 : ∑ q ∈ R.erase 257, (if q = 257 then 6 * K else 4 * K) ≤
              ∑ _ ∈ R.erase 257, 4 * K := by
            refine Finset.sum_le_sum fun q hq => ?_
            rw [ite_eq_right_iff.mpr (fun h => absurd h (Finset.ne_of_mem_erase hq))]
          rw [Finset.sum_const, smul_eq_mul] at hle4
          exact le_trans hle4 (by nlinarith)
        omega
      · have hle4 : ∑ q ∈ R, (if q = 257 then 6 * K else 4 * K) ≤ ∑ _ ∈ R, 4 * K := by
          refine Finset.sum_le_sum fun q hq => ?_
          split_ifs with h; exact absurd (h ▸ hq) h257; rfl
        rw [Finset.sum_const, smul_eq_mul] at hle4
        exact le_trans hle4 (by nlinarith)
    omega
  · -- `17 ∉ S₀`
    set R := S₀ \ ({3, 5} : Finset ℕ)
    have hR_card : R.card ≤ 3 := by
      have hsub : ({3, 5} : Finset ℕ) ⊆ S₀ := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have h35 : ({3, 5} : Finset ℕ).card = 2 := by decide
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, h35]; omega
    set K := ∏ q ∈ R, multOrderTwo q
    have hK_pos : 0 < K := Finset.prod_pos fun q hq =>
      lt_of_lt_of_le (by decide) (two_le_multOrderTwo_of_prime (hprime q (Finset.mem_sdiff.mp hq).1).1
        (hprime q (Finset.mem_sdiff.mp hq).1).2)
    have hcov_R : ∀ t ∈ Finset.range K, ∃ q ∈ R, ((c₄ + 4) + 4 * t) % multOrderTwo q = r q := by
      intro t _
      have hge1 : 1 ≤ (c₄ + 4) + 4 * t := by omega
      rcases hcov ((c₄ + 4) + 4 * t) hge1 with ⟨p, hpS, hp_eq⟩
      have hp_not3 : p ≠ 3 := by
        rintro rfl; rw [multOrderTwo_three] at hp_eq
        rw [show c₄ + 4 + 4 * t = c₄ + 4 * (1 + t) by ring] at hp_eq
        exact (hnot35 (1 + t)).1 hp_eq
      have hp_not5 : p ≠ 5 := by
        rintro rfl; rw [multOrderTwo_five] at hp_eq
        rw [show c₄ + 4 + 4 * t = c₄ + 4 * (1 + t) by ring] at hp_eq
        exact (hnot35 (1 + t)).2 hp_eq
      exact ⟨p, Finset.mem_sdiff.mpr ⟨hpS, by simp [hp_not3, hp_not5]⟩, hp_eq⟩
    have hle_sum : K ≤ ∑ q ∈ R, K / (multOrderTwo q / Nat.gcd 4 (multOrderTwo q)) := by
      have hsub : Finset.range K ⊆
          R.biUnion (fun q => (Finset.range K).filter (fun t => ((c₄ + 4) + 4 * t) % multOrderTwo q = r q)) := by
        intro t ht
        rcases hcov_R t ht with ⟨q, hqR, hq_eq⟩
        exact Finset.mem_biUnion.mpr ⟨q, hqR, Finset.mem_filter.mpr ⟨ht, hq_eq⟩⟩
      calc
        K = (Finset.range K).card := (Finset.card_range K).symm
        _ ≤ (R.biUnion (fun q => (Finset.range K).filter
              (fun t => ((c₄ + 4) + 4 * t) % multOrderTwo q = r q))).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ q ∈ R, ((Finset.range K).filter
              (fun t => ((c₄ + 4) + 4 * t) % multOrderTwo q = r q)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ q ∈ R, K / (multOrderTwo q / Nat.gcd 4 (multOrderTwo q)) := by
            refine Finset.sum_le_sum fun q hq => ?_
            have hqp := hprime q (Finset.mem_sdiff.mp hq).1
            have hd1 : 1 ≤ multOrderTwo q := le_trans (by decide) (two_le_multOrderTwo_of_prime hqp.1 hqp.2)
            have hdK : multOrderTwo q / Nat.gcd 4 (multOrderTwo q) ∣ K :=
              dvd_trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right 4 _)) (Finset.dvd_prod_of_mem _ hq)
            exact card_filter_prog_mod_le hd1 hdK
    have hmul_12 : 12 * K ≤ ∑ q ∈ R, (if q ∈ ({7, 13} : Finset ℕ) then 4 * K else 3 * K) := by
      calc
        12 * K ≤ ∑ q ∈ R, 12 * (K / (multOrderTwo q / Nat.gcd 4 (multOrderTwo q))) := by
            rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left 12 hle_sum
        _ ≤ ∑ q ∈ R, (if q ∈ ({7, 13} : Finset ℕ) then 4 * K else 3 * K) := by
            refine Finset.sum_le_sum fun q hq => ?_
            have hqp := hprime q (Finset.mem_sdiff.mp hq).1
            have hqnot17 : q ≠ 17 := fun h => h17 (h ▸ (Finset.mem_sdiff.mp hq).1)
            have hqnot : q ∉ ({3, 5, 17} : Finset ℕ) := by
              have hs := (Finset.mem_sdiff.mp hq).2
              simp only [Finset.mem_insert, Finset.mem_singleton] at hs ⊢
              tauto
            obtain ⟨h4, h3⟩ := twelve_mul_gcd_four_le hqp.1 hqp.2 hqnot
            set d := multOrderTwo q
            set g := Nat.gcd 4 d
            have hd_pos : 0 < d := lt_of_lt_of_le (by decide) (two_le_multOrderTwo_of_prime hqp.1 hqp.2)
            have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right 4 hd_pos
            have hd'K : d / g ∣ K :=
              dvd_trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right 4 d)) (Finset.dvd_prod_of_mem _ hq)
            have h12_eq : 12 * (K / (d / g)) * d = 12 * g * K := by
              have h1 : (K / (d / g)) * (d / g) = K := Nat.div_mul_cancel hd'K
              have h2 : g * (d / g) = d := Nat.mul_div_cancel' (Nat.gcd_dvd_right 4 d)
              calc
                12 * (K / (d / g)) * d = 12 * (K / (d / g)) * (g * (d / g)) := by rw [h2]
                _ = 12 * g * ((K / (d / g)) * (d / g)) := by ring
                _ = 12 * g * K := by rw [h1]
            by_cases hq713 : q ∈ ({7, 13} : Finset ℕ)
            · simp only [hq713, ↓reduceIte]
              refine Nat.le_of_mul_le_mul_right ?_ hd_pos
              rw [h12_eq]
              calc
                12 * g * K ≤ (4 * d) * K := Nat.mul_le_mul_right K h4
                _ = 4 * K * d := by ring
            · simp only [hq713, ↓reduceIte]
              refine Nat.le_of_mul_le_mul_right ?_ hd_pos
              rw [h12_eq]
              calc
                12 * g * K ≤ (3 * d) * K := Nat.mul_le_mul_right K (h3 hq713)
                _ = 3 * K * d := by ring
    have hsum_ub : ∑ q ∈ R, (if q ∈ ({7, 13} : Finset ℕ) then 4 * K else 3 * K) ≤ 11 * K := by
      have hsplit : ∑ q ∈ R, (if q ∈ ({7, 13} : Finset ℕ) then 4 * K else 3 * K) =
          ∑ q ∈ R, (3 * K + if q ∈ ({7, 13} : Finset ℕ) then K else 0) := by
        refine Finset.sum_congr rfl fun q _ => ?_
        split_ifs <;> ring
      rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      have hsub_inter : (R ∩ ({7, 13} : Finset ℕ)).card ≤ 2 :=
        le_trans (Finset.card_le_card Finset.inter_subset_right) (by decide)
      have hsum_ind : ∑ q ∈ R, (if q ∈ ({7, 13} : Finset ℕ) then K else 0) ≤ 2 * K := by
        rw [← Finset.sum_filter]
        have hsub_flt : R.filter (fun q => q ∈ ({7, 13} : Finset ℕ)) ⊆ ({7, 13} : Finset ℕ) :=
          fun _ hx => (Finset.mem_filter.mp hx).2
        have hflt : (R.filter (fun q => q ∈ ({7, 13} : Finset ℕ))).card ≤ 2 :=
          le_trans (Finset.card_le_card hsub_flt) (by decide)
        rw [Finset.sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right K hflt
      nlinarith
    omega

/-- Every odd prime `q ∉ {3, 5, 17, 7, 73, 31, 127}` satisfies `10 ≤ multOrderTwo q`. -/
theorem ten_le_multOrderTwo_of_not_mem_small {q : ℕ} (hq : Nat.Prime q) (hq2 : q ≠ 2)
    (hnot : q ∉ ({3, 5, 17, 7, 73, 31, 127} : Finset ℕ)) :
    10 ≤ multOrderTwo q := by
  by_contra hlt
  have hd2 : 2 ≤ multOrderTwo q := two_le_multOrderTwo_of_prime hq hq2
  have hle9 : multOrderTwo q ≤ 9 := by omega
  rcases le_or_gt (multOrderTwo q) 6 with h6 | h79
  · have hm := mem_small_order_primes_of_multOrderTwo_le_six hq hq2 h6
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm hnot
    tauto
  · have h789 : multOrderTwo q = 7 ∨ multOrderTwo q = 8 ∨ multOrderTwo q = 9 := by omega
    rcases h789 with h7 | h8 | h9
    · exact hnot (by simp [eq_one_twenty_seven_of_multOrderTwo_eq_seven hq hq2 h7])
    · have hm := mem_pow_two_order_le_eight hq hq2 (Or.inr (Or.inr h8))
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm hnot
      tauto
    · have hm := mem_pow_three_order_le_nine hq hq2 (Or.inr h9)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm hnot
      tauto

/-- Subcase B (`¬ (3 ∈ S₀ ∧ 5 ∈ S₀)`): no `≤ 5`-element odd-prime covering set can cover all `n ≥ 1`. -/
theorem subcase_not_three_five_impossible {S₀ : Finset ℕ} {r : ℕ → ℕ}
    (hprime : ∀ p ∈ S₀, Nat.Prime p ∧ p ≠ 2)
    (hcov : ∀ n : ℕ, 1 ≤ n → ∃ p ∈ S₀, n % multOrderTwo p = r p)
    (hcard : S₀.card ≤ 5) (hnot35 : ¬ (3 ∈ S₀ ∧ 5 ∈ S₀)) : False := by
  classical
  set smallSet : Finset ℕ := {3, 5, 17, 7, 73, 31, 127}
  set T_small := S₀ ∩ smallSet
  set R := S₀ \ smallSet
  have hdisj : Disjoint T_small R := Finset.disjoint_left.mpr fun x hx1 hx2 =>
    (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
  have hsum_card : T_small.card + R.card = S₀.card := by
    have hunion : T_small ∪ R = S₀ := by
      ext x; simp only [T_small, R, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  let U₈ := (Finset.range 8).filter (fun a =>
    (3 ∈ S₀ → a % 2 ≠ r 3) ∧ (5 ∈ S₀ → a % 4 ≠ r 5) ∧ (17 ∈ S₀ → a ≠ r 17))
  let U₉ := (Finset.range 9).filter (fun a =>
    (7 ∈ S₀ → a % 3 ≠ r 7) ∧ (73 ∈ S₀ → a ≠ r 73))
  let U₅ := (Finset.range 5).filter (fun a => 31 ∈ S₀ → a ≠ r 31)
  let U₇ := (Finset.range 7).filter (fun a => 127 ∈ S₀ → a ≠ r 127)
  let s₂ : ℕ := (if 3 ∈ S₀ then 1 else 0) + (if 5 ∈ S₀ then 1 else 0) + (if 17 ∈ S₀ then 1 else 0)
  let c₂ : ℕ := (if 3 ∈ S₀ then 4 else 0) + (if 5 ∈ S₀ then 2 else 0) + (if 17 ∈ S₀ then 1 else 0)
  let s₃ : ℕ := (if 7 ∈ S₀ then 1 else 0) + (if 73 ∈ S₀ then 1 else 0)
  let c₃ : ℕ := (if 7 ∈ S₀ then 3 else 0) + (if 73 ∈ S₀ then 1 else 0)
  let s₅ : ℕ := if 31 ∈ S₀ then 1 else 0
  let s₇ : ℕ := if 127 ∈ S₀ then 1 else 0
  have hT_eq : T_small.card = s₂ + s₃ + s₅ + s₇ := by
    have hfilt : smallSet.filter (· ∈ S₀) = T_small := by
      ext x; simp only [T_small, Finset.mem_filter, Finset.mem_inter, and_comm]
    have hsum_small : T_small.card = ∑ x ∈ smallSet, (if x ∈ S₀ then 1 else 0) := by
      rw [← hfilt, Finset.card_filter]
    rw [hsum_small]
    dsimp only [smallSet]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    dsimp [s₂, s₃, s₅, s₇]
    omega
  have hU₈_card : 8 - c₂ ≤ U₈.card := by
    have hcomp : Finset.range 8 \ U₈ ⊆
        (if 3 ∈ S₀ then (Finset.range 8).filter (fun a => a % 2 = r 3) else ∅) ∪
        (if 5 ∈ S₀ then (Finset.range 8).filter (fun a => a % 4 = r 5) else ∅) ∪
        (if 17 ∈ S₀ then (Finset.range 8).filter (fun a => a = r 17) else ∅) := by
      intro a ha
      rcases Finset.mem_sdiff.mp ha with ⟨ha8, haU⟩
      simp only [U₈, Finset.mem_filter, ha8, true_and, not_and] at haU
      by_cases h3 : 3 ∈ S₀ ∧ a % 2 = r 3
      · simp [h3.1, h3.2, ha8]
      · by_cases h5 : 5 ∈ S₀ ∧ a % 4 = r 5
        · simp [h5.1, h5.2, ha8]
        · have h17 : 17 ∈ S₀ ∧ a = r 17 := by
            by_contra h17n
            apply haU
            · intro h3'; exact fun e => h3 ⟨h3', e⟩
            · intro h5'; exact fun e => h5 ⟨h5', e⟩
            · intro h17'; exact fun e => h17n ⟨h17', e⟩
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, h17.1, ↓reduceIte]
          right; exact ⟨Finset.mem_range.mp ha8, h17.2⟩
    have hbad3 : ((Finset.range 8).filter (fun a => a % 2 = r 3)).card ≤ 4 := by
      rcases le_or_gt 2 (r 3) with hge | hlt
      · have : (Finset.range 8).filter (fun a => a % 2 = r 3) = ∅ := by
          ext a; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]; omega
        rw [this]; decide
      · have : r 3 = 0 ∨ r 3 = 1 := by omega
        rcases this with hr | hr <;> rw [hr] <;> decide
    have hbad5 : ((Finset.range 8).filter (fun a => a % 4 = r 5)).card ≤ 2 := by
      rcases le_or_gt 4 (r 5) with hge | hlt
      · have : (Finset.range 8).filter (fun a => a % 4 = r 5) = ∅ := by
          ext a; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]; omega
        rw [this]; decide
      · have : r 5 = 0 ∨ r 5 = 1 ∨ r 5 = 2 ∨ r 5 = 3 := by omega
        rcases this with hr | hr | hr | hr <;> rw [hr] <;> decide
    have hbad17 : ((Finset.range 8).filter (fun a => a = r 17)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      simp only [Finset.mem_filter] at ha hb
      omega
    have hsdiff : (Finset.range 8 \ U₈).card ≤ c₂ := by
      refine le_trans (Finset.card_le_card hcomp) ?_
      refine le_trans (Finset.card_union_le _ _) ?_
      refine le_trans (Nat.add_le_add_right (Finset.card_union_le _ _) _) ?_
      dsimp [c₂]
      by_cases h3 : 3 ∈ S₀ <;> by_cases h5 : 5 ∈ S₀ <;> by_cases h17 : 17 ∈ S₀ <;>
        simp only [h3, h5, h17, ↓reduceIte, Finset.card_empty] <;> omega
    have hUsub : U₈ ⊆ Finset.range 8 := Finset.filter_subset _ _
    have hcard_eq := Finset.card_sdiff_add_card_eq_card hUsub
    rw [Finset.card_range] at hcard_eq
    omega
  have hU₉_card : 9 - c₃ ≤ U₉.card := by
    have hcomp : Finset.range 9 \ U₉ ⊆
        (if 7 ∈ S₀ then (Finset.range 9).filter (fun a => a % 3 = r 7) else ∅) ∪
        (if 73 ∈ S₀ then (Finset.range 9).filter (fun a => a = r 73) else ∅) := by
      intro a ha
      rcases Finset.mem_sdiff.mp ha with ⟨ha9, haU⟩
      simp only [U₉, Finset.mem_filter, ha9, true_and, not_and] at haU
      by_cases h7 : 7 ∈ S₀ ∧ a % 3 = r 7
      · simp [h7.1, h7.2, ha9]
      · have h73 : 73 ∈ S₀ ∧ a = r 73 := by
          by_contra h73n; apply haU
          · intro h7'; exact fun e => h7 ⟨h7', e⟩
          · intro h73'; exact fun e => h73n ⟨h73', e⟩
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, h73.1, ↓reduceIte]
        right; exact ⟨Finset.mem_range.mp ha9, h73.2⟩
    have hbad7 : ((Finset.range 9).filter (fun a => a % 3 = r 7)).card ≤ 3 := by
      rcases le_or_gt 3 (r 7) with hge | hlt
      · have : (Finset.range 9).filter (fun a => a % 3 = r 7) = ∅ := by
          ext a; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]; omega
        rw [this]; decide
      · have : r 7 = 0 ∨ r 7 = 1 ∨ r 7 = 2 := by omega
        rcases this with hr | hr | hr <;> rw [hr] <;> decide
    have hbad73 : ((Finset.range 9).filter (fun a => a = r 73)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      simp only [Finset.mem_filter] at ha hb
      omega
    have hsdiff : (Finset.range 9 \ U₉).card ≤ c₃ := by
      refine le_trans (Finset.card_le_card hcomp) (le_trans (Finset.card_union_le _ _) ?_)
      dsimp [c₃]
      by_cases h7 : 7 ∈ S₀ <;> by_cases h73 : 73 ∈ S₀ <;>
        simp only [h7, h73, ↓reduceIte, Finset.card_empty] <;> omega
    have hUsub : U₉ ⊆ Finset.range 9 := Finset.filter_subset _ _
    have hcard_eq := Finset.card_sdiff_add_card_eq_card hUsub
    rw [Finset.card_range] at hcard_eq
    omega
  have hU₅_card : 5 - s₅ ≤ U₅.card := by
    have hcomp : Finset.range 5 \ U₅ ⊆
        (if 31 ∈ S₀ then (Finset.range 5).filter (fun a => a = r 31) else ∅) := by
      intro a ha
      rcases Finset.mem_sdiff.mp ha with ⟨ha5, haU⟩
      simp only [U₅, Finset.mem_filter, ha5, true_and] at haU
      by_cases h31 : 31 ∈ S₀
      · have haeq : a = r 31 := by by_contra hne; exact haU (fun _ => hne)
        simp only [Finset.mem_filter, Finset.mem_range, h31, ↓reduceIte]
        exact ⟨Finset.mem_range.mp ha5, haeq⟩
      · exfalso; exact haU (fun h => absurd h h31)
    have hbad31 : ((Finset.range 5).filter (fun a => a = r 31)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      simp only [Finset.mem_filter] at ha hb
      omega
    have hsdiff : (Finset.range 5 \ U₅).card ≤ s₅ := by
      refine le_trans (Finset.card_le_card hcomp) ?_
      dsimp [s₅]
      by_cases h31 : 31 ∈ S₀ <;> simp only [h31, ↓reduceIte, Finset.card_empty] <;> omega
    have hUsub : U₅ ⊆ Finset.range 5 := Finset.filter_subset _ _
    have hcard_eq := Finset.card_sdiff_add_card_eq_card hUsub
    rw [Finset.card_range] at hcard_eq
    omega
  have hU₇_card : 7 - s₇ ≤ U₇.card := by
    have hcomp : Finset.range 7 \ U₇ ⊆
        (if 127 ∈ S₀ then (Finset.range 7).filter (fun a => a = r 127) else ∅) := by
      intro a ha
      rcases Finset.mem_sdiff.mp ha with ⟨ha7, haU⟩
      simp only [U₇, Finset.mem_filter, ha7, true_and] at haU
      by_cases h127 : 127 ∈ S₀
      · have haeq : a = r 127 := by by_contra hne; exact haU (fun _ => hne)
        simp only [Finset.mem_filter, Finset.mem_range, h127, ↓reduceIte]
        exact ⟨Finset.mem_range.mp ha7, haeq⟩
      · exfalso; exact haU (fun h => absurd h h127)
    have hbad127 : ((Finset.range 7).filter (fun a => a = r 127)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      simp only [Finset.mem_filter] at ha hb
      omega
    have hsdiff : (Finset.range 7 \ U₇).card ≤ s₇ := by
      refine le_trans (Finset.card_le_card hcomp) ?_
      dsimp [s₇]
      by_cases h127 : 127 ∈ S₀ <;> simp only [h127, ↓reduceIte, Finset.card_empty] <;> omega
    have hUsub : U₇ ⊆ Finset.range 7 := Finset.filter_subset _ _
    have hcard_eq := Finset.card_sdiff_add_card_eq_card hUsub
    rw [Finset.card_range] at hcard_eq
    omega
  let crt : ℕ × ℕ × ℕ × ℕ → ℕ :=
    fun ⟨a₈, a₉, a₅, a₇⟩ => (945 * a₈ + 280 * a₉ + 2016 * a₅ + 1800 * a₇) % 2520
  let U := (U₈ ×ˢ U₉ ×ˢ U₅ ×ˢ U₇).image crt
  have hU_lt : ∀ u ∈ U, u < 2520 := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨⟨a₈, a₉, a₅, a₇⟩, _, rfl⟩
    exact Nat.mod_lt _ (by decide)
  have hcrt_inj : Set.InjOn crt ↑(U₈ ×ˢ U₉ ×ˢ U₅ ×ˢ U₇) := by
    rintro ⟨a₈, a₉, a₅, a₇⟩ h₁ ⟨b₈, b₉, b₅, b₇⟩ h₂ heq
    simp only [Finset.mem_coe, Finset.mem_product, U₈, U₉, U₅, U₇, Finset.mem_filter,
      Finset.mem_range] at h₁ h₂
    have ha8 : a₈ < 8 := h₁.1.1
    have ha9 : a₉ < 9 := h₁.2.1.1
    have ha5 : a₅ < 5 := h₁.2.2.1.1
    have ha7 : a₇ < 7 := h₁.2.2.2.1
    have hb8 : b₈ < 8 := h₂.1.1
    have hb9 : b₉ < 9 := h₂.2.1.1
    have hb5 : b₅ < 5 := h₂.2.2.1.1
    have hb7 : b₇ < 7 := h₂.2.2.2.1
    have hm8 : crt (a₈, a₉, a₅, a₇) % 8 = a₈ := by dsimp [crt]; omega
    have hm8b : crt (b₈, b₉, b₅, b₇) % 8 = b₈ := by dsimp [crt]; omega
    have hm9 : crt (a₈, a₉, a₅, a₇) % 9 = a₉ := by dsimp [crt]; omega
    have hm9b : crt (b₈, b₉, b₅, b₇) % 9 = b₉ := by dsimp [crt]; omega
    have hm5 : crt (a₈, a₉, a₅, a₇) % 5 = a₅ := by dsimp [crt]; omega
    have hm5b : crt (b₈, b₉, b₅, b₇) % 5 = b₅ := by dsimp [crt]; omega
    have hm7 : crt (a₈, a₉, a₅, a₇) % 7 = a₇ := by dsimp [crt]; omega
    have hm7b : crt (b₈, b₉, b₅, b₇) % 7 = b₇ := by dsimp [crt]; omega
    rw [heq] at hm8 hm9 hm5 hm7
    rw [← hm8, hm8b, ← hm9, hm9b, ← hm5, hm5b, ← hm7, hm7b]
  have hU_card : (8 - c₂) * (9 - c₃) * (5 - s₅) * (7 - s₇) ≤ U.card := by
    rw [Finset.card_image_of_injOn hcrt_inj, Finset.card_product, Finset.card_product,
      Finset.card_product]
    have hmul_le := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hU₈_card hU₉_card) hU₅_card) hU₇_card
    nlinarith
  have hnum_gt : 252 * R.card < (8 - c₂) * (9 - c₃) * (5 - s₅) * (7 - s₇) := by
    have hrem : R.card ≤ 5 - (s₂ + s₃ + s₅ + s₇) := by omega
    refine lt_of_le_of_lt (Nat.mul_le_mul_left 252 hrem) ?_
    have hchk : ∀ b3 b5 b17 b7 b73 b31 b127 : Bool,
        !(b3 && b5) →
        (if b3 then 1 else 0) + (if b5 then 1 else 0) + (if b17 then 1 else 0) +
        ((if b7 then 1 else 0) + (if b73 then 1 else 0)) +
        (if b31 then 1 else 0) + (if b127 then 1 else 0) ≤ 5 →
        252 * (5 - ((if b3 then 1 else 0) + (if b5 then 1 else 0) + (if b17 then 1 else 0) +
          ((if b7 then 1 else 0) + (if b73 then 1 else 0)) +
          (if b31 then 1 else 0) + (if b127 then 1 else 0))) <
        (8 - ((if b3 then 4 else 0) + (if b5 then 2 else 0) + (if b17 then 1 else 0))) *
        (9 - ((if b7 then 3 else 0) + (if b73 then 1 else 0))) *
        (5 - (if b31 then 1 else 0)) * (7 - (if b127 then 1 else 0)) := by decide
    have hb35 : !(decide (3 ∈ S₀) && decide (5 ∈ S₀)) = true := by
      by_cases h3 : 3 ∈ S₀ <;> by_cases h5 : 5 ∈ S₀ <;> simp [h3, h5]
      exact hnot35 ⟨h3, h5⟩
    have hle5 : (if decide (3 ∈ S₀) then 1 else 0) + (if decide (5 ∈ S₀) then 1 else 0) +
        (if decide (17 ∈ S₀) then 1 else 0) +
        ((if decide (7 ∈ S₀) then 1 else 0) + (if decide (73 ∈ S₀) then 1 else 0)) +
        (if decide (31 ∈ S₀) then 1 else 0) + (if decide (127 ∈ S₀) then 1 else 0) ≤ 5 := by
      dsimp [s₂, s₃, s₅, s₇] at hT_eq
      simp only [decide_eq_true_eq]
      omega
    simpa [s₂, c₂, s₃, c₃, s₅, s₇] using
      hchk (decide (3 ∈ S₀)) (decide (5 ∈ S₀)) (decide (17 ∈ S₀))
        (decide (7 ∈ S₀)) (decide (73 ∈ S₀)) (decide (31 ∈ S₀)) (decide (127 ∈ S₀)) hb35 hle5
  set K := ∏ q ∈ R, multOrderTwo q
  have hK_pos : 0 < K := Finset.prod_pos fun q hq =>
    lt_of_lt_of_le (by decide) (two_le_multOrderTwo_of_prime (hprime q (Finset.mem_sdiff.mp hq).1).1
      (hprime q (Finset.mem_sdiff.mp hq).1).2)
  let bigSet := (U ×ˢ Finset.range K).image (fun ⟨u, t⟩ => u + 2520 * (t + 1))
  have hbig_card : U.card * K ≤ bigSet.card := by
    have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 + 2520 * (p.2 + 1)) ↑(U ×ˢ Finset.range K) := by
      rintro ⟨u₁, t₁⟩ h₁ ⟨u₂, t₂⟩ h₂ heq
      dsimp only at heq
      have hu₁ := hU_lt u₁ (Finset.mem_product.mp h₁).1
      have hu₂ := hU_lt u₂ (Finset.mem_product.mp h₂).1
      have : u₁ = u₂ ∧ t₁ = t₂ := by omega
      ext <;> simp [this.1, this.2]
    rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_range]
  have hbig_uncov_T : ∀ n ∈ bigSet, ∀ p ∈ T_small, n % multOrderTwo p ≠ r p := by
    intro n hn p hpT
    rcases Finset.mem_image.mp hn with ⟨⟨u, t⟩, hut, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_product.mp hut).1 with ⟨⟨a₈, a₉, a₅, a₇⟩, ha, rfl⟩
    simp only [Finset.mem_product, U₈, U₉, U₅, U₇, Finset.mem_filter, Finset.mem_range] at ha
    have hp_mem : p ∈ smallSet := (Finset.mem_inter.mp hpT).2
    have hpS : p ∈ S₀ := (Finset.mem_inter.mp hpT).1
    simp only [smallSet, Finset.mem_insert, Finset.mem_singleton] at hp_mem
    rcases hp_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [multOrderTwo_three]; dsimp [crt]; have := ha.1.2.1 hpS; omega
    · rw [multOrderTwo_five]; dsimp [crt]; have := ha.1.2.2.1 hpS; omega
    · rw [multOrderTwo_seventeen]; dsimp [crt]; have := ha.1.2.2.2 hpS; omega
    · rw [multOrderTwo_seven]; dsimp [crt]; have := ha.2.1.2.1 hpS; omega
    · rw [multOrderTwo_seventy_three]; dsimp [crt]; have := ha.2.1.2.2 hpS; omega
    · rw [multOrderTwo_thirty_one]; dsimp [crt]; have := ha.2.2.1.2 hpS; omega
    · rw [multOrderTwo_one_twenty_seven]; dsimp [crt]; have := ha.2.2.2.2 hpS; omega
  have hbig_sub_R : bigSet ⊆ (R.biUnion (fun q =>
      (Finset.range (2520 * K)).filter (fun t => (2520 + 1 * t) % multOrderTwo q = r q))).image
      (fun t => 2520 + t) := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨⟨u, t⟩, hut, rfl⟩
    have hu := hU_lt u (Finset.mem_product.mp hut).1
    have ht := Finset.mem_range.mp (Finset.mem_product.mp hut).2
    have hge1 : 1 ≤ u + 2520 * (t + 1) := by omega
    rcases hcov (u + 2520 * (t + 1)) hge1 with ⟨p, hpS, hp_eq⟩
    have hp_notT : p ∉ T_small := fun h => hbig_uncov_T (u + 2520 * (t + 1)) hn p h hp_eq
    have hpR : p ∈ R := by
      rw [Finset.mem_sdiff]
      exact ⟨hpS, fun hsm => hp_notT (Finset.mem_inter.mpr ⟨hpS, hsm⟩)⟩
    refine Finset.mem_image.mpr ⟨u + 2520 * t, Finset.mem_biUnion.mpr ⟨p, hpR, ?_⟩, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by nlinarith), ?_⟩
      have heq : 2520 + 1 * (u + 2520 * t) = u + 2520 * (t + 1) := by ring
      rw [heq]
      exact hp_eq
    · ring
  have hR_bound : bigSet.card ≤ 252 * R.card * K := by
    calc
      bigSet.card ≤ ((R.biUnion (fun q =>
          (Finset.range (2520 * K)).filter
            (fun t => (2520 + 1 * t) % multOrderTwo q = r q))).image (fun t => 2520 + t)).card :=
          Finset.card_le_card hbig_sub_R
      _ ≤ (R.biUnion (fun q =>
          (Finset.range (2520 * K)).filter
            (fun t => (2520 + 1 * t) % multOrderTwo q = r q))).card := Finset.card_image_le
      _ ≤ ∑ q ∈ R, ((Finset.range (2520 * K)).filter
            (fun t => (2520 + 1 * t) % multOrderTwo q = r q)).card := Finset.card_biUnion_le
      _ ≤ ∑ _q ∈ R, 252 * K := by
          refine Finset.sum_le_sum fun q hq => ?_
          have hqS := (Finset.mem_sdiff.mp hq).1
          have hq_notsm : q ∉ smallSet := fun h => (Finset.mem_sdiff.mp hq).2 h
          have hqp := hprime q hqS
          have hd10 : 10 ≤ multOrderTwo q :=
            ten_le_multOrderTwo_of_not_mem_small hqp.1 hqp.2 hq_notsm
          have hd1 : 1 ≤ multOrderTwo q := le_trans (by decide) hd10
          have hg1 : Nat.gcd 1 (multOrderTwo q) = 1 := Nat.gcd_one_left _
          have hdK : multOrderTwo q / Nat.gcd 1 (multOrderTwo q) ∣ 2520 * K := by
            rw [hg1, Nat.div_one]
            exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hq) 2520
          have hprog := card_filter_prog_mod_le (a₀ := 2520) (m := 1) (r := r q) hd1 hdK
          rw [hg1, Nat.div_one] at hprog
          have hdiv : (2520 * K) / multOrderTwo q ≤ 252 * K := by
            calc
              (2520 * K) / multOrderTwo q ≤ (2520 * K) / 10 := Nat.div_le_div_left hd10 (by decide)
              _ = 252 * K := by omega
          exact le_trans hprog hdiv
      _ = R.card * (252 * K) := by rw [Finset.sum_const, smul_eq_mul]
      _ = 252 * R.card * K := by ring
  have hcontra : 252 * R.card * K < U.card * K := by
    have hlt := Nat.lt_of_lt_of_le hnum_gt hU_card
    exact Nat.mul_lt_mul_of_pos_right hlt hK_pos
  omega

/-- Combined residue-covering lower bound: no set `S₀` of at most `5` odd primes can cover
all `n ≥ 1` with one residue class modulo `multOrderTwo p` per `p ∈ S₀`. -/
theorem no_residue_covering_le_five {S₀ : Finset ℕ} {r : ℕ → ℕ}
    (hprime : ∀ p ∈ S₀, Nat.Prime p ∧ p ≠ 2)
    (hcov : ∀ n : ℕ, 1 ≤ n → ∃ p ∈ S₀, n % multOrderTwo p = r p) :
    6 ≤ S₀.card := by
  by_contra hlt
  have hle : S₀.card ≤ 5 := by omega
  by_cases h35 : 3 ∈ S₀ ∧ 5 ∈ S₀
  · exact subcase_three_five_impossible hprime hcov hle h35.1 h35.2
  · exact subcase_not_three_five_impossible hprime hcov hle h35

/-- **Unconditional Six-Prime Minimum Covering Cardinality Barrier for Riesel Numbers**:
Every Riesel prime covering set `S` for any odd integer `k ≥ 1` has at least `6` distinct primes. -/
theorem six_le_card_of_isRieselPrimeCoveringSet {k : ℕ} {S : Finset ℕ}
    (hk : 1 ≤ k) (hcov : IsRieselPrimeCoveringSet k S) : 6 ≤ S.card := by
  classical
  set S₀ := S.filter (· ≠ 2)
  have hprime : ∀ p ∈ S₀, Nat.Prime p ∧ p ≠ 2 := fun p hp =>
    ⟨hcov.1 p (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩
  let r : ℕ → ℕ := fun p =>
    if h : ∃ n : ℕ, 1 ≤ n ∧ p ∣ k * 2 ^ n - 1 then h.choose % multOrderTwo p else 0
  have hres : ∀ n : ℕ, 1 ≤ n → ∃ p ∈ S₀, n % multOrderTwo p = r p := by
    intro n hn
    rcases hcov.2 n hn with ⟨p, hpS, hpdvd⟩
    have hp2 : p ≠ 2 := by
      intro h2; subst h2
      exact not_two_dvd_rieselTerm hk hn hpdvd
    have hpS₀ : p ∈ S₀ := Finset.mem_filter.mpr ⟨hpS, hp2⟩
    refine ⟨p, hpS₀, ?_⟩
    have hex : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ p ∣ k * 2 ^ n₀ - 1 := ⟨n, hn, hpdvd⟩
    dsimp only [r]
    simp only [hex, ↓reduceDIte]
    have hmeq := riesel_residue_unique_mod_multOrderTwo hk (hcov.1 p hpS) hp2 hpdvd hex.choose_spec.2
    exact hmeq
  have h6 : 6 ≤ S₀.card := no_residue_covering_le_five hprime hres
  exact le_trans h6 (Finset.card_le_card (Finset.filter_subset _ _))

/-- **Unconditional Six-Prime Minimum Covering Cardinality Barrier for Sierpiński Numbers**:
Every Sierpiński prime covering set `S` for any odd integer `k ≥ 1` has at least `6` distinct
primes. -/
theorem six_le_card_of_isPrimeCoveringSet {k : ℕ} {S : Finset ℕ}
    (hcov : IsPrimeCoveringSet k S) : 6 ≤ S.card := by
  classical
  set S₀ := S.filter (· ≠ 2)
  have hprime : ∀ p ∈ S₀, Nat.Prime p ∧ p ≠ 2 := fun p hp =>
    ⟨hcov.1 p (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩
  let r : ℕ → ℕ := fun p =>
    if h : ∃ n : ℕ, 1 ≤ n ∧ p ∣ k * 2 ^ n + 1 then h.choose % multOrderTwo p else 0
  have hres : ∀ n : ℕ, 1 ≤ n → ∃ p ∈ S₀, n % multOrderTwo p = r p := by
    intro n hn
    rcases hcov.2 n hn with ⟨p, hpS, hpdvd⟩
    have hp2 : p ≠ 2 := by
      intro h2; subst h2
      exact not_two_dvd_sierpinskiTerm k hn hpdvd
    have hpS₀ : p ∈ S₀ := Finset.mem_filter.mpr ⟨hpS, hp2⟩
    refine ⟨p, hpS₀, ?_⟩
    have hex : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ p ∣ k * 2 ^ n₀ + 1 := ⟨n, hn, hpdvd⟩
    dsimp only [r]
    simp only [hex, ↓reduceDIte]
    have hmeq := sierpinski_residue_unique_mod_multOrderTwo (hcov.1 p hpS) hp2 hpdvd hex.choose_spec.2
    exact hmeq
  have h6 : 6 ≤ S₀.card := no_residue_covering_le_five hprime hres
  exact le_trans h6 (Finset.card_le_card (Finset.filter_subset _ _))

private theorem mod_pow_two_dvd_of_mod_two_four {n r p : ℕ} (hp : p ∣ 2 ^ 24 - 1)
    (hr : n % 24 = r) (hd : p ∣ 509203 * 2 ^ r - 1) :
    p ∣ 509203 * 2 ^ n - 1 := by
  have h1 : 2 ^ n ≡ 2 ^ r [MOD p] := by
    have hdiv : ∃ q, n = 24 * q + r := ⟨n / 24, by omega⟩
    rcases hdiv with ⟨q, rfl⟩
    rw [pow_add, pow_mul]
    have h24 : 2 ^ 24 ≡ 1 [MOD p] := by
      have hge1 : 1 ≤ 2 ^ 24 := by decide
      exact ((Nat.modEq_iff_dvd' hge1).mpr (by simpa using hp)).symm
    simpa [one_pow, one_mul] using (h24.pow q).mul_right (2 ^ r)
  have h2 : 509203 * 2 ^ n ≡ 509203 * 2 ^ r [MOD p] := h1.mul_left 509203
  have hge_n : 1 ≤ 509203 * 2 ^ n := Nat.mul_pos (by decide) (pow_pos (by decide) _)
  have hge_r : 1 ≤ 509203 * 2 ^ r := Nat.mul_pos (by decide) (pow_pos (by decide) _)
  have hmod_1 : 509203 * 2 ^ n ≡ 1 [MOD p] := h2.trans ((Nat.modEq_iff_dvd' hge_r).mpr hd).symm
  exact (Nat.modEq_iff_dvd' hge_n).mp hmod_1.symm

private theorem riesel_landmark_check_cases :
    ∀ r : Fin 24, ∃ p ∈ ({3, 5, 7, 13, 17, 241} : Finset ℕ),
      p ∣ 2 ^ 24 - 1 ∧ p ∣ 509203 * 2 ^ r.1 - 1 := by
  decide

set_option maxRecDepth 2048 in
/-- **Sharpness of the Six-Prime Barrier**: Riesel's classical least Riesel number `k = 509203`
is covered by the 6-prime set `{3, 5, 7, 13, 17, 241}` (`S.card = 6`). -/
theorem card_six_riesel_covering_landmark :
    IsRieselPrimeCoveringSet 509203 ({3, 5, 7, 13, 17, 241} : Finset ℕ) ∧
    ({3, 5, 7, 13, 17, 241} : Finset ℕ).card = 6 := by
  refine ⟨⟨?_, ?_⟩, by decide⟩
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro n _
    rcases riesel_landmark_check_cases ⟨n % 24, Nat.mod_lt n (by decide)⟩ with
      ⟨p, hpS, hp24, hpr⟩
    exact ⟨p, hpS, mod_pow_two_dvd_of_mod_two_four hp24 rfl hpr⟩

end TruthMines.RieselNumberProblem

