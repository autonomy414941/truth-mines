import TruthMines.TotientDivisorJumpShifts.UnconditionalNonMultipleOfFour

/-!
# Sharp Non-Squarefree Obstruction to Blume–Mayle Theorem 1 and `Ω ≤ 3` Threshold `h = 852`

Blume and Mayle (`arXiv:2612.11267v1`, Theorem 1, December 2026) proved that if `8 ∤ h` and
both `n` and `n + h` are **squarefree** composite integers satisfying `SimultaneousJump n h`,
then `n` and `n + h` are semiprimes arising from a prime quadruplet (`4 ∣ h`, `h ≥ 12`).

In this module we prove that the squarefree hypothesis in Blume–Mayle Theorem 1 is **necessary**
whenever `h ≡ 4 (mod 8)` and establish the complete classification and sharp shift threshold
for all composite simultaneous jumps with at most three prime factors counted with multiplicity
(`Ω(n) ≤ 3` and `Ω(n + h) ≤ 3`, not both squarefree):

* Every such solution has odd orientation `n = r₁ * r₂ * r₃` and `n + h = p ^ 2 * q`, where
  `3 ≤ r₁ < r₂ < r₃` and `p ≠ q` are odd primes (no `p^3`, no `p^2 * q` on both sides, no even
  solution `(2 * r₂ * r₃, 4 * q)`, and no reverse orientation `p^2 * q < r₁ * r₂ * r₃`).
* Every such solution satisfies the exact rational parametrization in `p`, `d = r₁ + r₂ - 2p - 1`,
  and `w = r₂ - r₁`, forcing `852 ≤ h` cleanly.
* The minimum `h = 852` is attained at `(n, n + 852) = (2431, 3283) = (11 * 13 * 17, 7^2 * 67)`,
  where `¬ 8 ∣ 852`, giving a sharp obstruction to dropping the squarefree hypothesis in
  Blume–Mayle Theorem 1.
* Allowing `Ω(n) = 5` yields an even smaller `8 ∤ h` counterexample at `h = 588`:
  `(26411, 26999) = (7^4 * 11, 7^2 * 19 * 29)`.
-/

set_option autoImplicit false

namespace TruthMines.TotientDivisorJumpShifts

/-- Number of prime factors counted with multiplicity (`Ω(m)`). -/
def omegaCount (m : ℕ) : ℕ := m.primeFactorsList.length

/-! ## Certified numerical witnesses (`h = 852` and `h = 588`) -/

private theorem prime_7 : Nat.Prime 7 := by decide
private theorem prime_11 : Nat.Prime 11 := by decide
private theorem prime_13 : Nat.Prime 13 := by decide
private theorem prime_17 : Nat.Prime 17 := by decide
private theorem prime_19 : Nat.Prime 19 := by decide
private theorem prime_29 : Nat.Prime 29 := by decide
private theorem prime_67 : Nat.Prime 67 := by decide

theorem witness_2431_3283_jump :
    SimultaneousJump 2431 852 ∧ ¬ 8 ∣ 852 ∧
      IsCompositeNat 2431 ∧ IsCompositeNat 3283 ∧ ¬ Squarefree 3283 := by
  have hphi1 : Nat.totient (11 * 13 * 17) = 1920 := by
    have hc1 : Nat.Coprime (11 * 13) 17 := by decide
    have hc2 : Nat.Coprime 11 13 := by decide
    rw [Nat.totient_mul hc1, Nat.totient_mul hc2,
        Nat.totient_prime prime_11, Nat.totient_prime prime_13, Nat.totient_prime prime_17]
  have hphi2 : Nat.totient (7 ^ 2 * 67) = 2772 := by
    have hc : Nat.Coprime (7 ^ 2) 67 := by decide
    rw [Nat.totient_mul hc, Nat.totient_prime_pow prime_7 (by decide), Nat.totient_prime prime_67]
    norm_num
  have hsig1 : divisorSum (11 * 13 * 17) = 3024 := by
    have hc1 : Nat.Coprime (11 * 13) 17 := by decide
    have hc2 : Nat.Coprime 11 13 := by decide
    rw [divisorSum_mul_of_coprime hc1, divisorSum_mul_of_coprime hc2,
        divisorSum_prime prime_11, divisorSum_prime prime_13, divisorSum_prime prime_17]
  have hsig2 : divisorSum (7 ^ 2 * 67) = 3876 := by
    have hc : Nat.Coprime (7 ^ 2) 67 := by decide
    rw [divisorSum_mul_of_coprime hc, divisorSum_prime_sq prime_7, divisorSum_prime prime_67]
    norm_num
  have h1 : (2431 : ℕ) = 11 * 13 * 17 := by norm_num
  have h2 : (2431 + 852 : ℕ) = 7 ^ 2 * 67 := by norm_num
  refine ⟨⟨?_, ?_⟩, by decide, ⟨by decide, fun hp => by
      have : 11 ∣ 2431 := ⟨13 * 17, by norm_num⟩
      rcases (Nat.dvd_prime hp).mp this with h11 | h11 <;> omega⟩,
    ⟨by decide, fun hp => by
      have : 7 ∣ 3283 := ⟨7 * 67, by norm_num⟩
      rcases (Nat.dvd_prime hp).mp this with h7 | h7 <;> omega⟩,
    fun hsf => by
      have h7 : 7 * 7 ∣ 3283 := ⟨67, by norm_num⟩
      exact absurd (hsf 7 h7) (by decide)⟩
  · rw [h2, h1, hphi1, hphi2]
  · rw [h2, h1, hsig1, hsig2]

theorem witness_26411_26999_jump :
    SimultaneousJump 26411 588 ∧ ¬ 8 ∣ 588 ∧
      ¬ Squarefree 26411 ∧ ¬ Squarefree 26999 := by
  have hphi1 : Nat.totient (7 ^ 4 * 11) = 20580 := by
    have hc : Nat.Coprime (7 ^ 4) 11 := by decide
    rw [Nat.totient_mul hc, Nat.totient_prime_pow prime_7 (by decide), Nat.totient_prime prime_11]
    norm_num
  have hphi2 : Nat.totient (7 ^ 2 * 19 * 29) = 21168 := by
    have hc1 : Nat.Coprime (7 ^ 2 * 19) 29 := by decide
    have hc2 : Nat.Coprime (7 ^ 2) 19 := by decide
    rw [Nat.totient_mul hc1, Nat.totient_mul hc2,
        Nat.totient_prime_pow prime_7 (by decide), Nat.totient_prime prime_19,
        Nat.totient_prime prime_29]
    norm_num
  have hsig1 : divisorSum (7 ^ 4 * 11) = 33612 := by
    have hc : Nat.Coprime (7 ^ 4) 11 := by decide
    rw [divisorSum_mul_of_coprime hc, divisorSum_prime_pow prime_7,
        divisorSum_prime prime_11]
    norm_num [Finset.sum_range_succ]
  have hsig2 : divisorSum (7 ^ 2 * 19 * 29) = 34200 := by
    have hc1 : Nat.Coprime (7 ^ 2 * 19) 29 := by decide
    have hc2 : Nat.Coprime (7 ^ 2) 19 := by decide
    rw [divisorSum_mul_of_coprime hc1, divisorSum_mul_of_coprime hc2,
        divisorSum_prime_sq prime_7, divisorSum_prime prime_19, divisorSum_prime prime_29]
    norm_num
  have h1 : (26411 : ℕ) = 7 ^ 4 * 11 := by norm_num
  have h2 : (26411 + 588 : ℕ) = 7 ^ 2 * 19 * 29 := by norm_num
  refine ⟨⟨?_, ?_⟩, by decide,
    fun hsf => absurd (hsf 7 ⟨7 ^ 2 * 11, by norm_num⟩) (by decide),
    fun hsf => absurd (hsf 7 ⟨19 * 29, by norm_num⟩) (by decide)⟩
  · rw [h2, h1, hphi1, hphi2]
  · rw [h2, h1, hsig1, hsig2]

/-! ## Classification of composite integers with `Ω(m) ≤ 3` -/

private theorem sort_three_primes {a b c : ℕ}
    (ha : Nat.Prime a) (hb : Nat.Prime b) (hc : Nat.Prime c) :
    (a = b ∧ b = c ∧ a * b * c = a ^ 3) ∨
    (∃ p q, Nat.Prime p ∧ Nat.Prime q ∧ p ≠ q ∧ a * b * c = p ^ 2 * q) ∨
    (∃ r₁ r₂ r₃, Nat.Prime r₁ ∧ Nat.Prime r₂ ∧ Nat.Prime r₃ ∧
      r₁ < r₂ ∧ r₂ < r₃ ∧ a * b * c = r₁ * r₂ * r₃) := by
  by_cases hab : a = b
  · subst hab
    by_cases hac : a = c
    · subst hac; left; exact ⟨rfl, rfl, by ring⟩
    · right; left; exact ⟨a, c, ha, hc, hac, by ring⟩
  · by_cases hac : a = c
    · subst hac
      right; left; exact ⟨a, b, ha, hb, hab, by ring⟩
    · by_cases hbc : b = c
      · subst hbc
        right; left; exact ⟨b, a, hb, ha, Ne.symm hab, by ring⟩
      · right; right
        rcases lt_or_gt_of_ne hab with h1 | h1 <;>
          rcases lt_or_gt_of_ne hac with h2 | h2 <;>
          rcases lt_or_gt_of_ne hbc with h3 | h3
        · exact ⟨a, b, c, ha, hb, hc, h1, h3, rfl⟩
        · exact ⟨a, c, b, ha, hc, hb, h2, h3, by ring⟩
        · omega
        · exact ⟨c, a, b, hc, ha, hb, h2, h1, by ring⟩
        · exact ⟨b, a, c, hb, ha, hc, h1, h2, by ring⟩
        · omega
        · exact ⟨b, c, a, hb, hc, ha, h3, h2, by ring⟩
        · exact ⟨c, b, a, hc, hb, ha, h3, h1, by ring⟩

theorem composite_omegaCount_le_three_shapes {m : ℕ}
    (hm : IsCompositeNat m) (hom : omegaCount m ≤ 3) :
    (∃ p, Nat.Prime p ∧ m = p ^ 2) ∨
    (∃ p q, Nat.Prime p ∧ Nat.Prime q ∧ p < q ∧ m = p * q) ∨
    (∃ p, Nat.Prime p ∧ m = p ^ 3) ∨
    (∃ p q, Nat.Prime p ∧ Nat.Prime q ∧ p ≠ q ∧ m = p ^ 2 * q) ∨
    (∃ r₁ r₂ r₃, Nat.Prime r₁ ∧ Nat.Prime r₂ ∧ Nat.Prime r₃ ∧
      r₁ < r₂ ∧ r₂ < r₃ ∧ m = r₁ * r₂ * r₃) := by
  have hm0 : m ≠ 0 := by have := hm.1; omega
  have hprod : m.primeFactorsList.prod = m := Nat.prod_primeFactorsList hm0
  have hmem : ∀ x ∈ m.primeFactorsList, Nat.Prime x :=
    fun x hx => Nat.prime_of_mem_primeFactorsList hx
  unfold omegaCount at hom
  rcases hL : m.primeFactorsList with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | d⟩⟩⟩
  · rw [hL, List.prod_nil] at hprod; have := hm.1; omega
  · rw [hL, List.prod_singleton] at hprod
    have ha : Nat.Prime a := hmem a (by simp [hL])
    subst hprod; exact absurd ha hm.2
  · rw [hL, List.prod_cons, List.prod_singleton] at hprod
    have ha : Nat.Prime a := hmem a (by simp [hL])
    have hb : Nat.Prime b := hmem b (by simp [hL])
    rcases lt_trichotomy a b with hab | rfl | hba
    · right; left; exact ⟨a, b, ha, hb, hab, hprod.symm⟩
    · left; exact ⟨a, ha, by rw [← hprod]; ring⟩
    · right; left; exact ⟨b, a, hb, ha, hba, by rw [← hprod]; ring⟩
  · rw [hL, List.prod_cons, List.prod_cons, List.prod_singleton] at hprod
    have ha : Nat.Prime a := hmem a (by simp [hL])
    have hb : Nat.Prime b := hmem b (by simp [hL])
    have hc : Nat.Prime c := hmem c (by simp [hL])
    rcases sort_three_primes ha hb hc with ⟨_, _, h3⟩ | ⟨p, q, hp, hq, hpq, hp2q⟩ |
        ⟨r₁, r₂, r₃, h1, h2, h3, hr12, hr23, hr3⟩
    · right; right; left; exact ⟨a, ha, by rw [← hprod, ← h3]; ring⟩
    · right; right; right; left; exact ⟨p, q, hp, hq, hpq, by rw [← hprod, ← hp2q]; ring⟩
    · right; right; right; right
      exact ⟨r₁, r₂, r₃, h1, h2, h3, hr12, hr23, by rw [← hprod, ← hr3]; ring⟩
  · simp [hL] at hom; omega

/-! ## Cototient, aliquot sum, and defect formulas for `Ω ≤ 3` shapes -/

private theorem three_distinct_primes_invariants {r₁ r₂ r₃ : ℕ}
    (h1 : Nat.Prime r₁) (h2 : Nat.Prime r₂) (h3 : Nat.Prime r₃)
    (h12 : r₁ < r₂) (h23 : r₂ < r₃) :
    r₁ * r₂ * r₃ - Nat.totient (r₁ * r₂ * r₃) =
      r₁ * r₂ + r₁ * r₃ + r₂ * r₃ + 1 - (r₁ + r₂ + r₃) ∧
    divisorSum (r₁ * r₂ * r₃) - r₁ * r₂ * r₃ =
      r₁ * r₂ + r₁ * r₃ + r₂ * r₃ + r₁ + r₂ + r₃ + 1 ∧
    jumpDefect (r₁ * r₂ * r₃) = 2 * (r₁ + r₂ + r₃) := by
  have cop_lt : ∀ x y : ℕ, Nat.Prime x → Nat.Prime y → x < y → Nat.Coprime x y := by
    intro x y hx hy hlt
    exact (hx.coprime_iff_not_dvd).mpr (fun hd => by
      rcases hy.eq_one_or_self_of_dvd x hd with h1 | h2
      · exact hx.ne_one h1
      · omega)
  have hc12 : Nat.Coprime r₁ r₂ := cop_lt r₁ r₂ h1 h2 h12
  have hc13 : Nat.Coprime r₁ r₃ := cop_lt r₁ r₃ h1 h3 (by omega)
  have hc23 : Nat.Coprime r₂ r₃ := cop_lt r₂ r₃ h2 h3 h23
  have hc12_3 : Nat.Coprime (r₁ * r₂) r₃ := hc13.mul_left hc23
  have hphi : Nat.totient (r₁ * r₂ * r₃) = (r₁ - 1) * (r₂ - 1) * (r₃ - 1) := by
    rw [Nat.totient_mul hc12_3, Nat.totient_mul hc12,
        Nat.totient_prime h1, Nat.totient_prime h2, Nat.totient_prime h3]
  have hsig : divisorSum (r₁ * r₂ * r₃) = (r₁ + 1) * (r₂ + 1) * (r₃ + 1) := by
    rw [divisorSum_mul_of_coprime hc12_3, divisorSum_mul_of_coprime hc12,
        divisorSum_prime h1, divisorSum_prime h2, divisorSum_prime h3]
  obtain ⟨a, rfl⟩ : ∃ a, r₁ = a + 2 := ⟨r₁ - 2, by have := h1.two_le; omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, r₂ = b + 2 := ⟨r₂ - 2, by have := h2.two_le; omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, r₃ = c + 2 := ⟨r₃ - 2, by have := h3.two_le; omega⟩
  have hsub2 : ∀ x : ℕ, x + 2 - 1 = x + 1 := fun x => by omega
  simp only [hsub2] at hphi
  have hle_phi : (a + 1) * (b + 1) * (c + 1) ≤ (a + 2) * (b + 2) * (c + 2) :=
    Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  have hle_sum : a + 2 + (b + 2) + (c + 2) ≤
      (a + 2) * (b + 2) + (a + 2) * (c + 2) + (b + 2) * (c + 2) + 1 := by nlinarith
  have hle_sig : (a + 2) * (b + 2) * (c + 2) ≤ (a + 3) * (b + 3) * (c + 3) :=
    Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  have hcot : (a + 2) * (b + 2) * (c + 2) - (a + 1) * (b + 1) * (c + 1) =
      (a + 2) * (b + 2) + (a + 2) * (c + 2) + (b + 2) * (c + 2) + 1 -
        (a + 2 + (b + 2) + (c + 2)) := by
    zify [hle_phi, hle_sum]; ring
  have hali : (a + 3) * (b + 3) * (c + 3) - (a + 2) * (b + 2) * (c + 2) =
      (a + 2) * (b + 2) + (a + 2) * (c + 2) + (b + 2) * (c + 2) +
        (a + 2) + (b + 2) + (c + 2) + 1 := by
    zify [hle_sig]; ring
  refine ⟨by rw [hphi, hcot], by rw [hsig, hali], ?_⟩
  unfold jumpDefect
  rw [hphi, hsig]
  have h2m : 2 * ((a + 2) * (b + 2) * (c + 2)) ≤
      (a + 1) * (b + 1) * (c + 1) + (a + 3) * (b + 3) * (c + 3) := by nlinarith
  zify [h2m]; ring

private theorem prime_sq_mul_prime_invariants {p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q) :
    p ^ 2 * q - Nat.totient (p ^ 2 * q) = p * (p + q - 1) ∧
    divisorSum (p ^ 2 * q) - p ^ 2 * q = p ^ 2 + (p + 1) * q + p + 1 ∧
    jumpDefect (p ^ 2 * q) = 2 * p + q + 1 := by
  have hc : Nat.Coprime (p ^ 2) q :=
    ((hp.coprime_iff_not_dvd).mpr (fun hd =>
      hpq ((Nat.Prime.dvd_iff_eq hq hp.ne_one).mp hd).symm)).pow_left 2
  have hphi : Nat.totient (p ^ 2 * q) = p * (p - 1) * (q - 1) := by
    rw [Nat.totient_mul hc, Nat.totient_prime_pow hp (by decide), Nat.totient_prime hq]
    rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one, mul_assoc]
  have hsig : divisorSum (p ^ 2 * q) = (p ^ 2 + p + 1) * (q + 1) := by
    rw [divisorSum_mul_of_coprime hc, divisorSum_prime_sq hp, divisorSum_prime hq]
  obtain ⟨a, rfl⟩ : ∃ a, p = a + 2 := ⟨p - 2, by have := hp.two_le; omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, q = b + 2 := ⟨q - 2, by have := hq.two_le; omega⟩
  have hsub2 : ∀ x : ℕ, x + 2 - 1 = x + 1 := fun x => by omega
  simp only [hsub2] at hphi
  have hle_phi : (a + 2) * (a + 1) * (b + 1) ≤ (a + 2) ^ 2 * (b + 2) := by nlinarith
  have hle_sum : 1 ≤ a + 2 + (b + 2) := by omega
  have hle_sig : (a + 2) ^ 2 * (b + 2) ≤ ((a + 2) ^ 2 + (a + 2) + 1) * (b + 3) := by nlinarith
  have hcot : (a + 2) ^ 2 * (b + 2) - (a + 2) * (a + 1) * (b + 1) =
      (a + 2) * (a + 2 + (b + 2) - 1) := by
    zify [hle_phi, hle_sum]; ring
  have hali : ((a + 2) ^ 2 + (a + 2) + 1) * (b + 3) - (a + 2) ^ 2 * (b + 2) =
      (a + 2) ^ 2 + (a + 2 + 1) * (b + 2) + (a + 2) + 1 := by
    zify [hle_sig]; ring
  refine ⟨by rw [hphi, hcot], by rw [hsig, hali], ?_⟩
  unfold jumpDefect
  rw [hphi, hsig]
  have h2m : 2 * ((a + 2) ^ 2 * (b + 2)) ≤
      (a + 2) * (a + 1) * (b + 1) + ((a + 2) ^ 2 + (a + 2) + 1) * (b + 3) := by nlinarith
  zify [h2m]; ring

private theorem prime_cube_invariants {p : ℕ} (hp : Nat.Prime p) :
    p ^ 3 - Nat.totient (p ^ 3) = p ^ 2 ∧
    divisorSum (p ^ 3) - p ^ 3 = p ^ 2 + p + 1 ∧
    jumpDefect (p ^ 3) = p + 1 := by
  have hphi : Nat.totient (p ^ 3) = p ^ 2 * (p - 1) := by
    rw [Nat.totient_prime_pow hp (by decide)]
  have hsig : divisorSum (p ^ 3) = p ^ 3 + p ^ 2 + p + 1 := by
    rw [divisorSum_prime_pow hp]
    simp [Finset.sum_range_succ]; ring
  obtain ⟨a, rfl⟩ : ∃ a, p = a + 2 := ⟨p - 2, by have := hp.two_le; omega⟩
  have hsub2 : ∀ x : ℕ, x + 2 - 1 = x + 1 := fun x => by omega
  simp only [hsub2] at hphi
  have hle_phi : (a + 2) ^ 2 * (a + 1) ≤ (a + 2) ^ 3 := by nlinarith
  have hcot : (a + 2) ^ 3 - (a + 2) ^ 2 * (a + 1) = (a + 2) ^ 2 := by
    zify [hle_phi]; ring
  have hali : (a + 2) ^ 3 + (a + 2) ^ 2 + (a + 2) + 1 - (a + 2) ^ 3 =
      (a + 2) ^ 2 + (a + 2) + 1 := by omega
  refine ⟨by rw [hphi, hcot], by rw [hsig, hali], ?_⟩
  unfold jumpDefect
  rw [hphi, hsig]
  have h2m : 2 * (a + 2) ^ 3 ≤
      (a + 2) ^ 2 * (a + 1) + ((a + 2) ^ 3 + (a + 2) ^ 2 + (a + 2) + 1) := by nlinarith
  zify [h2m]; ring

/-! ## Excluding non-`(r₁ r₂ r₃, p^2 q)` shapes among `Ω ≤ 3` -/

private theorem no_prime_cube_with_omega_le_three {p N h : ℕ}
    (hp : Nat.Prime p) (hN : IsCompositeNat N) (homN : omegaCount N ≤ 3)
    (hh : 1 ≤ h) (hdist : N = p ^ 3 + h ∨ p ^ 3 = N + h)
    (hcot : N - Nat.totient N = p ^ 3 - Nat.totient (p ^ 3))
    (hdef : jumpDefect N = jumpDefect (p ^ 3)) :
    False := by
  have hp3_pos : 1 ≤ p ^ 3 := Nat.one_le_pow 3 p hp.pos
  have hN_pos : 1 ≤ N := by have := hN.1; omega
  obtain ⟨hcotM, _, hdefM⟩ := prime_cube_invariants hp
  rcases composite_omegaCount_le_three_shapes hN homN with
      ⟨q, hq, rfl⟩ | ⟨q₁, q₂, hq1, hq2, hq12, rfl⟩ | ⟨q, hq, rfl⟩ |
      ⟨q, r, hq, hr, hqr, rfl⟩ | ⟨r₁, r₂, r₃, h1, h2, h3, hr12, hr23, rfl⟩
  · have hp3_ge2 : 2 ≤ p ^ 3 := by have := hp.two_le; nlinarith
    have hN_ge2 : 2 ≤ q ^ 2 := by have := hq.two_le; nlinarith
    rcases hdist with hd | hd
    · refine not_prime_sq_right_of_simultaneousJump hp3_pos hq hh hd.symm ⟨?_, ?_⟩
      · rw [← hd]; have := Nat.totient_le (p ^ 3); have := Nat.totient_le (q ^ 2); omega
      · rw [← hd]; unfold jumpDefect at hdef
        have := Nat.totient_le (p ^ 3); have := Nat.totient_le (q ^ 2)
        have := add_one_le_divisorSum hp3_ge2; have := add_one_le_divisorSum hN_ge2; omega
    · refine not_prime_sq_left_of_simultaneousJump hq hh ⟨?_, ?_⟩
      · rw [← hd]; have := Nat.totient_le (p ^ 3); have := Nat.totient_le (q ^ 2); omega
      · rw [← hd]; unfold jumpDefect at hdef
        have := Nat.totient_le (p ^ 3); have := Nat.totient_le (q ^ 2)
        have := add_one_le_divisorSum hp3_ge2; have := add_one_le_divisorSum hN_ge2; omega
  · have hdefN : jumpDefect (q₁ * q₂) = 2 :=
      (jumpDefect_eq_two_iff_squarefree_semiprime hN_pos).mpr ⟨q₁, q₂, hq1, hq2, hq12, rfl⟩
    have := hp.two_le
    omega
  · obtain ⟨_, _, hdefN⟩ := prime_cube_invariants hq
    have : p = q := by omega
    subst this; omega
  · obtain ⟨hcotN, _, hdefN⟩ := prime_sq_mul_prime_invariants hq hr hqr
    rw [hcotN, hcotM] at hcot
    rw [hdefN, hdefM] at hdef
    have hq2 := hq.two_le
    have hr2 := hr.two_le
    have hp_eq : p = 2 * q + r := by omega
    rw [hp_eq] at hcot
    have hqr_ge1 : 1 ≤ q + r := by omega
    zify [hqr_ge1] at hcot
    nlinarith
  · obtain ⟨hcotN, _, hdefN⟩ := three_distinct_primes_invariants h1 h2 h3 hr12 hr23
    have hp_eq : p + 1 = 2 * (r₁ + r₂ + r₃) := by omega
    have h1_le := h1.two_le
    have h2_le := h2.two_le
    have h3_le := h3.two_le
    have hsum_le : r₁ + r₂ + r₃ ≤ r₁ * r₂ + r₁ * r₃ + r₂ * r₃ + 1 := by nlinarith
    rw [hcotN, hcotM] at hcot
    zify [hsum_le] at hcot hp_eq
    nlinarith

private theorem no_pair_prime_sq_mul_prime {p₁ q₁ p₂ q₂ h : ℕ}
    (hp1 : Nat.Prime p₁) (hq1 : Nat.Prime q₁) (hpq1 : p₁ ≠ q₁)
    (hp2 : Nat.Prime p₂) (hq2 : Nat.Prime q₂) (hpq2 : p₂ ≠ q₂)
    (hh : 1 ≤ h) (hdist : p₂ ^ 2 * q₂ = p₁ ^ 2 * q₁ + h ∨ p₁ ^ 2 * q₁ = p₂ ^ 2 * q₂ + h)
    (hcot : p₂ ^ 2 * q₂ - Nat.totient (p₂ ^ 2 * q₂) =
            p₁ ^ 2 * q₁ - Nat.totient (p₁ ^ 2 * q₁))
    (hdef : jumpDefect (p₂ ^ 2 * q₂) = jumpDefect (p₁ ^ 2 * q₁)) :
    False := by
  obtain ⟨hc1, _, hd1⟩ := prime_sq_mul_prime_invariants hp1 hq1 hpq1
  obtain ⟨hc2, _, hd2⟩ := prime_sq_mul_prime_invariants hp2 hq2 hpq2
  have hsum : 2 * p₁ + q₁ = 2 * p₂ + q₂ := by omega
  have h1_pos : 1 ≤ p₁ + q₁ := by have := hp1.two_le; have := hq1.two_le; omega
  have h2_pos : 1 ≤ p₂ + q₂ := by have := hp2.two_le; have := hq2.two_le; omega
  rw [hc1, hc2] at hcot
  zify [h1_pos, h2_pos] at hcot hsum
  have hfac : ((p₁ : ℤ) - p₂) * ((p₁ : ℤ) - (p₂ + q₂ - 1)) = 0 := by nlinarith
  rcases mul_eq_zero.mp hfac with hpeq | hp_alt
  · have hp_eq : p₁ = p₂ := by omega
    subst hp_eq
    have hq_eq : q₁ = q₂ := by omega
    subst hq_eq
    omega
  · have hq1_le : (q₁ : ℤ) ≤ 2 := by linarith
    have hq1_2 : q₁ = 2 := by have := hq1.two_le; omega
    have hq2_2 : q₂ = 2 := by have := hq2.two_le; linarith
    subst hq1_2; subst hq2_2
    have hp_succ : p₁ = p₂ + 1 := by omega
    rcases Nat.even_or_odd p₂ with he | ho
    · have : p₂ = 2 := (hp2.even_iff).mp he
      exact hpq2 this
    · have hp1_even : Even p₁ := by rcases ho with ⟨u, hu⟩; exact ⟨u + 1, by omega⟩
      have hp1_2 : p₁ = 2 := (hp1.even_iff).mp hp1_even
      omega

private theorem no_semiprime_with_prime_sq_mul_prime {s₁ s₂ p q : ℕ}
    (hs1 : Nat.Prime s₁) (hs2 : Nat.Prime s₂) (hs12 : s₁ < s₂)
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (hdef : jumpDefect (s₁ * s₂) = jumpDefect (p ^ 2 * q)) :
    False := by
  have hs_pos : 1 ≤ s₁ * s₂ := by have := hs1.two_le; have := hs2.two_le; nlinarith
  have hdS : jumpDefect (s₁ * s₂) = 2 :=
    (jumpDefect_eq_two_iff_squarefree_semiprime hs_pos).mpr ⟨s₁, s₂, hs1, hs2, hs12, rfl⟩
  obtain ⟨_, _, hdP⟩ := prime_sq_mul_prime_invariants hp hq hpq
  have := hp.two_le
  have := hq.two_le
  omega

/-! ## Exact `(r₁ r₂ r₃, p^2 q)` rigidity, oddness, orientation, and `852 ≤ h` -/

set_option maxHeartbeats 800000 in
private theorem three_primes_prime_sq_mul_prime_odd_and_d_pos {p q r₁ r₂ r₃ h : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (h1 : Nat.Prime r₁) (h2 : Nat.Prime r₂) (h3 : Nat.Prime r₃)
    (hr12 : r₁ < r₂) (hr23 : r₂ < r₃)
    (_hh : 1 ≤ h) (hdist : p ^ 2 * q = r₁ * r₂ * r₃ + h ∨ r₁ * r₂ * r₃ = p ^ 2 * q + h)
    (hcot : r₁ * r₂ * r₃ - Nat.totient (r₁ * r₂ * r₃) =
            p ^ 2 * q - Nat.totient (p ^ 2 * q))
    (hdef : jumpDefect (r₁ * r₂ * r₃) = jumpDefect (p ^ 2 * q)) :
    Odd p ∧ Odd q ∧ Odd r₁ ∧ Odd r₂ ∧ Odd r₃ ∧ 2 * p + 2 ≤ r₁ + r₂ := by
  obtain ⟨hcR, _, hdR⟩ := three_distinct_primes_invariants h1 h2 h3 hr12 hr23
  obtain ⟨hcP, _, hdP⟩ := prime_sq_mul_prime_invariants hp hq hpq
  have h1_le := h1.two_le
  have h2_le := h2.two_le
  have h3_le := h3.two_le
  have hp_le := hp.two_le
  have hq_le := hq.two_le
  have hsum_le : r₁ + r₂ + r₃ ≤ r₁ * r₂ + r₁ * r₃ + r₂ * r₃ + 1 := by nlinarith
  have hr12_ge : 4 ≤ r₁ * r₂ := by nlinarith
  have hr23_ge : 4 ≤ r₂ * r₃ := by nlinarith
  have hr123_ge : 8 ≤ r₁ * r₂ * r₃ := by nlinarith
  have hR_comp : IsCompositeNat (r₁ * r₂ * r₃) :=
    ⟨by omega, fun hpr => by
      have hdvd : r₁ ∣ r₁ * r₂ * r₃ := ⟨r₂ * r₃, by ring⟩
      rcases (Nat.dvd_prime hpr).mp hdvd with h_1 | h_eq
      · omega
      · have hlt : r₁ * 1 < r₁ * (r₂ * r₃) := Nat.mul_lt_mul_of_pos_left (by omega) h1.pos
        ring_nf at hlt; omega⟩
  have heven_h : Even h := by
    have hR_pos : 2 ≤ r₁ * r₂ * r₃ := by omega
    have hP_pos : 2 ≤ p ^ 2 * q := by nlinarith
    rcases hdist with hd | hd
    · have hj : SimultaneousJump (r₁ * r₂ * r₃) h := by
        refine ⟨?_, ?_⟩
        · rw [← hd]; have := Nat.totient_le (r₁ * r₂ * r₃); have := Nat.totient_le (p ^ 2 * q); omega
        · rw [← hd]; unfold jumpDefect at hdef
          have := Nat.totient_le (r₁ * r₂ * r₃); have := Nat.totient_le (p ^ 2 * q)
          have := add_one_le_divisorSum hR_pos; have := add_one_le_divisorSum hP_pos
          omega
      exact even_shift_of_composite_simultaneousJump hR_comp hj
    · have hP_comp : IsCompositeNat (p ^ 2 * q) :=
        ⟨by nlinarith, fun hpr => by
          have hdvd : p ∣ p ^ 2 * q := ⟨p * q, by ring⟩
          rcases (Nat.dvd_prime hpr).mp hdvd with h_1 | h_eq
          · omega
          · have hlt : p * 1 < p * (p * q) := Nat.mul_lt_mul_of_pos_left (by nlinarith) hp.pos
            ring_nf at hlt; omega⟩
      have hj : SimultaneousJump (p ^ 2 * q) h := by
        refine ⟨?_, ?_⟩
        · rw [← hd]; have := Nat.totient_le (r₁ * r₂ * r₃); have := Nat.totient_le (p ^ 2 * q); omega
        · rw [← hd]; unfold jumpDefect at hdef
          have := Nat.totient_le (r₁ * r₂ * r₃); have := Nat.totient_le (p ^ 2 * q)
          have := add_one_le_divisorSum hR_pos; have := add_one_le_divisorSum hP_pos
          omega
      exact even_shift_of_composite_simultaneousJump hP_comp hj
  rw [hcR, hcP] at hcot
  rw [hdR, hdP] at hdef
  have hq_eq : q + 1 + 2 * p = 2 * (r₁ + r₂ + r₃) := by omega
  -- Exclude p = 2
  have hp_odd : Odd p := by
    rcases Nat.even_or_odd p with he | ho
    · exfalso
      have hp2 : p = 2 := (hp.even_iff).mp he
      subst hp2
      have hR_even : Even (r₁ * r₂ * r₃) := by
        rcases heven_h with ⟨u, hu⟩
        rcases hdist with hd | hd
        · exact ⟨2 * q - u, by omega⟩
        · exact ⟨2 * q + u, by omega⟩
      have hr1_2 : r₁ = 2 := by
        rcases Nat.even_or_odd r₁ with he1 | ho1
        · exact (h1.even_iff).mp he1
        · rcases Nat.even_or_odd r₂ with he2 | ho2
          · have := (h2.even_iff).mp he2; omega
          · rcases Nat.even_or_odd r₃ with he3 | ho3
            · have := (h3.even_iff).mp he3; omega
            · exfalso
              exact (Nat.not_even_iff_odd.mpr ((ho1.mul ho2).mul ho3)) hR_even
      subst hr1_2
      have h2q_ge1 : 1 ≤ 2 + q := by omega
      zify [hsum_le, h2q_ge1] at hcot hq_eq
      have hmul_eq : ((r₂ : ℤ) - 3) * ((r₃ : ℤ) - 3) = 10 := by linarith [hcot, hq_eq]
      have hr2_odd : Odd r₂ := by
        rcases Nat.even_or_odd r₂ with he2 | ho2
        · have := (h2.even_iff).mp he2; omega
        · exact ho2
      have hr3_odd : Odd r₃ := by
        rcases Nat.even_or_odd r₃ with he3 | ho3
        · have := (h3.even_iff).mp he3; omega
        · exact ho3
      rcases hr2_odd with ⟨u2, hu2⟩
      rcases hr3_odd with ⟨u3, hu3⟩
      have h4 : (4 : ℤ) * (((u2 : ℤ) - 1) * ((u3 : ℤ) - 1)) = 10 := by
        have hu2Z : (r₂ : ℤ) = 2 * u2 + 1 := by exact_mod_cast hu2
        have hu3Z : (r₃ : ℤ) = 2 * u3 + 1 := by exact_mod_cast hu3
        calc (4 : ℤ) * (((u2 : ℤ) - 1) * ((u3 : ℤ) - 1))
            = ((r₂ : ℤ) - 3) * ((r₃ : ℤ) - 3) := by rw [hu2Z, hu3Z]; ring
          _ = 10 := hmul_eq
      omega
    · exact ho
  -- Exclude r₁ = 2 (when p is odd)
  have hr1_odd : Odd r₁ := by
    rcases Nat.even_or_odd r₁ with he | ho
    · exfalso
      have hr1_2 : r₁ = 2 := (h1.even_iff).mp he
      subst hr1_2
      have hP_even : Even (p ^ 2 * q) := by
        rcases heven_h with ⟨u, hu⟩
        have h2mul : 2 * r₂ * r₃ = 2 * (r₂ * r₃) := by ring
        rcases hdist with hd | hd
        · exact ⟨r₂ * r₃ + u, by omega⟩
        · exact ⟨r₂ * r₃ - u, by omega⟩
      have hq2 : q = 2 := by
        rcases Nat.even_or_odd q with heq | hoq
        · exact (hq.even_iff).mp heq
        · exfalso
          exact (Nat.not_even_iff_odd.mpr ((hp_odd.pow).mul hoq)) hP_even
      subst hq2
      omega
    · exact ho
  have hr2_odd : Odd r₂ := by
    rcases Nat.even_or_odd r₂ with he | ho
    · have := (h2.even_iff).mp he; omega
    · exact ho
  have hr3_odd : Odd r₃ := by
    rcases Nat.even_or_odd r₃ with he | ho
    · have := (h3.even_iff).mp he; omega
    · exact ho
  have hq_odd : Odd q := by
    rcases Nat.even_or_odd q with he | ho
    · exfalso
      have hq2 : q = 2 := (hq.even_iff).mp he
      subst hq2
      have hR_odd : Odd (r₁ * r₂ * r₃) := (hr1_odd.mul hr2_odd).mul hr3_odd
      have hP_ev : Even (p ^ 2 * 2) := ⟨p ^ 2, by ring⟩
      rcases hR_odd with ⟨u, hu⟩
      rcases hP_ev with ⟨w, hw⟩
      rcases heven_h with ⟨v, hv⟩
      rcases hdist with hd | hd <;> omega
    · exact ho
  refine ⟨hp_odd, hq_odd, hr1_odd, hr2_odd, hr3_odd, ?_⟩
  -- Prove d = r₁ + r₂ - 2p - 1 ≥ 1
  by_contra hle_d
  have hd0 : (r₁ : ℤ) + r₂ - 2 * p - 1 ≤ 0 := by omega
  have hpq_ge1 : 1 ≤ p + q := by omega
  zify [hsum_le, hpq_ge1] at hcot hq_eq
  have hqZ : (q : ℤ) = 2 * ((r₁ : ℤ) + r₂ + r₃ - p) - 1 := by linarith only [hq_eq]
  have huZ : ((r₁ : ℤ) + r₂ - 2 * p - 1) * r₃ =
      -(p : ℤ) ^ 2 + 2 * p * (r₁ + r₂ - 1) - r₁ * r₂ + r₁ + r₂ - 1 := by
    rw [hqZ] at hcot
    linarith only [hcot]
  by_cases hp_big : (r₁ : ℤ) + r₂ ≤ p
  · have hr3_ge : (p : ℤ) + 2 - r₁ - r₂ ≤ r₃ := by omega
    have hmul_le : ((r₁ : ℤ) + r₂ - 2 * p - 1) * r₃ ≤
        ((r₁ : ℤ) + r₂ - 2 * p - 1) * (p + 2 - r₁ - r₂) :=
      mul_le_mul_of_nonpos_left hr3_ge hd0
    nlinarith [hmul_le, huZ, hp_le, h1_le, h2_le, hp_big]
  · have hmul_le : ((r₁ : ℤ) + r₂ - 2 * p - 1) * r₃ ≤
        ((r₁ : ℤ) + r₂ - 2 * p - 1) * r₂ :=
      mul_le_mul_of_nonpos_left (by omega) hd0
    have hp_mid : (r₁ : ℤ) + r₂ - 1 ≤ 2 * p ∧ (p : ℤ) < r₁ + r₂ := by omega
    -- Concave quadratic in p is strictly positive on [(r₁ + r₂ - 1)/2, r₁ + r₂]
    nlinarith [hmul_le, huZ, hp_mid.1, hp_mid.2, h1_le, h2_le, hr12,
      mul_nonneg (show 0 ≤ 2 * (p : ℤ) - (r₁ + r₂ - 1) by omega)
        (show 0 ≤ (r₁ : ℤ) + r₂ - p by omega)]

set_option maxHeartbeats 800000 in
private theorem param_identities_and_h_ge_852 {p q r₁ r₂ r₃ : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (h1 : Nat.Prime r₁) (h2 : Nat.Prime r₂) (h3 : Nat.Prime r₃)
    (hr12 : r₁ < r₂) (hr23 : r₂ < r₃)
    (hp_odd : Odd p) (hq_odd : Odd q)
    (hr1_odd : Odd r₁) (hr2_odd : Odd r₂) (hr3_odd : Odd r₃)
    (hd_ge : 2 * p + 2 ≤ r₁ + r₂)
    (hcot : r₁ * r₂ * r₃ - Nat.totient (r₁ * r₂ * r₃) =
            p ^ 2 * q - Nat.totient (p ^ 2 * q))
    (hdef : jumpDefect (r₁ * r₂ * r₃) = jumpDefect (p ^ 2 * q)) :
    r₁ * r₂ * r₃ < p ^ 2 * q ∧ 852 ≤ p ^ 2 * q - r₁ * r₂ * r₃ := by
  obtain ⟨hcR, _, hdR⟩ := three_distinct_primes_invariants h1 h2 h3 hr12 hr23
  obtain ⟨hcP, _, hdP⟩ := prime_sq_mul_prime_invariants hp hq hpq
  have h1_le := h1.two_le
  have h2_le := h2.two_le
  have h3_le := h3.two_le
  have hsum_le : r₁ + r₂ + r₃ ≤ r₁ * r₂ + r₁ * r₃ + r₂ * r₃ + 1 := by nlinarith
  rw [hcR, hcP] at hcot
  rw [hdR, hdP] at hdef
  have hq_eq : q + 1 + 2 * p = 2 * (r₁ + r₂ + r₃) := by omega
  set d : ℤ := (r₁ : ℤ) + r₂ - 2 * p - 1
  set w : ℤ := (r₂ : ℤ) - r₁
  have hp3 : (3 : ℤ) ≤ p := by rcases hp_odd with ⟨u, hu⟩; have := hp.two_le; omega
  have hr1_3 : (3 : ℤ) ≤ r₁ := by rcases hr1_odd with ⟨u, hu⟩; have := h1.two_le; omega
  have hd_odd : ∃ k : ℤ, d = 2 * k + 1 := by
    rcases hr1_odd with ⟨u, hu⟩
    rcases hr2_odd with ⟨v, hv⟩
    exact ⟨u + v - p, by dsimp [d]; omega⟩
  have hw_even : ∃ k : ℤ, w = 2 * k := by
    rcases hr1_odd with ⟨u, hu⟩
    rcases hr2_odd with ⟨v, hv⟩
    exact ⟨v - u, by dsimp [w]; omega⟩
  have hd1 : 1 ≤ d := by dsimp [d]; omega
  have hw2 : 2 ≤ w := by dsimp [w]; omega
  have hw_ub : w ≤ 2 * (p : ℤ) + d - 5 := by dsimp [d, w]; omega
  have hpq_ge1 : 1 ≤ p + q := by have := hp.two_le; have := hq.two_le; omega
  zify [hsum_le, hpq_ge1] at hcot hq_eq
  have hqZ : (q : ℤ) = 2 * ((r₁ : ℤ) + r₂ + r₃ - p) - 1 := by linarith
  have hdr3 : d * (r₃ : ℤ) = -(p : ℤ) ^ 2 + 2 * p * (r₁ + r₂ - 1) - r₁ * r₂ + r₁ + r₂ - 1 := by
    rw [hqZ] at hcot
    dsimp [d]; linarith
  -- Express r₁, r₂, d*r₃, d*q, and 16*d*(p^2*q - r₁*r₂*r₃) in terms of (p, d, w)
  have h2r1 : 2 * (r₁ : ℤ) = 2 * p + 1 + d - w := by dsimp [d, w]; ring
  have h2r2 : 2 * (r₂ : ℤ) = 2 * p + 1 + d + w := by dsimp [d, w]; ring
  have hr3_gt : (r₂ : ℤ) + 2 ≤ r₃ := by
    rcases hr2_odd with ⟨u, hu⟩
    rcases hr3_odd with ⟨v, hv⟩
    omega
  have h4dr3 : 4 * d * ((r₃ : ℤ) - r₂) =
      8 * (p : ℤ) ^ 2 + 4 * p + (w - d) ^ 2 - 4 * d ^ 2 - 1 := by
    calc 4 * d * ((r₃ : ℤ) - r₂) = 4 * (d * r₃) - 4 * d * r₂ := by ring
      _ = 4 * (-(p : ℤ) ^ 2 + 2 * p * (r₁ + r₂ - 1) - r₁ * r₂ + r₁ + r₂ - 1) - 4 * d * r₂ := by
            rw [hdr3]
      _ = 8 * (p : ℤ) ^ 2 + 4 * p + (w - d) ^ 2 - 4 * d ^ 2 - 1 := by
            dsimp [d, w]; ring
  have hgap_ge : 8 * d ≤ 8 * (p : ℤ) ^ 2 + 4 * p + (w - d) ^ 2 - 4 * d ^ 2 - 1 := by
    have h8le : 8 * d ≤ 4 * d * ((r₃ : ℤ) - r₂) := by nlinarith only [hd1, hr3_gt]
    linarith only [h8le, h4dr3]
  have hd_lt_2p : d < 2 * (p : ℤ) := by
    by_cases hwd : w ≤ d
    · have hsq : (w - d) ^ 2 ≤ (d - 2) ^ 2 := by nlinarith only [hw2, hwd]
      have h1 : 8 * d ≤ 8 * (p : ℤ) ^ 2 + 4 * p + (d - 2) ^ 2 - 4 * d ^ 2 - 1 := by linarith only [hgap_ge, hsq]
      nlinarith only [hp3, hd1, h1]
    · have hwd' : d < w := by omega
      have hsq : (w - d) ^ 2 ≤ (2 * (p : ℤ) - 5) ^ 2 := by nlinarith only [hw_ub, hwd']
      have h1 : 8 * d ≤ 8 * (p : ℤ) ^ 2 + 4 * p + (2 * (p : ℤ) - 5) ^ 2 - 4 * d ^ 2 - 1 := by linarith only [hgap_ge, hsq]
      nlinarith only [hp3, hd1, h1]
  have h16dh : 16 * d * ((p : ℤ) ^ 2 * q - r₁ * r₂ * r₃) =
      (w ^ 2 - d ^ 2 - 1) ^ 2 - 4 * d ^ 2 + 32 * (p : ℤ) ^ 4 + 16 * (d - 1) * p ^ 3 +
        (4 * d ^ 2 - 24 * d + 12 * w ^ 2 - 28) * p ^ 2 - 16 * d * (d + 1) * p := by
    rw [hqZ]
    calc 16 * d * ((p : ℤ) ^ 2 * (2 * (r₁ + r₂ + r₃ - p) - 1) - r₁ * r₂ * r₃)
        = (16 * p ^ 2 - 8 * r₁ * r₂) * (2 * (d * r₃)) +
            16 * d * (p ^ 2 * (2 * r₁ + 2 * r₂ - 2 * p - 1)) := by ring
      _ = (16 * p ^ 2 - 8 * r₁ * r₂) *
            (2 * (-(p : ℤ) ^ 2 + 2 * p * (r₁ + r₂ - 1) - r₁ * r₂ + r₁ + r₂ - 1)) +
            16 * d * (p ^ 2 * (2 * r₁ + 2 * r₂ - 2 * p - 1)) := by rw [hdr3]
      _ = (w ^ 2 - d ^ 2 - 1) ^ 2 - 4 * d ^ 2 + 32 * (p : ℤ) ^ 4 + 16 * (d - 1) * p ^ 3 +
            (4 * d ^ 2 - 24 * d + 12 * w ^ 2 - 28) * p ^ 2 - 16 * d * (d + 1) * p := by
          dsimp [d, w]; ring
  -- Monotonicity in w >= 2 whenever d < 2*p
  have hw_mono : (4 - d ^ 2 - 1) ^ 2 - 4 * d ^ 2 + 32 * (p : ℤ) ^ 4 + 16 * (d - 1) * p ^ 3 +
        (4 * d ^ 2 - 24 * d + 48 - 28) * p ^ 2 - 16 * d * (d + 1) * p ≤
      16 * d * ((p : ℤ) ^ 2 * q - r₁ * r₂ * r₃) := by
    rw [h16dh]
    have hdiff : ((w ^ 2 - d ^ 2 - 1) ^ 2 - 4 * d ^ 2 + 32 * (p : ℤ) ^ 4 + 16 * (d - 1) * p ^ 3 +
          (4 * d ^ 2 - 24 * d + 12 * w ^ 2 - 28) * p ^ 2 - 16 * d * (d + 1) * p) -
        ((4 - d ^ 2 - 1) ^ 2 - 4 * d ^ 2 + 32 * (p : ℤ) ^ 4 + 16 * (d - 1) * p ^ 3 +
          (4 * d ^ 2 - 24 * d + 48 - 28) * p ^ 2 - 16 * d * (d + 1) * p) =
        (w - 2) * (w + 2) * (12 * p ^ 2 - 2 * d ^ 2 + w ^ 2 + 2) := by ring
    have hd2_le : d ^ 2 ≤ 4 * (p : ℤ) ^ 2 := by nlinarith only [hd1, hd_lt_2p]
    have hw2_nn : 0 ≤ w ^ 2 := sq_nonneg w
    have hp2_nn : 0 ≤ (p : ℤ) ^ 2 := sq_nonneg (p : ℤ)
    have h12 : 0 ≤ 12 * (p : ℤ) ^ 2 - 2 * d ^ 2 + w ^ 2 + 2 := by
      linarith only [hd2_le, hw2_nn, hp2_nn]
    have hpos : 0 ≤ (w - 2) * (w + 2) * (12 * (p : ℤ) ^ 2 - 2 * d ^ 2 + w ^ 2 + 2) :=
      mul_nonneg (mul_nonneg (by omega) (by omega)) h12
    linarith only [hdiff, hpos]
  -- Check lower bound by cases on p: p = 3, p = 5, p = 7, p ≥ 9
  have h852 : 16 * d * 852 ≤ 16 * d * ((p : ℤ) ^ 2 * q - r₁ * r₂ * r₃) := by
    rcases lt_or_ge (p : ℤ) 9 with hp_lt9 | hp9
    · have hp_cases : p = 3 ∨ p = 5 ∨ p = 7 := by
        rcases hp_odd with ⟨kp, hkp⟩; omega
      rcases hp_cases with rfl | rfl | rfl
      · -- p = 3: d ∈ {1, 3, 5}
        exfalso
        push_cast at h2r1 h2r2 hdr3 hgap_ge hw_ub hd_lt_2p hq_eq
        have hd_set : d = 1 ∨ d = 3 ∨ d = 5 := by
          rcases hd_odd with ⟨k, hk⟩; omega
        rcases hd_set with hd_eq | hd_eq | hd_eq
        · have hw_eq : w = 2 := by rcases hw_even with ⟨k, hk⟩; omega
          have hr1Z : (r₁ : ℤ) = 3 := by linarith only [h2r1, hd_eq, hw_eq]
          have hr2Z : (r₂ : ℤ) = 5 := by linarith only [h2r2, hd_eq, hw_eq]
          have hr3Z : (r₃ : ℤ) = 25 := by
            have h1 : (1 : ℤ) * r₃ = 25 := by
              rw [← hd_eq, hdr3, hr1Z, hr2Z]; norm_num
            linarith only [h1]
          have hr3_eq : r₃ = 25 := by exact_mod_cast hr3Z
          subst hr3_eq; exact absurd h3 (by decide)
        · have hw_set : w = 2 ∨ w = 4 := by rcases hw_even with ⟨k, hk⟩; omega
          rcases hw_set with hw_eq | hw_eq
          · have hr1Z : (r₁ : ℤ) = 4 := by linarith only [h2r1, hd_eq, hw_eq]
            have hr1_eq : r₁ = 4 := by exact_mod_cast hr1Z
            subst hr1_eq; exact absurd h1 (by decide)
          · have hr1Z : (r₁ : ℤ) = 3 := by linarith only [h2r1, hd_eq, hw_eq]
            have hr2Z : (r₂ : ℤ) = 7 := by linarith only [h2r2, hd_eq, hw_eq]
            have hr3Z : (r₃ : ℤ) = 11 := by
              have h1 : (3 : ℤ) * r₃ = 33 := by
                rw [← hd_eq, hdr3, hr1Z, hr2Z]; norm_num
              linarith only [h1]
            have hqZ_val : (q : ℤ) = 35 := by linarith only [hq_eq, hr1Z, hr2Z, hr3Z]
            have hq_val : q = 35 := by exact_mod_cast hqZ_val
            subst hq_val; exact absurd hq (by decide)
        · have hgap5 : 8 * 5 ≤ 8 * (3 : ℤ) ^ 2 + 4 * 3 + (w - 5) ^ 2 - 4 * 5 ^ 2 - 1 := by
            rw [hd_eq] at hgap_ge; exact hgap_ge
          have hw_set : w = 2 ∨ w = 4 ∨ w = 6 := by rcases hw_even with ⟨k, hk⟩; omega
          rcases hw_set with hw_eq | hw_eq | hw_eq <;> (rw [hw_eq] at hgap5; norm_num at hgap5)
      · -- p = 5: d ∈ {1, 3, 5, 7, 9}
        exfalso
        push_cast at h2r1 h2r2 hdr3 hgap_ge hw_ub hd_lt_2p hq_eq
        have hd_set : d = 1 ∨ d = 3 ∨ d = 5 ∨ d = 7 ∨ d = 9 := by
          rcases hd_odd with ⟨k, hk⟩; omega
        rcases hd_set with hd_eq | hd_eq | hd_eq | hd_eq | hd_eq
        · have hw_set : w = 2 ∨ w = 4 ∨ w = 6 := by rcases hw_even with ⟨k, hk⟩; omega
          rcases hw_set with hw_eq | hw_eq | hw_eq
          · have hr1Z : (r₁ : ℤ) = 5 := by linarith only [h2r1, hd_eq, hw_eq]
            have hr2Z : (r₂ : ℤ) = 7 := by linarith only [h2r2, hd_eq, hw_eq]
            have hr3Z : (r₃ : ℤ) = 61 := by
              have h1 : (1 : ℤ) * r₃ = 61 := by
                rw [← hd_eq, hdr3, hr1Z, hr2Z]; norm_num
              linarith only [h1]
            have hqZ_135 : (q : ℤ) = 135 := by linarith only [hq_eq, hr1Z, hr2Z, hr3Z]
            have hq_135 : q = 135 := by exact_mod_cast hqZ_135
            subst hq_135; exact absurd hq (by decide)
          · have hr1Z : (r₁ : ℤ) = 4 := by linarith only [h2r1, hd_eq, hw_eq]
            have h1_4 : r₁ = 4 := by exact_mod_cast hr1Z
            subst h1_4; exact absurd h1 (by decide)
          · have hr2Z : (r₂ : ℤ) = 9 := by linarith only [h2r2, hd_eq, hw_eq]
            have h2_9 : r₂ = 9 := by exact_mod_cast hr2Z
            subst h2_9; exact absurd h2 (by decide)
        · have hw_set : w = 2 ∨ w = 4 ∨ w = 6 ∨ w = 8 := by rcases hw_even with ⟨k, hk⟩; omega
          rcases hw_set with hw_eq | hw_eq | hw_eq | hw_eq
          · have hr1Z : (r₁ : ℤ) = 6 := by linarith only [h2r1, hd_eq, hw_eq]
            have h1_6 : r₁ = 6 := by exact_mod_cast hr1Z
            subst h1_6; exact absurd h1 (by decide)
          · have hr2Z : (r₂ : ℤ) = 9 := by linarith only [h2r2, hd_eq, hw_eq]
            have h2_9 : r₂ = 9 := by exact_mod_cast hr2Z
            subst h2_9; exact absurd h2 (by decide)
          · have hr1Z : (r₁ : ℤ) = 4 := by linarith only [h2r1, hd_eq, hw_eq]
            have h1_4 : r₁ = 4 := by exact_mod_cast hr1Z
            subst h1_4; exact absurd h1 (by decide)
          · have hr1Z : (r₁ : ℤ) = 3 := by linarith only [h2r1, hd_eq, hw_eq]
            have hr2Z : (r₂ : ℤ) = 11 := by linarith only [h2r2, hd_eq, hw_eq]
            have h1 : (3 : ℤ) * r₃ = 85 := by
              rw [← hd_eq, hdr3, hr1Z, hr2Z]; norm_num
            omega
        · have hw_set : w = 2 ∨ w = 4 ∨ w = 6 ∨ w = 8 ∨ w = 10 := by
            rcases hw_even with ⟨k, hk⟩; omega
          rcases hw_set with hw_eq | hw_eq | hw_eq | hw_eq | hw_eq
          · have hr2Z : (r₂ : ℤ) = 9 := by linarith only [h2r2, hd_eq, hw_eq]
            have h2_9 : r₂ = 9 := by exact_mod_cast hr2Z
            subst h2_9; exact absurd h2 (by decide)
          · have hr1Z : (r₁ : ℤ) = 6 := by linarith only [h2r1, hd_eq, hw_eq]
            have h1_6 : r₁ = 6 := by exact_mod_cast hr1Z
            subst h1_6; exact absurd h1 (by decide)
          · have hr1Z : (r₁ : ℤ) = 5 := by linarith only [h2r1, hd_eq, hw_eq]
            have hr2Z : (r₂ : ℤ) = 11 := by linarith only [h2r2, hd_eq, hw_eq]
            have hr3Z : (r₃ : ℤ) = 17 := by
              have h1 : (5 : ℤ) * r₃ = 85 := by
                rw [← hd_eq, hdr3, hr1Z, hr2Z]; norm_num
              linarith only [h1]
            have hqZ_55 : (q : ℤ) = 55 := by linarith only [hq_eq, hr1Z, hr2Z, hr3Z]
            have hq_55 : q = 55 := by exact_mod_cast hqZ_55
            subst hq_55; exact absurd hq (by decide)
          · have hr1Z : (r₁ : ℤ) = 4 := by linarith only [h2r1, hd_eq, hw_eq]
            have h1_4 : r₁ = 4 := by exact_mod_cast hr1Z
            subst h1_4; exact absurd h1 (by decide)
          · have hr1Z : (r₁ : ℤ) = 3 := by linarith only [h2r1, hd_eq, hw_eq]
            have hr2Z : (r₂ : ℤ) = 13 := by linarith only [h2r2, hd_eq, hw_eq]
            have h1 : (5 : ℤ) * r₃ = 101 := by
              rw [← hd_eq, hdr3, hr1Z, hr2Z]; norm_num
            omega
        · have hgap7 : 8 * 7 ≤ 8 * (5 : ℤ) ^ 2 + 4 * 5 + (w - 7) ^ 2 - 4 * 7 ^ 2 - 1 := by
            rw [hd_eq] at hgap_ge; exact hgap_ge
          have hw_set : w = 2 ∨ w = 4 ∨ w = 6 ∨ w = 8 ∨ w = 10 ∨ w = 12 := by
            rcases hw_even with ⟨k, hk⟩; omega
          rcases hw_set with hw_eq | hw_eq | hw_eq | hw_eq | hw_eq | hw_eq
          · rw [hw_eq] at hgap7; norm_num at hgap7
          · rw [hw_eq] at hgap7; norm_num at hgap7
          · rw [hw_eq] at hgap7; norm_num at hgap7
          · rw [hw_eq] at hgap7; norm_num at hgap7
          · rw [hw_eq] at hgap7; norm_num at hgap7
          · have hr2Z : (r₂ : ℤ) = 15 := by linarith only [h2r2, hd_eq, hw_eq]
            have h2_15 : r₂ = 15 := by exact_mod_cast hr2Z
            subst h2_15; exact absurd h2 (by decide)
        · have hgap9 : 8 * 9 ≤ 8 * (5 : ℤ) ^ 2 + 4 * 5 + (w - 9) ^ 2 - 4 * 9 ^ 2 - 1 := by
            rw [hd_eq] at hgap_ge; exact hgap_ge
          have hw_le14 : w ≤ 14 := by linarith only [hw_ub, hd_eq]
          nlinarith only [hgap9, hw2, hw_le14]
      · -- p = 7: gap bound forces d ≤ 9, and for d ≤ 9 the w=2 polynomial is ≥ 13632 * d!
        push_cast at hgap_ge hw_mono hw_ub
        have hd_le9 : d ≤ 9 := by
          have hgap_p7 : 8 * d ≤ 419 + (w - d) ^ 2 - 4 * d ^ 2 := by
            linarith only [hgap_ge]
          have hd_le10 : d ≤ 10 := by
            by_cases hwd : w ≤ d
            · have hsq : (w - d) ^ 2 ≤ (d - 2) ^ 2 := by nlinarith only [hw2, hwd]
              nlinarith only [hd1, hgap_p7, hsq]
            · have hwd' : d < w := by omega
              have hw_ub7 : w ≤ d + 9 := by linarith only [hw_ub]
              have hsq : (w - d) ^ 2 ≤ 81 := by nlinarith only [hwd', hw_ub7]
              nlinarith only [hd1, hgap_p7, hsq]
          rcases hd_odd with ⟨k, hk⟩; omega
        have hpoly7 : (4 - d ^ 2 - 1) ^ 2 - 4 * d ^ 2 + 32 * (7 : ℤ) ^ 4 + 16 * (d - 1) * 7 ^ 3 +
            (4 * d ^ 2 - 24 * d + 48 - 28) * 7 ^ 2 - 16 * d * (d + 1) * 7 - 16 * d * 852 =
            (9 - d) * (8037 - 155 * d - 9 * d ^ 2 - d ^ 3) := by ring
        have hd2_81 : d ^ 2 ≤ 81 := by nlinarith only [hd1, hd_le9]
        have hd3_729 : d ^ 3 ≤ 729 := by
          have hcube : d ^ 3 = d * d ^ 2 := by ring
          have hd2_nn : 0 ≤ d ^ 2 := sq_nonneg d
          nlinarith only [hcube, hd1, hd_le9, hd2_81, hd2_nn]
        have hfac_pos : 0 ≤ 8037 - 155 * d - 9 * d ^ 2 - d ^ 3 := by
          linarith only [hd_le9, hd2_81, hd3_729]
        have hmul_pos : 0 ≤ (9 - d) * (8037 - 155 * d - 9 * d ^ 2 - d ^ 3) :=
          mul_nonneg (by omega) hfac_pos
        have hw_mono7 : (4 - d ^ 2 - 1) ^ 2 - 4 * d ^ 2 + 32 * (7 : ℤ) ^ 4 + 16 * (d - 1) * 7 ^ 3 +
            (4 * d ^ 2 - 24 * d + 48 - 28) * 7 ^ 2 - 16 * d * (d + 1) * 7 ≤
            16 * d * (49 * (q : ℤ) - r₁ * r₂ * r₃) := by
          linarith only [hw_mono]
        push_cast
        linarith only [hw_mono7, hpoly7, hmul_pos]
    · -- p ≥ 9: pure polynomial positivity via explicit sum-of-nonnegatives in x = p - 9, y = d - 1
      have hpoly_ge : 16 * d * 852 ≤
          (4 - d ^ 2 - 1) ^ 2 - 4 * d ^ 2 + 32 * (p : ℤ) ^ 4 + 16 * (d - 1) * p ^ 3 +
            (4 * d ^ 2 - 24 * d + 48 - 28) * p ^ 2 - 16 * d * (d + 1) * p := by
        set x : ℤ := (p : ℤ) - 9
        set y : ℤ := d - 1
        have hx : 0 ≤ x := by dsimp [x]; omega
        have hy : 0 ≤ y := by dsimp [y]; omega
        have hid : ((4 - d ^ 2 - 1) ^ 2 - 4 * d ^ 2 + 32 * (p : ℤ) ^ 4 + 16 * (d - 1) * p ^ 3 +
            (4 * d ^ 2 - 24 * d + 48 - 28) * p ^ 2 - 16 * d * (d + 1) * p) - 16 * d * 852 =
            32 * x ^ 4 + 16 * x ^ 3 * y + 1152 * x ^ 3 + 4 * (x * y) ^ 2 + 416 * x ^ 2 * y +
              15552 * x ^ 2 + 56 * x * y ^ 2 + 3552 * x * y + 93280 * x +
              y ^ 4 + 4 * y ^ 3 + 176 * (y - 11) ^ 2 + 160 * y + 174736 := by
          dsimp [x, y]; ring
        have hnonneg : 0 ≤ 32 * x ^ 4 + 16 * x ^ 3 * y + 1152 * x ^ 3 + 4 * (x * y) ^ 2 +
            416 * x ^ 2 * y + 15552 * x ^ 2 + 56 * x * y ^ 2 + 3552 * x * y + 93280 * x +
            y ^ 4 + 4 * y ^ 3 + 176 * (y - 11) ^ 2 + 160 * y + 174736 := by positivity
        linarith only [hid, hnonneg]
      linarith only [hw_mono, hpoly_ge]
  have h852_nat : (852 : ℤ) ≤ p ^ 2 * q - r₁ * r₂ * r₃ := by nlinarith only [hd1, h852]
  have h852_cast : ((852 + r₁ * r₂ * r₃ : ℕ) : ℤ) ≤ ((p ^ 2 * q : ℕ) : ℤ) := by
    push_cast; linarith only [h852_nat]
  have h852_le : 852 + r₁ * r₂ * r₃ ≤ p ^ 2 * q := Int.ofNat_le.mp h852_cast
  exact ⟨by omega, by omega⟩

/-! ## Main Theorem 2: Classification and sharp threshold `852 ≤ h` for `Ω ≤ 3` -/

theorem non_squarefree_omega_le_three_classification {n h : ℕ}
    (hn_comp : IsCompositeNat n) (hh : 1 ≤ h) (hj : SimultaneousJump n h)
    (hom_n : omegaCount n ≤ 3) (hom_nh : omegaCount (n + h) ≤ 3)
    (hnot_sf : ¬ (Squarefree n ∧ Squarefree (n + h))) :
    ∃ p q r₁ r₂ r₃ : ℕ,
      Nat.Prime p ∧ Nat.Prime q ∧ p ≠ q ∧ Odd p ∧ Odd q ∧
      Nat.Prime r₁ ∧ Nat.Prime r₂ ∧ Nat.Prime r₃ ∧
      r₁ < r₂ ∧ r₂ < r₃ ∧ Odd r₁ ∧
      n = r₁ * r₂ * r₃ ∧ n + h = p ^ 2 * q ∧ 852 ≤ h := by
  have hnh_comp : IsCompositeNat (n + h) :=
    (composite_iff_composite_add_of_simultaneousJump (by have := hn_comp.1; omega) hj).mp hn_comp
  have hn_pos : 1 ≤ n := by have := hn_comp.1; omega
  have hnh_pos : 1 ≤ n + h := by omega
  have hcot : (n + h) - Nat.totient (n + h) = n - Nat.totient n :=
    cototient_eq_of_simultaneousJump hj
  have hdef : jumpDefect (n + h) = jumpDefect n :=
    jumpDefect_eq_of_simultaneousJump hn_pos hj
  rcases composite_omegaCount_le_three_shapes hn_comp hom_n with
      ⟨p, hp, hn_eq⟩ | ⟨s₁, s₂, hs1, hs2, hs12, hn_eq⟩ | ⟨p, hp, hn_eq⟩ |
      ⟨p, q, hp, hq, hpq, hn_eq⟩ | ⟨r₁, r₂, r₃, h1, h2, h3, hr12, hr23, hn_eq⟩
  · exfalso; subst hn_eq; exact not_prime_sq_left_of_simultaneousJump hp hh hj
  · rcases composite_omegaCount_le_three_shapes hnh_comp hom_nh with
        ⟨q, hq, hnh_eq⟩ | ⟨t₁, t₂, ht1, ht2, ht12, hnh_eq⟩ | ⟨q, hq, hnh_eq⟩ |
        ⟨p, q, hp, hq, hpq, hnh_eq⟩ | ⟨r₁, r₂, r₃, h1, h2, h3, hr12, hr23, hnh_eq⟩
    · exfalso; exact not_prime_sq_right_of_simultaneousJump hn_pos hq hh hnh_eq hj
    · exfalso; apply hnot_sf
      have hcop1 : Nat.Coprime s₁ s₂ := (hs1.coprime_iff_not_dvd).mpr (fun hd => by
        rcases hs2.eq_one_or_self_of_dvd s₁ hd with h_1 | h_eq
        · exact hs1.ne_one h_1
        · omega)
      have hcop2 : Nat.Coprime t₁ t₂ := (ht1.coprime_iff_not_dvd).mpr (fun hd => by
        rcases ht2.eq_one_or_self_of_dvd t₁ hd with h_1 | h_eq
        · exact ht1.ne_one h_1
        · omega)
      refine ⟨?_, ?_⟩
      · rw [hn_eq]; exact (Nat.squarefree_mul hcop1).mpr ⟨hs1.squarefree, hs2.squarefree⟩
      · rw [hnh_eq]; exact (Nat.squarefree_mul hcop2).mpr ⟨ht1.squarefree, ht2.squarefree⟩
    · exfalso; exact no_prime_cube_with_omega_le_three hq hn_comp hom_n hh
        (Or.inr hnh_eq.symm) (by rw [← hnh_eq]; exact hcot.symm) (by rw [← hnh_eq]; exact hdef.symm)
    · exfalso; exact no_semiprime_with_prime_sq_mul_prime hs1 hs2 hs12 hp hq hpq
        (by rw [← hn_eq, ← hnh_eq]; exact hdef.symm)
    · exfalso
      have hd1 : jumpDefect n = 2 :=
        (jumpDefect_eq_two_iff_squarefree_semiprime hn_pos).mpr ⟨s₁, s₂, hs1, hs2, hs12, hn_eq⟩
      obtain ⟨_, _, hd2⟩ := three_distinct_primes_invariants h1 h2 h3 hr12 hr23
      rw [hnh_eq] at hdef
      have := h1.two_le; have := h2.two_le; have := h3.two_le
      omega
  · exfalso; exact no_prime_cube_with_omega_le_three hp hnh_comp hom_nh hh
      (Or.inl (by rw [← hn_eq])) (by rw [← hn_eq]; exact hcot) (by rw [← hn_eq]; exact hdef)
  · rcases composite_omegaCount_le_three_shapes hnh_comp hom_nh with
        ⟨q', hq', hnh_eq⟩ | ⟨t₁, t₂, ht1, ht2, ht12, hnh_eq⟩ | ⟨q', hq', hnh_eq⟩ |
        ⟨p', q', hp', hq', hpq', hnh_eq⟩ | ⟨r₁, r₂, r₃, h1, h2, h3, hr12, hr23, hnh_eq⟩
    · exfalso; exact not_prime_sq_right_of_simultaneousJump hn_pos hq' hh hnh_eq hj
    · exfalso; exact no_semiprime_with_prime_sq_mul_prime ht1 ht2 ht12 hp hq hpq
        (by rw [← hn_eq, ← hnh_eq]; exact hdef)
    · exfalso; exact no_prime_cube_with_omega_le_three hq' hn_comp hom_n hh
        (Or.inr hnh_eq.symm) (by rw [← hnh_eq]; exact hcot.symm) (by rw [← hnh_eq]; exact hdef.symm)
    · exfalso; exact no_pair_prime_sq_mul_prime hp hq hpq hp' hq' hpq' hh
        (Or.inl (by rw [← hn_eq, ← hnh_eq])) (by rw [← hn_eq, ← hnh_eq]; exact hcot)
        (by rw [← hn_eq, ← hnh_eq]; exact hdef)
    · exfalso
      obtain ⟨hp_o, hq_o, h1_o, h2_o, h3_o, hd_ge⟩ :=
        three_primes_prime_sq_mul_prime_odd_and_d_pos hp hq hpq h1 h2 h3 hr12 hr23 hh
          (Or.inr (by rw [← hn_eq, ← hnh_eq]))
          (by rw [← hn_eq, ← hnh_eq]; exact hcot)
          (by rw [← hn_eq, ← hnh_eq]; exact hdef)
      obtain ⟨hlt, _⟩ := param_identities_and_h_ge_852 hp hq hpq h1 h2 h3 hr12 hr23
        hp_o hq_o h1_o h2_o h3_o hd_ge
        (by rw [← hn_eq, ← hnh_eq]; exact hcot)
        (by rw [← hn_eq, ← hnh_eq]; exact hdef)
      omega
  · rcases composite_omegaCount_le_three_shapes hnh_comp hom_nh with
        ⟨q, hq, hnh_eq⟩ | ⟨t₁, t₂, ht1, ht2, ht12, hnh_eq⟩ | ⟨q, hq, hnh_eq⟩ |
        ⟨p, q, hp, hq, hpq, hnh_eq⟩ | ⟨s₁, s₂, s₃, hs1, hs2, hs3, hs12, hs23, hnh_eq⟩
    · exfalso; exact not_prime_sq_right_of_simultaneousJump hn_pos hq hh hnh_eq hj
    · exfalso
      have hd1 : jumpDefect (n + h) = 2 :=
        (jumpDefect_eq_two_iff_squarefree_semiprime hnh_pos).mpr ⟨t₁, t₂, ht1, ht2, ht12, hnh_eq⟩
      obtain ⟨_, _, hd2⟩ := three_distinct_primes_invariants h1 h2 h3 hr12 hr23
      rw [hd1, hn_eq, hd2] at hdef
      have := h1.two_le; have := h2.two_le; have := h3.two_le
      omega
    · exfalso; exact no_prime_cube_with_omega_le_three hq hn_comp hom_n hh
        (Or.inr hnh_eq.symm) (by rw [← hnh_eq]; exact hcot.symm) (by rw [← hnh_eq]; exact hdef.symm)
    · obtain ⟨hp_o, hq_o, h1_o, h2_o, h3_o, hd_ge⟩ :=
        three_primes_prime_sq_mul_prime_odd_and_d_pos hp hq hpq h1 h2 h3 hr12 hr23 hh
          (Or.inl (by rw [← hn_eq, ← hnh_eq]))
          (by rw [← hn_eq, ← hnh_eq]; exact hcot.symm)
          (by rw [← hn_eq, ← hnh_eq]; exact hdef.symm)
      obtain ⟨hlt, h852⟩ := param_identities_and_h_ge_852 hp hq hpq h1 h2 h3 hr12 hr23
        hp_o hq_o h1_o h2_o h3_o hd_ge
        (by rw [← hn_eq, ← hnh_eq]; exact hcot.symm)
        (by rw [← hn_eq, ← hnh_eq]; exact hdef.symm)
      refine ⟨p, q, r₁, r₂, r₃, hp, hq, hpq, hp_o, hq_o, h1, h2, h3, hr12, hr23, h1_o,
        hn_eq, hnh_eq, ?_⟩
      omega
    · exfalso; apply hnot_sf
      have cop_lt : ∀ x y : ℕ, Nat.Prime x → Nat.Prime y → x < y → Nat.Coprime x y := by
        intro x y hx hy hlt
        exact (hx.coprime_iff_not_dvd).mpr (fun hd => by
          rcases hy.eq_one_or_self_of_dvd x hd with h1 | h2
          · exact hx.ne_one h1
          · omega)
      have hc12 : Nat.Coprime r₁ r₂ := cop_lt r₁ r₂ h1 h2 hr12
      have hc13 : Nat.Coprime r₁ r₃ := cop_lt r₁ r₃ h1 h3 (by omega)
      have hc23 : Nat.Coprime r₂ r₃ := cop_lt r₂ r₃ h2 h3 hr23
      have hc123 : Nat.Coprime (r₁ * r₂) r₃ := hc13.mul_left hc23
      have kd12 : Nat.Coprime s₁ s₂ := cop_lt s₁ s₂ hs1 hs2 hs12
      have kd13 : Nat.Coprime s₁ s₃ := cop_lt s₁ s₃ hs1 hs3 (by omega)
      have kd23 : Nat.Coprime s₂ s₃ := cop_lt s₂ s₃ hs2 hs3 hs23
      have kd123 : Nat.Coprime (s₁ * s₂) s₃ := kd13.mul_left kd23
      refine ⟨?_, ?_⟩
      · rw [hn_eq]; exact (Nat.squarefree_mul hc123).mpr
          ⟨(Nat.squarefree_mul hc12).mpr ⟨h1.squarefree, h2.squarefree⟩, h3.squarefree⟩
      · rw [hnh_eq]; exact (Nat.squarefree_mul kd123).mpr
          ⟨(Nat.squarefree_mul kd12).mpr ⟨hs1.squarefree, hs2.squarefree⟩, hs3.squarefree⟩


theorem non_squarefree_three_factor_h_ge_852 {n h : ℕ}
    (hn : 2 ≤ n) (hh : 1 ≤ h)
    (hom_n : omegaCount n ≤ 3) (hom_nh : omegaCount (n + h) ≤ 3)
    (hns : ¬ Squarefree n ∨ ¬ Squarefree (n + h))
    (hj : SimultaneousJump n h) :
    852 ≤ h := by
  have hn_comp : IsCompositeNat n := by
    refine ⟨hn, fun hp => ?_⟩
    have hnh_prime : Nat.Prime (n + h) :=
      (prime_iff_prime_add_of_simultaneousJump hn hj).mp hp
    rcases hns with h1 | h2
    · exact h1 hp.squarefree
    · exact h2 hnh_prime.squarefree
  have hnot_sf : ¬ (Squarefree n ∧ Squarefree (n + h)) := by
    intro ⟨h1, h2⟩; rcases hns with ha | hb <;> [exact ha h1; exact hb h2]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h852⟩ :=
    non_squarefree_omega_le_three_classification hn_comp hh hj hom_n hom_nh hnot_sf
  exact h852

end TruthMines.TotientDivisorJumpShifts

