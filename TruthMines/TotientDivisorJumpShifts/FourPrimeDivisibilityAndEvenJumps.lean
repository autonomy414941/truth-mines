import Mathlib.Data.Int.ModEq
import TruthMines.TotientDivisorJumpShifts.InvariantsAndPrimePowerRigidity

/-!
# Universal `32 ∣ h` Divisibility and Even Four-Prime Simultaneous Jumps (`k = 4`)

Blume and Mayle (`arXiv:2612.11267v1`, Theorems 1–2, December 2026) established that for
squarefree composite simultaneous jumps of `k = 2` distinct primes, `4 ∣ h` and `h ≥ 12` (with
no even solutions), and for `k = 3` distinct primes, `32 ∣ h` and `h ≥ 320` (again with no
even solutions).

In this module we push the theory to products of **`k = 4` distinct primes**:

* **Universal `32 ∣ h` divisibility (`four_prime_thirty_two_dvd_shift`)**: Every simultaneous
  jump pair `(n, n + h)` where `n` and `n + h` are both products of four distinct primes
  satisfies `32 ∣ h`, combining `32 ∣ h` for odd four-prime endpoints
  (`odd_four_prime_thirty_two_dvd`) with `96 ∣ h` for even four-prime endpoints
  (`even_four_prime_cubic_shift_and_interlacing`).
* **Discovery and exact characterization of even four-prime jumps**: Unlike `k = 2` and `k = 3`,
  even squarefree four-prime jumps `(n, n + h) = (2 p₂ p₃ p₄, 2 q₂ q₃ q₄)` (`3 ≤ p₂ < p₃ < p₄`,
  `3 ≤ q₂ < q₃ < q₄`) **do exist**. They satisfy the exact cubic shift identity
  `6 * ((X - q₂)(X - q₃)(X - q₄) - (X - p₂)(X - p₃)(X - p₄)) = -h * (X^2 + 2X + 3)`,
  force `96 ∣ h` and strict root interlacing `p₂ < q₂ < q₃ < p₃ < p₄ < q₄`, and occur at
  `h = 768` via `(817594718, 817595486) = (2 * 379 * 1009 * 1069, 2 * 461 * 571 * 1553)`.
-/

set_option autoImplicit false

namespace TruthMines.TotientDivisorJumpShifts

/-- Predicate that `m` is a product of four distinct primes `a < b < c < d`. -/
def IsFourPrimeProd (m a b c d : ℕ) : Prop :=
  Nat.Prime a ∧ Nat.Prime b ∧ Nat.Prime c ∧ Nat.Prime d ∧
    a < b ∧ b < c ∧ c < d ∧ m = a * b * c * d

/-! ## Certified numerical witness for even four-prime jumps (`h = 768`) -/

set_option maxRecDepth 2000000 in
private theorem prime_379 : Nat.Prime 379 := by decide +kernel
set_option maxRecDepth 2000000 in
private theorem prime_461 : Nat.Prime 461 := by decide +kernel
set_option maxRecDepth 2000000 in
private theorem prime_571 : Nat.Prime 571 := by decide +kernel
set_option maxRecDepth 2000000 in
private theorem prime_1009 : Nat.Prime 1009 := by decide +kernel
set_option maxRecDepth 2000000 in
private theorem prime_1069 : Nat.Prime 1069 := by decide +kernel
set_option maxRecDepth 2000000 in
private theorem prime_1553 : Nat.Prime 1553 := by decide +kernel

theorem witness_817594718_817595486_jump :
    SimultaneousJump 817594718 768 ∧
      IsFourPrimeProd 817594718 2 379 1009 1069 ∧
      IsFourPrimeProd 817595486 2 461 571 1553 := by
  have hc_p12 : Nat.Coprime 2 379 := by decide
  have hc_p123 : Nat.Coprime (2 * 379) 1009 := by decide
  have hc_p1234 : Nat.Coprime (2 * 379 * 1009) 1069 := by decide
  have hc_q12 : Nat.Coprime 2 461 := by decide
  have hc_q123 : Nat.Coprime (2 * 461) 571 := by decide
  have hc_q1234 : Nat.Coprime (2 * 461 * 571) 1553 := by decide
  have hphi1 : Nat.totient (2 * 379 * 1009 * 1069) = 406933632 := by
    rw [Nat.totient_mul hc_p1234, Nat.totient_mul hc_p123, Nat.totient_mul hc_p12,
        Nat.totient_prime Nat.prime_two, Nat.totient_prime prime_379,
        Nat.totient_prime prime_1009, Nat.totient_prime prime_1069]
  have hphi2 : Nat.totient (2 * 461 * 571 * 1553) = 406934400 := by
    rw [Nat.totient_mul hc_q1234, Nat.totient_mul hc_q123, Nat.totient_mul hc_q12,
        Nat.totient_prime Nat.prime_two, Nat.totient_prime prime_461,
        Nat.totient_prime prime_571, Nat.totient_prime prime_1553]
  have hsig1 : divisorSum (2 * 379 * 1009 * 1069) = 1231998000 := by
    rw [divisorSum_mul_of_coprime hc_p1234, divisorSum_mul_of_coprime hc_p123,
        divisorSum_mul_of_coprime hc_p12,
        divisorSum_prime Nat.prime_two, divisorSum_prime prime_379,
        divisorSum_prime prime_1009, divisorSum_prime prime_1069]
  have hsig2 : divisorSum (2 * 461 * 571 * 1553) = 1231998768 := by
    rw [divisorSum_mul_of_coprime hc_q1234, divisorSum_mul_of_coprime hc_q123,
        divisorSum_mul_of_coprime hc_q12,
        divisorSum_prime Nat.prime_two, divisorSum_prime prime_461,
        divisorSum_prime prime_571, divisorSum_prime prime_1553]
  have h1 : (817594718 : ℕ) = 2 * 379 * 1009 * 1069 := by norm_num
  have h2 : (817594718 + 768 : ℕ) = 2 * 461 * 571 * 1553 := by norm_num
  refine ⟨⟨?_, ?_⟩,
    ⟨Nat.prime_two, prime_379, prime_1009, prime_1069, by decide, by decide, by decide, h1⟩,
    ⟨Nat.prime_two, prime_461, prime_571, prime_1553, by decide, by decide, by decide, by norm_num⟩⟩
  · rw [h1, h2, hphi1, hphi2]
  · rw [h1, h2, hsig1, hsig2]

/-! ## Coprime factorization identities for four-prime products -/

private theorem four_distinct_primes_phi_sigma {a b c d : ℕ}
    (ha : Nat.Prime a) (hb : Nat.Prime b) (hc : Nat.Prime c) (hd : Nat.Prime d)
    (hab : a < b) (hbc : b < c) (hcd : c < d) :
    Nat.totient (a * b * c * d) = (a - 1) * (b - 1) * (c - 1) * (d - 1) ∧
    divisorSum (a * b * c * d) = (a + 1) * (b + 1) * (c + 1) * (d + 1) := by
  have cop_lt : ∀ x y : ℕ, Nat.Prime x → Nat.Prime y → x < y → Nat.Coprime x y := by
    intro x y hx hy hlt
    exact (hx.coprime_iff_not_dvd).mpr (fun h => by
      rcases hy.eq_one_or_self_of_dvd x h with h1 | h2
      · exact hx.ne_one h1
      · omega)
  have c_ab : Nat.Coprime a b := cop_lt a b ha hb hab
  have c_ac : Nat.Coprime a c := cop_lt a c ha hc (by omega)
  have c_ad : Nat.Coprime a d := cop_lt a d ha hd (by omega)
  have c_bc : Nat.Coprime b c := cop_lt b c hb hc hbc
  have c_bd : Nat.Coprime b d := cop_lt b d hb hd (by omega)
  have c_cd : Nat.Coprime c d := cop_lt c d hc hd hcd
  have c_abc : Nat.Coprime (a * b) c := c_ac.mul_left c_bc
  have c_abcd : Nat.Coprime (a * b * c) d := (c_ad.mul_left c_bd).mul_left c_cd
  refine ⟨?_, ?_⟩
  · rw [Nat.totient_mul c_abcd, Nat.totient_mul c_abc, Nat.totient_mul c_ab,
        Nat.totient_prime ha, Nat.totient_prime hb, Nat.totient_prime hc, Nat.totient_prime hd]
  · rw [divisorSum_mul_of_coprime c_abcd, divisorSum_mul_of_coprime c_abc,
        divisorSum_mul_of_coprime c_ab,
        divisorSum_prime ha, divisorSum_prime hb, divisorSum_prime hc, divisorSum_prime hd]

/-! ## Odd four-prime jumps: `32 ∣ h` -/

set_option maxHeartbeats 800000 in
theorem odd_four_prime_thirty_two_dvd {n h p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : ℕ}
    (hp : IsFourPrimeProd n p₁ p₂ p₃ p₄)
    (hq : IsFourPrimeProd (n + h) q₁ q₂ q₃ q₄)
    (hp1_odd : Odd p₁) (hq1_odd : Odd q₁)
    (hj : SimultaneousJump n h) :
    32 ∣ h := by
  rcases hp with ⟨hp1, hp2, hp3, hp4, hp12, hp23, hp34, hn_eq⟩
  rcases hq with ⟨hq1, hq2, hq3, hq4, hq12, hq23, hq34, hnh_eq⟩
  obtain ⟨hphiP, hsigP⟩ := four_distinct_primes_phi_sigma hp1 hp2 hp3 hp4 hp12 hp23 hp34
  obtain ⟨hphiQ, hsigQ⟩ := four_distinct_primes_phi_sigma hq1 hq2 hq3 hq4 hq12 hq23 hq34
  have hp2_odd : Odd p₂ := by
    rcases Nat.even_or_odd p₂ with he | ho
    · have := (hp2.even_iff).mp he; have := hp1.two_le; omega
    · exact ho
  have hp3_odd : Odd p₃ := by
    rcases Nat.even_or_odd p₃ with he | ho
    · have := (hp3.even_iff).mp he; have := hp1.two_le; omega
    · exact ho
  have hp4_odd : Odd p₄ := by
    rcases Nat.even_or_odd p₄ with he | ho
    · have := (hp4.even_iff).mp he; have := hp1.two_le; omega
    · exact ho
  have hq2_odd : Odd q₂ := by
    rcases Nat.even_or_odd q₂ with he | ho
    · have := (hq2.even_iff).mp he; have := hq1.two_le; omega
    · exact ho
  have hq3_odd : Odd q₃ := by
    rcases Nat.even_or_odd q₃ with he | ho
    · have := (hq3.even_iff).mp he; have := hq1.two_le; omega
    · exact ho
  have hq4_odd : Odd q₄ := by
    rcases Nat.even_or_odd q₄ with he | ho
    · have := (hq4.even_iff).mp he; have := hq1.two_le; omega
    · exact ho
  rcases hp1_odd with ⟨a₁, ha1⟩
  rcases hp2_odd with ⟨a₂, ha2⟩
  rcases hp3_odd with ⟨a₃, ha3⟩
  rcases hp4_odd with ⟨a₄, ha4⟩
  rcases hq1_odd with ⟨b₁, hb1⟩
  rcases hq2_odd with ⟨b₂, hb2⟩
  rcases hq3_odd with ⟨b₃, hb3⟩
  rcases hq4_odd with ⟨b₄, hb4⟩
  have hphi_eq : Nat.totient (n + h) = Nat.totient n + h := hj.1
  have hsig_eq : divisorSum (n + h) = divisorSum n + h := hj.2
  rw [hnh_eq, hphiQ, hn_eq, hphiP] at hphi_eq
  rw [hnh_eq, hsigQ, hn_eq, hsigP] at hsig_eq
  have hp1_s : p₁ - 1 = 2 * a₁ := by omega
  have hp2_s : p₂ - 1 = 2 * a₂ := by omega
  have hp3_s : p₃ - 1 = 2 * a₃ := by omega
  have hp4_s : p₄ - 1 = 2 * a₄ := by omega
  have hq1_s : q₁ - 1 = 2 * b₁ := by omega
  have hq2_s : q₂ - 1 = 2 * b₂ := by omega
  have hq3_s : q₃ - 1 = 2 * b₃ := by omega
  have hq4_s : q₄ - 1 = 2 * b₄ := by omega
  have hphi_16 : 16 * (b₁ * b₂ * b₃ * b₄) = 16 * (a₁ * a₂ * a₃ * a₄) + h := by
    rw [hp1_s, hp2_s, hp3_s, hp4_s, hq1_s, hq2_s, hq3_s, hq4_s] at hphi_eq
    linarith
  have hsig_16 : 16 * ((b₁ + 1) * (b₂ + 1) * (b₃ + 1) * (b₄ + 1)) =
      16 * ((a₁ + 1) * (a₂ + 1) * (a₃ + 1) * (a₄ + 1)) + h := by
    rw [ha1, ha2, ha3, ha4, hb1, hb2, hb3, hb4] at hsig_eq
    linarith
  have h16_h : 16 ∣ h := ⟨b₁ * b₂ * b₃ * b₄ - a₁ * a₂ * a₃ * a₄, by omega⟩
  by_contra hnot32
  have hmod32 : h % 32 = 16 := by rcases h16_h with ⟨u, hu⟩; omega
  -- Case split on (a₁*a₂*a₃*a₄) % 2 vs (b₁*b₂*b₃*b₄) % 2
  let e1p : ℤ := (p₁ : ℤ) + p₂ + p₃ + p₄
  let e2p : ℤ := (p₁ : ℤ) * p₂ + p₁ * p₃ + p₁ * p₄ + p₂ * p₃ + p₂ * p₄ + p₃ * p₄
  let e3p : ℤ := (p₁ : ℤ) * p₂ * p₃ + p₁ * p₂ * p₄ + p₁ * p₃ * p₄ + p₂ * p₃ * p₄
  let e1q : ℤ := (q₁ : ℤ) + q₂ + q₃ + q₄
  let e2q : ℤ := (q₁ : ℤ) * q₂ + q₁ * q₃ + q₁ * q₄ + q₂ * q₃ + q₂ * q₄ + q₃ * q₄
  let e3q : ℤ := (q₁ : ℤ) * q₂ * q₃ + q₁ * q₂ * q₄ + q₁ * q₃ * q₄ + q₂ * q₃ * q₄
  have he2_eq : e2q = e2p := by
    have hZ : ((q₁ : ℤ) + 1) * (q₂ + 1) * (q₃ + 1) * (q₄ + 1) +
        (q₁ - 1) * (q₂ - 1) * (q₃ - 1) * (q₄ - 1) -
        2 * (q₁ * q₂ * q₃ * q₄) =
      ((p₁ : ℤ) + 1) * (p₂ + 1) * (p₃ + 1) * (p₄ + 1) +
        (p₁ - 1) * (p₂ - 1) * (p₃ - 1) * (p₄ - 1) -
        2 * (p₁ * p₂ * p₃ * p₄) := by
      have hp_pos1 : 1 ≤ p₁ := hp1.pos
      have hp_pos2 : 1 ≤ p₂ := hp2.pos
      have hp_pos3 : 1 ≤ p₃ := hp3.pos
      have hp_pos4 : 1 ≤ p₄ := hp4.pos
      have hq_pos1 : 1 ≤ q₁ := hq1.pos
      have hq_pos2 : 1 ≤ q₂ := hq2.pos
      have hq_pos3 : 1 ≤ q₃ := hq3.pos
      have hq_pos4 : 1 ≤ q₄ := hq4.pos
      have hn_diff : n + h = n + h := rfl
      zify [hp_pos1, hp_pos2, hp_pos3, hp_pos4, hq_pos1, hq_pos2, hq_pos3, hq_pos4]
        at hphi_eq hsig_eq hn_eq hnh_eq
      linarith
    have hcalcP : ((p₁ : ℤ) + 1) * (p₂ + 1) * (p₃ + 1) * (p₄ + 1) +
        (p₁ - 1) * (p₂ - 1) * (p₃ - 1) * (p₄ - 1) - 2 * (p₁ * p₂ * p₃ * p₄) =
        2 * e2p + 2 := by dsimp [e2p]; ring
    have hcalcQ : ((q₁ : ℤ) + 1) * (q₂ + 1) * (q₃ + 1) * (q₄ + 1) +
        (q₁ - 1) * (q₂ - 1) * (q₃ - 1) * (q₄ - 1) - 2 * (q₁ * q₂ * q₃ * q₄) =
        2 * e2q + 2 := by dsimp [e2q]; ring
    linarith
  have he13_eq : e1q + e3q = e1p + e3p := by
    have hZ : ((q₁ : ℤ) + 1) * (q₂ + 1) * (q₃ + 1) * (q₄ + 1) -
        (q₁ - 1) * (q₂ - 1) * (q₃ - 1) * (q₄ - 1) =
      ((p₁ : ℤ) + 1) * (p₂ + 1) * (p₃ + 1) * (p₄ + 1) -
        (p₁ - 1) * (p₂ - 1) * (p₃ - 1) * (p₄ - 1) := by
      have hp_pos1 : 1 ≤ p₁ := hp1.pos
      have hp_pos2 : 1 ≤ p₂ := hp2.pos
      have hp_pos3 : 1 ≤ p₃ := hp3.pos
      have hp_pos4 : 1 ≤ p₄ := hp4.pos
      have hq_pos1 : 1 ≤ q₁ := hq1.pos
      have hq_pos2 : 1 ≤ q₂ := hq2.pos
      have hq_pos3 : 1 ≤ q₃ := hq3.pos
      have hq_pos4 : 1 ≤ q₄ := hq4.pos
      zify [hp_pos1, hp_pos2, hp_pos3, hp_pos4, hq_pos1, hq_pos2, hq_pos3, hq_pos4]
        at hphi_eq hsig_eq
      linarith
    have hcalcP : ((p₁ : ℤ) + 1) * (p₂ + 1) * (p₃ + 1) * (p₄ + 1) -
        (p₁ - 1) * (p₂ - 1) * (p₃ - 1) * (p₄ - 1) = 2 * (e1p + e3p) := by
      dsimp [e1p, e3p]; ring
    have hcalcQ : ((q₁ : ℤ) + 1) * (q₂ + 1) * (q₃ + 1) * (q₄ + 1) -
        (q₁ - 1) * (q₂ - 1) * (q₃ - 1) * (q₄ - 1) = 2 * (e1q + e3q) := by
      dsimp [e1q, e3q]; ring
    linarith
  have hinv_eq : (4 * e2q + e1q + e3q) % 32 = (4 * e2p + e1p + e3p) % 32 := by
    have hlin : 4 * e2q + e1q + e3q = 4 * e2p + e1p + e3p := by linarith
    rw [hlin]
  -- Key mod 32 congruence:
  -- If all x_i ≡ 3 (mod 4), then (4*e2 + e1 + e3) % 32 = 16;
  -- If all y_i ≡ 1 (mod 4), then (4*e2 + e1 + e3) % 32 = 0!
  rcases Nat.even_or_odd (a₁ * a₂ * a₃ * a₄) with ha_ev | ha_od
  · -- (a₁*a₂*a₃*a₄) even => (b₁*b₂*b₃*b₄) odd => all b_i odd (q_i ≡ 3 mod 4), and all (a_i+1) odd (p_i ≡ 1 mod 4)
    rcases ha_ev with ⟨u, hu⟩
    have hb_od : Odd (b₁ * b₂ * b₃ * b₄) := by
      rcases Nat.even_or_odd (b₁ * b₂ * b₃ * b₄) with ⟨v, hv⟩ | ho
      · exfalso; omega
      · exact ho
    have hb1o : b₁ % 2 = 1 := by
      have := (Nat.odd_mul.mp (Nat.odd_mul.mp (Nat.odd_mul.mp hb_od).1).1).1
      rcases this with ⟨x, hx⟩; omega
    have hb2o : b₂ % 2 = 1 := by
      have := (Nat.odd_mul.mp (Nat.odd_mul.mp (Nat.odd_mul.mp hb_od).1).1).2
      rcases this with ⟨x, hx⟩; omega
    have hb3o : b₃ % 2 = 1 := by
      have := (Nat.odd_mul.mp (Nat.odd_mul.mp hb_od).1).2
      rcases this with ⟨x, hx⟩; omega
    have hb4o : b₄ % 2 = 1 := by
      have := (Nat.odd_mul.mp hb_od).2
      rcases this with ⟨x, hx⟩; omega
    have hsig_a_od : Odd ((a₁ + 1) * (a₂ + 1) * (a₃ + 1) * (a₄ + 1)) := by
      -- Since all b_i odd, (b_i + 1) are even, so 16*∏(b_i+1) ≡ 0 (mod 32) => 16*∏(a_i+1) ≡ 16 (mod 32)
      rcases Nat.even_or_odd ((a₁ + 1) * (a₂ + 1) * (a₃ + 1) * (a₄ + 1)) with ⟨v, hv⟩ | ho
      · exfalso
        have hqb : 2 ∣ (b₁ + 1) * (b₂ + 1) * (b₃ + 1) * (b₄ + 1) := ⟨(b₁ + 1) / 2 * ((b₂ + 1) * (b₃ + 1) * (b₄ + 1)), by
          have : 2 ∣ b₁ + 1 := ⟨b₁ / 2 + 1, by omega⟩
          rcases this with ⟨w, hw⟩; rw [hw, Nat.mul_div_right _ (by decide : 0 < 2)]; ring⟩
        rcases hqb with ⟨w, hw⟩
        omega
      · exact ho
    have ha1e : a₁ % 2 = 0 := by
      have := (Nat.odd_mul.mp (Nat.odd_mul.mp (Nat.odd_mul.mp hsig_a_od).1).1).1
      rcases this with ⟨x, hx⟩; omega
    have ha2e : a₂ % 2 = 0 := by
      have := (Nat.odd_mul.mp (Nat.odd_mul.mp (Nat.odd_mul.mp hsig_a_od).1).1).2
      rcases this with ⟨x, hx⟩; omega
    have ha3e : a₃ % 2 = 0 := by
      have := (Nat.odd_mul.mp (Nat.odd_mul.mp hsig_a_od).1).2
      rcases this with ⟨x, hx⟩; omega
    have ha4e : a₄ % 2 = 0 := by
      have := (Nat.odd_mul.mp hsig_a_od).2
      rcases this with ⟨x, hx⟩; omega
    have hp_mod32 : (4 * e2p + e1p + e3p) % 32 = 0 := by
      obtain ⟨u₁, hu1⟩ : ∃ u₁ : ℤ, (p₁ : ℤ) = 4 * u₁ + 1 := ⟨a₁ / 2, by omega⟩
      obtain ⟨u₂, hu2⟩ : ∃ u₂ : ℤ, (p₂ : ℤ) = 4 * u₂ + 1 := ⟨a₂ / 2, by omega⟩
      obtain ⟨u₃, hu3⟩ : ∃ u₃ : ℤ, (p₃ : ℤ) = 4 * u₃ + 1 := ⟨a₃ / 2, by omega⟩
      obtain ⟨u₄, hu4⟩ : ∃ u₄ : ℤ, (p₄ : ℤ) = 4 * u₄ + 1 := ⟨a₄ / 2, by omega⟩
      have hpoly : 4 * e2p + e1p + e3p =
          32 * (3 * (u₁ * u₂ + u₁ * u₃ + u₁ * u₄ + u₂ * u₃ + u₂ * u₄ + u₃ * u₄) +
            2 * (u₁ * u₂ * u₃ + u₁ * u₂ * u₄ + u₁ * u₃ * u₄ + u₂ * u₃ * u₄) +
            2 * (u₁ + u₂ + u₃ + u₄) + 1) := by
        dsimp [e1p, e2p, e3p]; rw [hu1, hu2, hu3, hu4]; ring
      rw [hpoly]; exact Int.mul_emod_right 32 _
    have hq_mod32 : (4 * e2q + e1q + e3q) % 32 = 16 := by
      obtain ⟨v₁, hv1⟩ : ∃ v₁ : ℤ, (q₁ : ℤ) = 4 * v₁ + 3 := ⟨b₁ / 2, by omega⟩
      obtain ⟨v₂, hv2⟩ : ∃ v₂ : ℤ, (q₂ : ℤ) = 4 * v₂ + 3 := ⟨b₂ / 2, by omega⟩
      obtain ⟨v₃, hv3⟩ : ∃ v₃ : ℤ, (q₃ : ℤ) = 4 * v₃ + 3 := ⟨b₃ / 2, by omega⟩
      obtain ⟨v₄, hv4⟩ : ∃ v₄ : ℤ, (q₄ : ℤ) = 4 * v₄ + 3 := ⟨b₄ / 2, by omega⟩
      have hpoly : 4 * e2q + e1q + e3q =
          32 * (5 * (v₁ * v₂ + v₁ * v₃ + v₁ * v₄ + v₂ * v₃ + v₂ * v₄ + v₃ * v₄) +
            2 * (v₁ * v₂ * v₃ + v₁ * v₂ * v₄ + v₁ * v₃ * v₄ + v₂ * v₃ * v₄) +
            8 * (v₁ + v₂ + v₃ + v₄) + 10) + 16 := by
        dsimp [e1q, e2q, e3q]; rw [hv1, hv2, hv3, hv4]; ring
      rw [hpoly]; simp [Int.add_emod]
    omega
  · -- (a₁*a₂*a₃*a₄) odd => all a_i odd (p_i ≡ 3 mod 4), and all (b_i+1) odd (q_i ≡ 1 mod 4)
    have ha1o : a₁ % 2 = 1 := by
      have := (Nat.odd_mul.mp (Nat.odd_mul.mp (Nat.odd_mul.mp ha_od).1).1).1
      rcases this with ⟨x, hx⟩; omega
    have ha2o : a₂ % 2 = 1 := by
      have := (Nat.odd_mul.mp (Nat.odd_mul.mp (Nat.odd_mul.mp ha_od).1).1).2
      rcases this with ⟨x, hx⟩; omega
    have ha3o : a₃ % 2 = 1 := by
      have := (Nat.odd_mul.mp (Nat.odd_mul.mp ha_od).1).2
      rcases this with ⟨x, hx⟩; omega
    have ha4o : a₄ % 2 = 1 := by
      have := (Nat.odd_mul.mp ha_od).2
      rcases this with ⟨x, hx⟩; omega
    have hsig_b_od : Odd ((b₁ + 1) * (b₂ + 1) * (b₃ + 1) * (b₄ + 1)) := by
      rcases Nat.even_or_odd ((b₁ + 1) * (b₂ + 1) * (b₃ + 1) * (b₄ + 1)) with ⟨v, hv⟩ | ho
      · exfalso
        have hpa : 2 ∣ (a₁ + 1) * (a₂ + 1) * (a₃ + 1) * (a₄ + 1) := ⟨(a₁ + 1) / 2 * ((a₂ + 1) * (a₃ + 1) * (a₄ + 1)), by
          have : 2 ∣ a₁ + 1 := ⟨a₁ / 2 + 1, by omega⟩
          rcases this with ⟨w, hw⟩; rw [hw, Nat.mul_div_right _ (by decide : 0 < 2)]; ring⟩
        rcases hpa with ⟨w, hw⟩
        omega
      · exact ho
    have hb1e : b₁ % 2 = 0 := by
      have := (Nat.odd_mul.mp (Nat.odd_mul.mp (Nat.odd_mul.mp hsig_b_od).1).1).1
      rcases this with ⟨x, hx⟩; omega
    have hb2e : b₂ % 2 = 0 := by
      have := (Nat.odd_mul.mp (Nat.odd_mul.mp (Nat.odd_mul.mp hsig_b_od).1).1).2
      rcases this with ⟨x, hx⟩; omega
    have hb3e : b₃ % 2 = 0 := by
      have := (Nat.odd_mul.mp (Nat.odd_mul.mp hsig_b_od).1).2
      rcases this with ⟨x, hx⟩; omega
    have hb4e : b₄ % 2 = 0 := by
      have := (Nat.odd_mul.mp hsig_b_od).2
      rcases this with ⟨x, hx⟩; omega
    have hp_mod32 : (4 * e2p + e1p + e3p) % 32 = 16 := by
      obtain ⟨u₁, hu1⟩ : ∃ u₁ : ℤ, (p₁ : ℤ) = 4 * u₁ + 3 := ⟨a₁ / 2, by omega⟩
      obtain ⟨u₂, hu2⟩ : ∃ u₂ : ℤ, (p₂ : ℤ) = 4 * u₂ + 3 := ⟨a₂ / 2, by omega⟩
      obtain ⟨u₃, hu3⟩ : ∃ u₃ : ℤ, (p₃ : ℤ) = 4 * u₃ + 3 := ⟨a₃ / 2, by omega⟩
      obtain ⟨u₄, hu4⟩ : ∃ u₄ : ℤ, (p₄ : ℤ) = 4 * u₄ + 3 := ⟨a₄ / 2, by omega⟩
      have hpoly : 4 * e2p + e1p + e3p =
          32 * (5 * (u₁ * u₂ + u₁ * u₃ + u₁ * u₄ + u₂ * u₃ + u₂ * u₄ + u₃ * u₄) +
            2 * (u₁ * u₂ * u₃ + u₁ * u₂ * u₄ + u₁ * u₃ * u₄ + u₂ * u₃ * u₄) +
            8 * (u₁ + u₂ + u₃ + u₄) + 10) + 16 := by
        dsimp [e1p, e2p, e3p]; rw [hu1, hu2, hu3, hu4]; ring
      rw [hpoly]; simp [Int.add_emod]
    have hq_mod32 : (4 * e2q + e1q + e3q) % 32 = 0 := by
      obtain ⟨v₁, hv1⟩ : ∃ v₁ : ℤ, (q₁ : ℤ) = 4 * v₁ + 1 := ⟨b₁ / 2, by omega⟩
      obtain ⟨v₂, hv2⟩ : ∃ v₂ : ℤ, (q₂ : ℤ) = 4 * v₂ + 1 := ⟨b₂ / 2, by omega⟩
      obtain ⟨v₃, hv3⟩ : ∃ v₃ : ℤ, (q₃ : ℤ) = 4 * v₃ + 1 := ⟨b₃ / 2, by omega⟩
      obtain ⟨v₄, hv4⟩ : ∃ v₄ : ℤ, (q₄ : ℤ) = 4 * v₄ + 1 := ⟨b₄ / 2, by omega⟩
      have hpoly : 4 * e2q + e1q + e3q =
          32 * (3 * (v₁ * v₂ + v₁ * v₃ + v₁ * v₄ + v₂ * v₃ + v₂ * v₄ + v₃ * v₄) +
            2 * (v₁ * v₂ * v₃ + v₁ * v₂ * v₄ + v₁ * v₃ * v₄ + v₂ * v₃ * v₄) +
            2 * (v₁ + v₂ + v₃ + v₄) + 1) := by
        dsimp [e1q, e2q, e3q]; rw [hv1, hv2, hv3, hv4]; ring
      rw [hpoly]; exact Int.mul_emod_right 32 _
    omega

/-! ## Even four-prime jumps: cubic shift, `96 ∣ h`, and root interlacing -/

private theorem even_four_prime_mod4_check :
    ∀ a₂ a₃ a₄ b₂ b₃ b₄ : Fin 4,
      let A₂ : ℤ := a₂.val
      let A₃ : ℤ := a₃.val
      let A₄ : ℤ := a₄.val
      let B₂ : ℤ := b₂.val
      let B₃ : ℤ := b₃.val
      let B₄ : ℤ := b₄.val
      let L : ℤ := (B₂ + 1) * (B₃ + 1) * (B₄ + 1) - (A₂ + 1) * (A₃ + 1) * (A₄ + 1)
      (B₂ * B₃ * B₄ - A₂ * A₃ * A₄ - 3 * L) % 4 = 0 →
      ((B₂ + B₃ + B₄) - (A₂ + A₃ + A₄) - 2 * L) % 4 = 0 →
      L % 4 = 0 := by
  decide

set_option maxHeartbeats 800000 in
theorem even_four_prime_cubic_shift_and_interlacing {n h p₂ p₃ p₄ q₂ q₃ q₄ : ℕ}
    (hp : IsFourPrimeProd n 2 p₂ p₃ p₄)
    (hq : IsFourPrimeProd (n + h) 2 q₂ q₃ q₄)
    (hh : 1 ≤ h) (hj : SimultaneousJump n h) :
    96 ∣ h ∧
    p₂ < q₂ ∧ q₂ < q₃ ∧ q₃ < p₃ ∧ p₃ < p₄ ∧ p₄ < q₄ ∧
    ∀ X : ℤ,
      6 * ((X - q₂) * (X - q₃) * (X - q₄) - (X - p₂) * (X - p₃) * (X - p₄)) =
        -(h : ℤ) * (X ^ 2 + 2 * X + 3) := by
  rcases hp with ⟨_, hp2, hp3, hp4, hp12, hp23, hp34, hn_eq⟩
  rcases hq with ⟨_, hq2, hq3, hq4, hq12, hq23, hq34, hnh_eq⟩
  obtain ⟨hphiP, hsigP⟩ := four_distinct_primes_phi_sigma Nat.prime_two hp2 hp3 hp4 hp12 hp23 hp34
  obtain ⟨hphiQ, hsigQ⟩ := four_distinct_primes_phi_sigma Nat.prime_two hq2 hq3 hq4 hq12 hq23 hq34
  have hp2_odd : Odd p₂ := by
    rcases Nat.even_or_odd p₂ with he | ho
    · have := (hp2.even_iff).mp he; omega
    · exact ho
  have hp3_odd : Odd p₃ := by
    rcases Nat.even_or_odd p₃ with he | ho
    · have := (hp3.even_iff).mp he; omega
    · exact ho
  have hp4_odd : Odd p₄ := by
    rcases Nat.even_or_odd p₄ with he | ho
    · have := (hp4.even_iff).mp he; omega
    · exact ho
  have hq2_odd : Odd q₂ := by
    rcases Nat.even_or_odd q₂ with he | ho
    · have := (hq2.even_iff).mp he; omega
    · exact ho
  have hq3_odd : Odd q₃ := by
    rcases Nat.even_or_odd q₃ with he | ho
    · have := (hq3.even_iff).mp he; omega
    · exact ho
  have hq4_odd : Odd q₄ := by
    rcases Nat.even_or_odd q₄ with he | ho
    · have := (hq4.even_iff).mp he; omega
    · exact ho
  have hphi_eq : Nat.totient (n + h) = Nat.totient n + h := hj.1
  have hsig_eq : divisorSum (n + h) = divisorSum n + h := hj.2
  rw [hnh_eq, hphiQ, hn_eq, hphiP] at hphi_eq
  rw [hnh_eq, hsigQ, hn_eq, hsigP] at hsig_eq
  have hphi_Z : ((q₂ : ℤ) - 1) * (q₃ - 1) * (q₄ - 1) -
      (p₂ - 1) * (p₃ - 1) * (p₄ - 1) = (h : ℤ) := by
    zify [hp2.pos, hp3.pos, hp4.pos, hq2.pos, hq3.pos, hq4.pos] at hphi_eq
    linarith
  have hsig_Z : 3 * (((q₂ : ℤ) + 1) * (q₃ + 1) * (q₄ + 1) -
      (p₂ + 1) * (p₃ + 1) * (p₄ + 1)) = (h : ℤ) := by
    zify [hp2.pos, hp3.pos, hp4.pos, hq2.pos, hq3.pos, hq4.pos] at hsig_eq
    linarith
  have hn_Z : 2 * ((q₂ : ℤ) * q₃ * q₄ - p₂ * p₃ * p₄) = (h : ℤ) := by
    zify at hn_eq hnh_eq
    linarith
  let s₁ : ℤ := (p₂ : ℤ) + p₃ + p₄
  let s₂ : ℤ := (p₂ : ℤ) * p₃ + p₂ * p₄ + p₃ * p₄
  let t₁ : ℤ := (q₂ : ℤ) + q₃ + q₄
  let t₂ : ℤ := (q₂ : ℤ) * q₃ + q₂ * q₄ + q₃ * q₄
  have ht1_s1 : 6 * (t₁ - s₁) = (h : ℤ) := by
    have h1 : ((q₂ : ℤ) - 1) * (q₃ - 1) * (q₄ - 1) - (p₂ - 1) * (p₃ - 1) * (p₄ - 1) =
        ((q₂ : ℤ) * q₃ * q₄ - p₂ * p₃ * p₄) - (t₂ - s₂) + (t₁ - s₁) := by
      dsimp [s₁, s₂, t₁, t₂]; ring
    have h2 : 3 * (((q₂ : ℤ) + 1) * (q₃ + 1) * (q₄ + 1) - (p₂ + 1) * (p₃ + 1) * (p₄ + 1)) =
        3 * ((q₂ : ℤ) * q₃ * q₄ - p₂ * p₃ * p₄) + 3 * (t₂ - s₂) + 3 * (t₁ - s₁) := by
      dsimp [s₁, s₂, t₁, t₂]; ring
    linarith
  have ht2_s2 : 3 * (t₂ - s₂) = -(h : ℤ) := by
    have h1 : ((q₂ : ℤ) - 1) * (q₃ - 1) * (q₄ - 1) - (p₂ - 1) * (p₃ - 1) * (p₄ - 1) =
        ((q₂ : ℤ) * q₃ * q₄ - p₂ * p₃ * p₄) - (t₂ - s₂) + (t₁ - s₁) := by
      dsimp [s₁, s₂, t₁, t₂]; ring
    linarith
  have hcubic : ∀ X : ℤ,
      6 * ((X - q₂) * (X - q₃) * (X - q₄) - (X - p₂) * (X - p₃) * (X - p₄)) =
        -(h : ℤ) * (X ^ 2 + 2 * X + 3) := by
    intro X
    have hexp : (X - q₂) * (X - q₃) * (X - q₄) - (X - p₂) * (X - p₃) * (X - p₄) =
        -(t₁ - s₁) * X ^ 2 + (t₂ - s₂) * X - ((q₂ : ℤ) * q₃ * q₄ - p₂ * p₃ * p₄) := by
      dsimp [s₁, s₂, t₁, t₂]; ring
    rw [hexp]
    calc 6 * (-(t₁ - s₁) * X ^ 2 + (t₂ - s₂) * X - ((q₂ : ℤ) * q₃ * q₄ - p₂ * p₃ * p₄))
        = -(6 * (t₁ - s₁)) * X ^ 2 + 2 * (3 * (t₂ - s₂)) * X -
            3 * (2 * ((q₂ : ℤ) * q₃ * q₄ - p₂ * p₃ * p₄)) := by ring
      _ = -(h : ℤ) * (X ^ 2 + 2 * X + 3) := by rw [ht1_s1, ht2_s2, hn_Z]; ring
  -- Now prove 96 ∣ h cleanly in ℤ via residue classes mod 4
  rcases hp2_odd with ⟨a₂, ha2⟩
  rcases hp3_odd with ⟨a₃, ha3⟩
  rcases hp4_odd with ⟨a₄, ha4⟩
  rcases hq2_odd with ⟨b₂, hb2⟩
  rcases hq3_odd with ⟨b₃, hb3⟩
  rcases hq4_odd with ⟨b₄, hb4⟩
  have h96_dvd : 96 ∣ h := by
    have ha2Z : (p₂ : ℤ) = 2 * a₂ + 1 := by exact_mod_cast ha2
    have ha3Z : (p₃ : ℤ) = 2 * a₃ + 1 := by exact_mod_cast ha3
    have ha4Z : (p₄ : ℤ) = 2 * a₄ + 1 := by exact_mod_cast ha4
    have hb2Z : (q₂ : ℤ) = 2 * b₂ + 1 := by exact_mod_cast hb2
    have hb3Z : (q₃ : ℤ) = 2 * b₃ + 1 := by exact_mod_cast hb3
    have hb4Z : (q₄ : ℤ) = 2 * b₄ + 1 := by exact_mod_cast hb4
    have hphi_8Z : 8 * ((b₂ : ℤ) * b₃ * b₄ - a₂ * a₃ * a₄) = (h : ℤ) := by
      have hid : ((q₂ : ℤ) - 1) * (q₃ - 1) * (q₄ - 1) - (p₂ - 1) * (p₃ - 1) * (p₄ - 1) =
          8 * ((b₂ : ℤ) * b₃ * b₄ - a₂ * a₃ * a₄) := by
        rw [ha2Z, ha3Z, ha4Z, hb2Z, hb3Z, hb4Z]; ring
      linarith only [hphi_Z, hid]
    have hsig_24Z : 24 * (((b₂ : ℤ) + 1) * (b₃ + 1) * (b₄ + 1) -
        (a₂ + 1) * (a₃ + 1) * (a₄ + 1)) = (h : ℤ) := by
      have hid : 3 * (((q₂ : ℤ) + 1) * (q₃ + 1) * (q₄ + 1) - (p₂ + 1) * (p₃ + 1) * (p₄ + 1)) =
          24 * (((b₂ : ℤ) + 1) * (b₃ + 1) * (b₄ + 1) - (a₂ + 1) * (a₃ + 1) * (a₄ + 1)) := by
        rw [ha2Z, ha3Z, ha4Z, hb2Z, hb3Z, hb4Z]; ring
      linarith only [hsig_Z, hid]
    have he1_12Z : 12 * (((b₂ : ℤ) + b₃ + b₄) - (a₂ + a₃ + a₄)) = (h : ℤ) := by
      have hid : 6 * (t₁ - s₁) = 12 * (((b₂ : ℤ) + b₃ + b₄) - (a₂ + a₃ + a₄)) := by
        dsimp [s₁, t₁]; rw [ha2Z, ha3Z, ha4Z, hb2Z, hb3Z, hb4Z]; ring
      linarith only [ht1_s1, hid]
    set L : ℤ := ((b₂ : ℤ) + 1) * (b₃ + 1) * (b₄ + 1) - (a₂ + 1) * (a₃ + 1) * (a₄ + 1)
    have hc1 : (b₂ : ℤ) * b₃ * b₄ - a₂ * a₃ * a₄ - 3 * L = 0 := by
      linarith only [hphi_8Z, hsig_24Z]
    have hc3 : ((b₂ : ℤ) + b₃ + b₄) - (a₂ + a₃ + a₄) - 2 * L = 0 := by
      linarith only [he1_12Z, hsig_24Z]
    let ra2 : Fin 4 := ⟨a₂ % 4, Nat.mod_lt _ (by decide)⟩
    let ra3 : Fin 4 := ⟨a₃ % 4, Nat.mod_lt _ (by decide)⟩
    let ra4 : Fin 4 := ⟨a₄ % 4, Nat.mod_lt _ (by decide)⟩
    let rb2 : Fin 4 := ⟨b₂ % 4, Nat.mod_lt _ (by decide)⟩
    let rb3 : Fin 4 := ⟨b₃ % 4, Nat.mod_lt _ (by decide)⟩
    let rb4 : Fin 4 := ⟨b₄ % 4, Nat.mod_lt _ (by decide)⟩
    have mod_cast4 : ∀ x : ℕ, Int.ModEq 4 (x : ℤ) ((x % 4 : ℕ) : ℤ) := by
      clear * -
      intro x
      change (x : ℤ) % 4 = ((x % 4 : ℕ) : ℤ) % 4
      omega
    have ma2 : Int.ModEq 4 (a₂ : ℤ) (ra2.val : ℤ) := mod_cast4 a₂
    have ma3 : Int.ModEq 4 (a₃ : ℤ) (ra3.val : ℤ) := mod_cast4 a₃
    have ma4 : Int.ModEq 4 (a₄ : ℤ) (ra4.val : ℤ) := mod_cast4 a₄
    have mb2 : Int.ModEq 4 (b₂ : ℤ) (rb2.val : ℤ) := mod_cast4 b₂
    have mb3 : Int.ModEq 4 (b₃ : ℤ) (rb3.val : ℤ) := mod_cast4 b₃
    have mb4 : Int.ModEq 4 (b₄ : ℤ) (rb4.val : ℤ) := mod_cast4 b₄
    set Lr : ℤ := ((rb2.val : ℤ) + 1) * (rb3.val + 1) * (rb4.val + 1) -
        ((ra2.val : ℤ) + 1) * (ra3.val + 1) * (ra4.val + 1)
    have mL : Int.ModEq 4 L Lr :=
      (((mb2.add rfl).mul (mb3.add rfl)).mul (mb4.add rfl)).sub
        (((ma2.add rfl).mul (ma3.add rfl)).mul (ma4.add rfl))
    have hL_mod : L % 4 = Lr % 4 := mL
    have hc1_mod : ((rb2.val : ℤ) * rb3.val * rb4.val -
        (ra2.val : ℤ) * ra3.val * ra4.val - 3 * Lr) % 4 = 0 := by
      have m1 : Int.ModEq 4 ((b₂ : ℤ) * b₃ * b₄ - a₂ * a₃ * a₄ - 3 * L)
          ((rb2.val : ℤ) * rb3.val * rb4.val - (ra2.val : ℤ) * ra3.val * ra4.val - 3 * Lr) :=
        ((mb2.mul mb3).mul mb4 |>.sub ((ma2.mul ma3).mul ma4)).sub (Int.ModEq.refl 3 |>.mul mL)
      have h1_eq : ((b₂ : ℤ) * b₃ * b₄ - a₂ * a₃ * a₄ - 3 * L) % 4 =
          ((rb2.val : ℤ) * rb3.val * rb4.val - (ra2.val : ℤ) * ra3.val * ra4.val - 3 * Lr) % 4 := m1
      rw [← h1_eq, hc1]; rfl
    have hc3_mod : (((rb2.val : ℤ) + rb3.val + rb4.val) -
        ((ra2.val : ℤ) + ra3.val + ra4.val) - 2 * Lr) % 4 = 0 := by
      have m3 : Int.ModEq 4 (((b₂ : ℤ) + b₃ + b₄) - (a₂ + a₃ + a₄) - 2 * L)
          (((rb2.val : ℤ) + rb3.val + rb4.val) - ((ra2.val : ℤ) + ra3.val + ra4.val) - 2 * Lr) :=
        ((mb2.add mb3).add mb4 |>.sub ((ma2.add ma3).add ma4)).sub (Int.ModEq.refl 2 |>.mul mL)
      have h3_eq : (((b₂ : ℤ) + b₃ + b₄) - (a₂ + a₃ + a₄) - 2 * L) % 4 =
          (((rb2.val : ℤ) + rb3.val + rb4.val) - ((ra2.val : ℤ) + ra3.val + ra4.val) - 2 * Lr) % 4 := m3
      rw [← h3_eq, hc3]; rfl
    have hLr0 : Lr % 4 = 0 :=
      even_four_prime_mod4_check ra2 ra3 ra4 rb2 rb3 rb4 hc1_mod hc3_mod
    have h4L : (4 : ℤ) ∣ L := Int.dvd_of_emod_eq_zero (by rw [hL_mod, hLr0])
    rcases h4L with ⟨m, hm⟩
    have h96Z : (96 : ℤ) ∣ (h : ℤ) := ⟨m, by linarith only [hsig_24Z, hm]⟩
    exact Int.ofNat_dvd.mp h96Z
  -- Now prove strict root interlacing p₂ < q₂ < q₃ < p₃ < p₄ < q₄
  have hPQ_lt : ∀ X : ℤ,
      ((X - q₂) * (X - q₃) * (X - q₄)) < ((X - p₂) * (X - p₃) * (X - p₄)) := by
    intro X
    have hX := hcubic X
    have hquad : 0 < X ^ 2 + 2 * X + 3 := by
      have hsq : 0 ≤ (X + 1) ^ 2 := sq_nonneg (X + 1)
      linarith only [hsq]
    have hhZ : (0 : ℤ) < h := by exact_mod_cast hh
    nlinarith only [hX, hquad, hhZ]
  have hQ_neg : ∀ X : ℤ, (X - p₂) * (X - p₃) * (X - p₄) = 0 →
      (X - q₂) * (X - q₃) * (X - q₄) < 0 := fun X hP => by
    have := hPQ_lt X; linarith only [hP, this]
  have hP_pos : ∀ X : ℤ, (X - q₂) * (X - q₃) * (X - q₄) = 0 →
      0 < (X - p₂) * (X - p₃) * (X - p₄) := fun X hQ => by
    have := hPQ_lt X; linarith only [hQ, this]
  have hQp3 : ((p₃ : ℤ) - q₂) * (p₃ - q₃) * (p₃ - q₄) < 0 := hQ_neg p₃ (by ring)
  have hPq2 : 0 < ((q₂ : ℤ) - p₂) * (q₂ - p₃) * (q₂ - p₄) := hP_pos q₂ (by ring)
  have hPq4 : 0 < ((q₄ : ℤ) - p₂) * (q₄ - p₃) * (q₄ - p₄) := hP_pos q₄ (by ring)
  have hp23Z : (p₂ : ℤ) < p₃ := by exact_mod_cast hp23
  have hp34Z : (p₃ : ℤ) < p₄ := by exact_mod_cast hp34
  have hq23Z : (q₂ : ℤ) < q₃ := by exact_mod_cast hq23
  have hq34Z : (q₃ : ℤ) < q₄ := by exact_mod_cast hq34
  have hp2_q2 : p₂ < q₂ := by
    by_contra hle
    have hge : (q₂ : ℤ) ≤ p₂ := by exact_mod_cast Nat.le_of_not_lt hle
    have hlt_q2 : (q₂ : ℤ) ≠ p₂ := fun heq => by rw [heq] at hPq2; linarith only [hPq2]
    have hq2_lt_p2 : (q₂ : ℤ) < p₂ := lt_of_le_of_ne hge hlt_q2
    have hneg : ((q₂ : ℤ) - p₂) * (q₂ - p₃) * (q₂ - p₄) < 0 :=
      mul_neg_of_pos_of_neg
        (mul_pos_of_neg_of_neg (by linarith only [hq2_lt_p2]) (by linarith only [hq2_lt_p2, hp23Z]))
        (by linarith only [hq2_lt_p2, hp23Z, hp34Z])
    linarith only [hPq2, hneg]
  have hq2_p3 : q₂ < p₃ := by
    by_contra hle
    have hge : (p₃ : ℤ) ≤ q₂ := by exact_mod_cast Nat.le_of_not_lt hle
    have hne : (q₂ : ℤ) ≠ p₃ := fun heq => by rw [heq] at hPq2; linarith only [hPq2]
    have hne4 : (q₂ : ℤ) ≠ p₄ := fun heq => by rw [heq] at hPq2; linarith only [hPq2]
    have hp3_lt_q2 : (p₃ : ℤ) < q₂ := lt_of_le_of_ne hge hne.symm
    have hp4_q2 : (p₄ : ℤ) < q₂ := by
      rcases lt_or_gt_of_ne hne4 with hlt | hgt
      · exfalso
        have hneg : ((q₂ : ℤ) - p₂) * (q₂ - p₃) * (q₂ - p₄) < 0 :=
          mul_neg_of_pos_of_neg
            (mul_pos (by linarith only [hp23Z, hp3_lt_q2]) (by linarith only [hp3_lt_q2]))
            (by linarith only [hlt])
        linarith only [hPq2, hneg]
      · exact hgt
    have hp2_pos : (0 : ℤ) < p₂ := by exact_mod_cast hp2.pos
    have ht2_gt : s₂ < t₂ := by
      dsimp [s₂, t₂]
      nlinarith only [hp2_pos, hp23Z, hp34Z, hp4_q2, hq23Z, hq34Z]
    have hhZ : (0 : ℤ) < h := by exact_mod_cast hh
    linarith only [ht2_s2, ht2_gt, hhZ]
  have hq2_p3Z : (q₂ : ℤ) < p₃ := by exact_mod_cast hq2_p3
  have hq3_p3 : q₃ < p₃ := by
    by_contra hle
    have hge : (p₃ : ℤ) ≤ q₃ := by exact_mod_cast Nat.le_of_not_lt hle
    have hne : (p₃ : ℤ) ≠ q₃ := fun heq => by rw [heq] at hQp3; linarith only [hQp3]
    have hne4 : (p₃ : ℤ) ≠ q₄ := fun heq => by rw [heq] at hQp3; linarith only [hQp3]
    have hp3_lt_q3 : (p₃ : ℤ) < q₃ := lt_of_le_of_ne hge hne
    rcases lt_or_gt_of_ne hne4 with hlt | hgt
    · have hpos : 0 < ((p₃ : ℤ) - q₂) * (p₃ - q₃) * (p₃ - q₄) :=
        mul_pos_of_neg_of_neg
          (mul_neg_of_pos_of_neg (by linarith only [hq2_p3Z]) (by linarith only [hp3_lt_q3]))
          (by linarith only [hlt])
      linarith only [hQp3, hpos]
    · exfalso; linarith only [hp3_lt_q3, hq34Z, hgt]
  have hp3_q4Z : (p₃ : ℤ) < q₄ := by
    by_contra hle
    have hge : (q₄ : ℤ) ≤ p₃ := le_of_not_gt hle
    have hne : (q₄ : ℤ) ≠ p₃ := fun heq => by rw [heq] at hPq4; linarith only [hPq4]
    have hq4_lt_p3 : (q₄ : ℤ) < p₃ := lt_of_le_of_ne hge hne
    have hq3_p3Z : (q₃ : ℤ) < p₃ := by exact_mod_cast hq3_p3
    have hpos : 0 < ((p₃ : ℤ) - q₂) * (p₃ - q₃) * (p₃ - q₄) :=
      mul_pos (mul_pos (by linarith only [hq2_p3Z]) (by linarith only [hq3_p3Z]))
        (by linarith only [hq4_lt_p3])
    linarith only [hQp3, hpos]
  have hp4_q4 : p₄ < q₄ := by
    by_contra hle
    have hge : (q₄ : ℤ) ≤ p₄ := by exact_mod_cast Nat.le_of_not_lt hle
    have hne : (q₄ : ℤ) ≠ p₄ := fun heq => by rw [heq] at hPq4; linarith only [hPq4]
    have hq4_lt_p4 : (q₄ : ℤ) < p₄ := lt_of_le_of_ne hge hne
    have hq2_lt_q4 : (q₂ : ℤ) < q₄ := lt_trans hq23Z hq34Z
    have hp2_q2Z : (p₂ : ℤ) < q₂ := by exact_mod_cast hp2_q2
    have hneg : ((q₄ : ℤ) - p₂) * (q₄ - p₃) * (q₄ - p₄) < 0 :=
      mul_neg_of_pos_of_neg
        (mul_pos (by linarith only [hp2_q2Z, hq2_lt_q4]) (by linarith only [hp3_q4Z]))
        (by linarith only [hq4_lt_p4])
    linarith only [hPq4, hneg]
  exact ⟨h96_dvd, hp2_q2, hq23, hq3_p3, hp34, hp4_q4, hcubic⟩

/-! ## Main Theorem 3: Universal `32 ∣ h` for all four-prime simultaneous jumps -/

theorem four_prime_thirty_two_dvd_shift {n h p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : ℕ}
    (hp : IsFourPrimeProd n p₁ p₂ p₃ p₄)
    (hq : IsFourPrimeProd (n + h) q₁ q₂ q₃ q₄)
    (hh : 1 ≤ h) (hj : SimultaneousJump n h) :
    32 ∣ h := by
  have hp1 := hp.1
  have hq1 := hq.1
  have hn_comp : IsCompositeNat n := by
    rcases hp with ⟨h1, h2, h3, h4, h12, h23, h34, rfl⟩
    have h1l := h1.two_le; have h2l := h2.two_le; have h3l := h3.two_le; have h4l := h4.two_le
    have h12_ge : 4 ≤ p₁ * p₂ := by nlinarith
    have h123_ge : 8 ≤ p₁ * p₂ * p₃ := by nlinarith
    have h23_ge : 4 ≤ p₂ * p₃ := by nlinarith
    have h234_ge : 8 ≤ p₂ * p₃ * p₄ := by nlinarith
    refine ⟨by nlinarith, fun hpr => ?_⟩
    have hdvd : p₁ ∣ p₁ * p₂ * p₃ * p₄ := ⟨p₂ * p₃ * p₄, by ring⟩
    rcases (Nat.dvd_prime hpr).mp hdvd with h_1 | h_eq
    · exact h1.ne_one h_1
    · have hlt : p₁ * 1 < p₁ * (p₂ * p₃ * p₄) :=
        Nat.mul_lt_mul_of_pos_left (by omega) h1.pos
      ring_nf at hlt
      omega
  have heven_h : Even h := even_shift_of_composite_simultaneousJump hn_comp hj
  rcases Nat.even_or_odd p₁ with hp1_ev | hp1_od
  · have hp1_2 : p₁ = 2 := (hp1.even_iff).mp hp1_ev
    subst hp1_2
    have hq1_2 : q₁ = 2 := by
      rcases Nat.even_or_odd q₁ with hq1_ev | hq1_od
      · exact (hq1.even_iff).mp hq1_ev
      · exfalso
        have hq12 := hq.2.2.2.2.1; have hq23 := hq.2.2.2.2.2.1; have hq34 := hq.2.2.2.2.2.2.1
        have hq2_od : Odd q₂ := by
          rcases Nat.even_or_odd q₂ with he | ho
          · have := (hq.2.1.even_iff).mp he; have := hq1.two_le; omega
          · exact ho
        have hq3_od : Odd q₃ := by
          rcases Nat.even_or_odd q₃ with he | ho
          · have := (hq.2.2.1.even_iff).mp he; have := hq1.two_le; omega
          · exact ho
        have hq4_od : Odd q₄ := by
          rcases Nat.even_or_odd q₄ with he | ho
          · have := (hq.2.2.2.1.even_iff).mp he; have := hq1.two_le; omega
          · exact ho
        have hnh_od : Odd (n + h) := by
          rw [hq.2.2.2.2.2.2.2]
          exact ((hq1_od.mul hq2_od).mul hq3_od).mul hq4_od
        have hn_ev : Even n := by
          rw [hp.2.2.2.2.2.2.2]
          exact ⟨p₂ * p₃ * p₄, by ring⟩
        rcases hn_ev with ⟨u, hu⟩
        rcases heven_h with ⟨v, hv⟩
        exact (Nat.not_even_iff_odd.mpr hnh_od) ⟨u + v, by omega⟩
    subst hq1_2
    have h96 := (even_four_prime_cubic_shift_and_interlacing hp hq hh hj).1
    exact dvd_trans (by decide : 32 ∣ 96) h96
  · have hq1_od : Odd q₁ := by
      rcases Nat.even_or_odd q₁ with hq1_ev | hq1_od
      · exfalso
        have hq1_2 : q₁ = 2 := (hq1.even_iff).mp hq1_ev
        subst hq1_2
        have hnh_ev : Even (n + h) := by
          rw [hq.2.2.2.2.2.2.2]
          exact ⟨q₂ * q₃ * q₄, by ring⟩
        have hp12 := hp.2.2.2.2.1; have hp23 := hp.2.2.2.2.2.1; have hp34 := hp.2.2.2.2.2.2.1
        have hp2_od : Odd p₂ := by
          rcases Nat.even_or_odd p₂ with he | ho
          · have := (hp.2.1.even_iff).mp he; have := hp1.two_le; omega
          · exact ho
        have hp3_od : Odd p₃ := by
          rcases Nat.even_or_odd p₃ with he | ho
          · have := (hp.2.2.1.even_iff).mp he; have := hp1.two_le; omega
          · exact ho
        have hp4_od : Odd p₄ := by
          rcases Nat.even_or_odd p₄ with he | ho
          · have := (hp.2.2.2.1.even_iff).mp he; have := hp1.two_le; omega
          · exact ho
        have hn_od : Odd n := by
          rw [hp.2.2.2.2.2.2.2]
          exact ((hp1_od.mul hp2_od).mul hp3_od).mul hp4_od
        rcases hn_od with ⟨u, hu⟩
        rcases heven_h with ⟨v, hv⟩
        exact (Nat.not_even_iff_odd.mpr ⟨u + v, by omega⟩) hnh_ev
      · exact hq1_od
    exact odd_four_prime_thirty_two_dvd hp hq hp1_od hq1_od hj

end TruthMines.TotientDivisorJumpShifts
