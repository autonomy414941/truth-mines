module

public import Mathlib.Data.Int.ModEq
public import TruthMines.Results.TotientDivisorJumpShifts.DivisibilityAndEvenJumpsFor4Primes

@[expose] public section

/-!
# Ideal Degree-3 Prouhet–Tarry–Escott Four-Prime Threshold (`h = 5760`, OEIS `A022012`)

This module resolves the sharp shift threshold and prime-constellation classification for
four-prime simultaneous jumps `(n, n + h) = (p₁ p₂ p₃ p₄, q₁ q₂ q₃ q₄)` (`p₁ < p₂ < p₃ < p₄`,
`q₁ < q₂ < q₃ < q₄`) satisfying the equal-sum condition
`p₁ + p₂ + p₃ + p₄ = q₁ + q₂ + q₃ + q₄` (the ideal degree-3 Prouhet–Tarry–Escott regime,
where the symmetric sums `e₁, e₂, e₃` of the two prime quadruples coincide and the shifted
quartics satisfy `Q(X) = P(X) + h`):

* **Oddness and strict quartic root interlacing**: Every such pair consists exclusively of odd
  primes and interlaces strictly as `p₁ < q₁ < q₂ < p₂ < p₃ < q₃ < q₄ < p₄`.
* **Sharp `576 ∣ h` divisibility**: The half-offsets `u_i = (p_i - p₁)/2` and
  `v_j = (q_j - p₁)/2` satisfy `36 ∣ v₁ v₂ v₃ v₄`, hence `576 ∣ h = 16 v₁ v₂ v₃ v₄`.
* **Sharp minimum `h ≥ 5760` and OEIS `A022012` equivalence**: The unique half-offset PTE
  solution below `5760` (at `h = 2880`, half-offsets `(0, 4, 7, 11)` vs `(1, 2, 9, 10)`) is
  universally obstructed modulo `3` for primes, establishing `5760 ≤ h`, with equality
  `h = 5760` if and only if the eight primes form an OEIS `A022012` prime octuplet
  `(p, p+2, p+6, p+12, p+14, p+20, p+24, p+26)` (attained at `p = 17`: `657169 → 662929`).
-/

set_option autoImplicit false

namespace TruthMines.Results.TotientDivisorJumpShifts

/-! ## Certified minimal witness at `h = 5760` (`p = 17`, OEIS `A022012`) -/

private theorem prime_17 : Nat.Prime 17 := by decide
private theorem prime_19 : Nat.Prime 19 := by decide
private theorem prime_23 : Nat.Prime 23 := by decide
private theorem prime_29 : Nat.Prime 29 := by decide
private theorem prime_31 : Nat.Prime 31 := by decide
private theorem prime_37 : Nat.Prime 37 := by decide
private theorem prime_41 : Nat.Prime 41 := by decide
private theorem prime_43 : Nat.Prime 43 := by decide

theorem witness_657169_662929_jump :
    SimultaneousJump 657169 5760 ∧
      IsProdOf4Primes 657169 17 29 31 43 ∧
      IsProdOf4Primes 662929 19 23 37 41 ∧
      17 + 29 + 31 + 43 = 19 + 23 + 37 + 41 := by
  have hc_p12 : Nat.Coprime 17 29 := by decide +kernel
  have hc_p123 : Nat.Coprime (17 * 29) 31 := by decide +kernel
  have hc_p1234 : Nat.Coprime (17 * 29 * 31) 43 := by decide +kernel
  have hc_q12 : Nat.Coprime 19 23 := by decide +kernel
  have hc_q123 : Nat.Coprime (19 * 23) 37 := by decide +kernel
  have hc_q1234 : Nat.Coprime (19 * 23 * 37) 41 := by decide +kernel
  have hphi1 : Nat.totient (17 * 29 * 31 * 43) = 564480 := by
    rw [Nat.totient_mul hc_p1234, Nat.totient_mul hc_p123, Nat.totient_mul hc_p12,
        Nat.totient_prime prime_17, Nat.totient_prime prime_29,
        Nat.totient_prime prime_31, Nat.totient_prime prime_43]
  have hphi2 : Nat.totient (19 * 23 * 37 * 41) = 570240 := by
    rw [Nat.totient_mul hc_q1234, Nat.totient_mul hc_q123, Nat.totient_mul hc_q12,
        Nat.totient_prime prime_19, Nat.totient_prime prime_23,
        Nat.totient_prime prime_37, Nat.totient_prime prime_41]
  have hsig1 : divisorSum (17 * 29 * 31 * 43) = 760320 := by
    rw [divisorSum_mul_of_coprime hc_p1234, divisorSum_mul_of_coprime hc_p123,
        divisorSum_mul_of_coprime hc_p12,
        divisorSum_prime prime_17, divisorSum_prime prime_29,
        divisorSum_prime prime_31, divisorSum_prime prime_43]
  have hsig2 : divisorSum (19 * 23 * 37 * 41) = 766080 := by
    rw [divisorSum_mul_of_coprime hc_q1234, divisorSum_mul_of_coprime hc_q123,
        divisorSum_mul_of_coprime hc_q12,
        divisorSum_prime prime_19, divisorSum_prime prime_23,
        divisorSum_prime prime_37, divisorSum_prime prime_41]
  have h1 : (657169 : ℕ) = 17 * 29 * 31 * 43 := by norm_num
  have h2 : (657169 + 5760 : ℕ) = 19 * 23 * 37 * 41 := by norm_num
  refine ⟨⟨?_, ?_⟩,
    ⟨prime_17, prime_29, prime_31, prime_43, by decide, by decide, by decide, h1⟩,
    ⟨prime_19, prime_23, prime_37, prime_41, by decide, by decide, by decide, by norm_num⟩,
    by decide⟩
  · rw [h1, h2, hphi1, hphi2]
  · rw [h1, h2, hsig1, hsig2]

/-- The minimal odd four-prime ideal PTE simultaneous jump shift `h = 5760 = 22 * 256 + 128`
is not divisible by `256`, showing that odd four-prime simultaneous jumps do not satisfy
`256 ∣ h` in general (their proved general 2-adic/divisibility bound is `32 ∣ h` in general and
`576 ∣ h` in the ideal degree-3 PTE regime). -/
theorem not_256_dvd_minimal_pte_shift : ¬ (256 : ℕ) ∣ 5760 := by
  decide

/-! ## Cubic sign-alternation exclusion and strict quartic root interlacing -/

private theorem cubic_no_alt_four {A B C x₁ x₂ x₃ x₄ : ℤ}
    (h12 : x₁ < x₂) (h23 : x₂ < x₃) (h34 : x₃ < x₄)
    (hf1 : 0 < 4 * x₁ ^ 3 + A * x₁ ^ 2 + B * x₁ + C)
    (hf2 : 4 * x₂ ^ 3 + A * x₂ ^ 2 + B * x₂ + C < 0)
    (hf3 : 0 < 4 * x₃ ^ 3 + A * x₃ ^ 2 + B * x₃ + C)
    (hf4 : 4 * x₄ ^ 3 + A * x₄ ^ 2 + B * x₄ + C < 0) :
    False := by
  have d21 : 0 < x₂ - x₁ := by omega
  have d31 : 0 < x₃ - x₁ := by omega
  have d41 : 0 < x₄ - x₁ := by omega
  have d32 : 0 < x₃ - x₂ := by omega
  have d42 : 0 < x₄ - x₂ := by omega
  have d43 : 0 < x₄ - x₃ := by omega
  have hid :
      (x₄ - x₂) * (x₄ - x₃) * (x₃ - x₂) * (4 * x₁ ^ 3 + A * x₁ ^ 2 + B * x₁ + C) -
      (x₄ - x₁) * (x₄ - x₃) * (x₃ - x₁) * (4 * x₂ ^ 3 + A * x₂ ^ 2 + B * x₂ + C) +
      (x₄ - x₁) * (x₄ - x₂) * (x₂ - x₁) * (4 * x₃ ^ 3 + A * x₃ ^ 2 + B * x₃ + C) -
      (x₃ - x₁) * (x₃ - x₂) * (x₂ - x₁) * (4 * x₄ ^ 3 + A * x₄ ^ 2 + B * x₄ + C) =
      -4 * ((x₄ - x₃) * (x₄ - x₂) * (x₄ - x₁) * (x₃ - x₂) * (x₃ - x₁) * (x₂ - x₁)) := by
    ring
  have hc1 : 0 < (x₄ - x₂) * (x₄ - x₃) * (x₃ - x₂) := mul_pos (mul_pos d42 d43) d32
  have hc2 : 0 < (x₄ - x₁) * (x₄ - x₃) * (x₃ - x₁) := mul_pos (mul_pos d41 d43) d31
  have hc3 : 0 < (x₄ - x₁) * (x₄ - x₂) * (x₂ - x₁) := mul_pos (mul_pos d41 d42) d21
  have hc4 : 0 < (x₃ - x₁) * (x₃ - x₂) * (x₂ - x₁) := mul_pos (mul_pos d31 d32) d21
  have ht1 : 0 < (x₄ - x₂) * (x₄ - x₃) * (x₃ - x₂) * (4 * x₁ ^ 3 + A * x₁ ^ 2 + B * x₁ + C) :=
    mul_pos hc1 hf1
  have ht2 : (x₄ - x₁) * (x₄ - x₃) * (x₃ - x₁) * (4 * x₂ ^ 3 + A * x₂ ^ 2 + B * x₂ + C) < 0 :=
    mul_neg_of_pos_of_neg hc2 hf2
  have ht3 : 0 < (x₄ - x₁) * (x₄ - x₂) * (x₂ - x₁) * (4 * x₃ ^ 3 + A * x₃ ^ 2 + B * x₃ + C) :=
    mul_pos hc3 hf3
  have ht4 : (x₃ - x₁) * (x₃ - x₂) * (x₂ - x₁) * (4 * x₄ ^ 3 + A * x₄ ^ 2 + B * x₄ + C) < 0 :=
    mul_neg_of_pos_of_neg hc4 hf4
  have hprod6 : 0 < (x₄ - x₃) * (x₄ - x₂) * (x₄ - x₁) * (x₃ - x₂) * (x₃ - x₁) * (x₂ - x₁) :=
    mul_pos (mul_pos (mul_pos (mul_pos (mul_pos d43 d42) d41) d32) d31) d21
  linarith only [hid, ht1, ht2, ht3, ht4, hprod6]

set_option maxHeartbeats 800000 in
private theorem quartic_shift_interlacing {p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ h : ℤ}
    (hp12 : p₁ < p₂) (hp23 : p₂ < p₃) (hp34 : p₃ < p₄)
    (hq12 : q₁ < q₂) (hq23 : q₂ < q₃) (hq34 : q₃ < q₄)
    (hh : 0 < h)
    (hshift : ∀ X : ℤ,
      (X - q₁) * (X - q₂) * (X - q₃) * (X - q₄) =
        (X - p₁) * (X - p₂) * (X - p₃) * (X - p₄) + h) :
    p₁ < q₁ ∧ q₁ < q₂ ∧ q₂ < p₂ ∧ p₂ < p₃ ∧ p₃ < q₃ ∧ q₃ < q₄ ∧ q₄ < p₄ := by
  have hQ_pos : ∀ X : ℤ, (X - p₁) * (X - p₂) * (X - p₃) * (X - p₄) = 0 →
      0 < (X - q₁) * (X - q₂) * (X - q₃) * (X - q₄) := fun X hP => by
    have hs := hshift X
    linarith only [hs, hP, hh]
  have hP_neg : ∀ X : ℤ, (X - q₁) * (X - q₂) * (X - q₃) * (X - q₄) = 0 →
      (X - p₁) * (X - p₂) * (X - p₃) * (X - p₄) < 0 := fun X hQ => by
    have hs := hshift X
    linarith only [hs, hQ, hh]
  have h_in_intervals : ∀ x : ℤ, (x - p₁) * (x - p₂) * (x - p₃) * (x - p₄) < 0 →
      (p₁ < x ∧ x < p₂) ∨ (p₃ < x ∧ x < p₄) := by
    intro x hx
    have hne1 : x ≠ p₁ := fun he => by rw [he] at hx; norm_num at hx
    have hne2 : x ≠ p₂ := fun he => by rw [he] at hx; norm_num at hx
    have hne3 : x ≠ p₃ := fun he => by rw [he] at hx; norm_num at hx
    have hne4 : x ≠ p₄ := fun he => by rw [he] at hx; norm_num at hx
    rcases lt_or_gt_of_ne hne1 with h1 | h1
    · exfalso
      have hpos : 0 < (x - p₁) * (x - p₂) * (x - p₃) * (x - p₄) :=
        mul_pos_of_neg_of_neg
          (mul_neg_of_pos_of_neg
            (mul_pos_of_neg_of_neg (by linarith only [h1]) (by linarith only [h1, hp12]))
            (by linarith only [h1, hp12, hp23]))
          (by linarith only [h1, hp12, hp23, hp34])
      linarith only [hx, hpos]
    · rcases lt_or_gt_of_ne hne2 with h2 | h2
      · left; exact ⟨h1, h2⟩
      · rcases lt_or_gt_of_ne hne3 with h3 | h3
        · exfalso
          have hpos : 0 < (x - p₁) * (x - p₂) * (x - p₃) * (x - p₄) :=
            mul_pos_of_neg_of_neg
              (mul_neg_of_pos_of_neg
                (mul_pos (by linarith only [h1]) (by linarith only [h2]))
                (by linarith only [h3]))
              (by linarith only [h3, hp34])
          linarith only [hx, hpos]
        · rcases lt_or_gt_of_ne hne4 with h4 | h4
          · right; exact ⟨h3, h4⟩
          · exfalso
            have hpos : 0 < (x - p₁) * (x - p₂) * (x - p₃) * (x - p₄) :=
              mul_pos (mul_pos (mul_pos (by linarith only [h1]) (by linarith only [h2]))
                (by linarith only [h3])) (by linarith only [h4])
            linarith only [hx, hpos]
  have hq1_int := h_in_intervals q₁ (hP_neg q₁ (by ring))
  have hq2_int := h_in_intervals q₂ (hP_neg q₂ (by ring))
  have hq3_int := h_in_intervals q₃ (hP_neg q₃ (by ring))
  have hq4_int := h_in_intervals q₄ (hP_neg q₄ (by ring))
  have hp1_q1 : p₁ < q₁ := by
    rcases hq1_int with ⟨h, _⟩ | ⟨h, _⟩
    · exact h
    · linarith only [hp12, hp23, h]
  have hq4_p4 : q₄ < p₄ := by
    rcases hq4_int with ⟨_, h⟩ | ⟨_, h⟩
    · linarith only [h, hp23, hp34]
    · exact h
  set e1 : ℤ := p₁ + p₂ + p₃ + p₄
  set e2 : ℤ := p₁ * p₂ + p₁ * p₃ + p₁ * p₄ + p₂ * p₃ + p₂ * p₄ + p₃ * p₄
  set e3 : ℤ := p₁ * p₂ * p₃ + p₁ * p₂ * p₄ + p₁ * p₃ * p₄ + p₂ * p₃ * p₄
  set f1 : ℤ := q₁ + q₂ + q₃ + q₄
  set f2 : ℤ := q₁ * q₂ + q₁ * q₃ + q₁ * q₄ + q₂ * q₃ + q₂ * q₄ + q₃ * q₄
  set f3 : ℤ := q₁ * q₂ * q₃ + q₁ * q₂ * q₄ + q₁ * q₃ * q₄ + q₂ * q₃ * q₄
  have hpoly_diff : ∀ X : ℤ,
      -(f1 - e1) * X ^ 3 + (f2 - e2) * X ^ 2 - (f3 - e3) * X +
        (q₁ * q₂ * q₃ * q₄ - p₁ * p₂ * p₃ * p₄ - h) = 0 := by
    intro X
    have hs := hshift X
    have hexp : ((X - q₁) * (X - q₂) * (X - q₃) * (X - q₄)) -
        ((X - p₁) * (X - p₂) * (X - p₃) * (X - p₄) + h) =
        -(f1 - e1) * X ^ 3 + (f2 - e2) * X ^ 2 - (f3 - e3) * X +
          (q₁ * q₂ * q₃ * q₄ - p₁ * p₂ * p₃ * p₄ - h) := by
      dsimp [e1, e2, e3, f1, f2, f3]; ring
    linarith only [hs, hexp]
  have hd0 := hpoly_diff 0
  have hd1 := hpoly_diff 1
  have hdm1 := hpoly_diff (-1)
  have hd2 := hpoly_diff 2
  have he1 : f1 = e1 := by linarith only [hd0, hd1, hdm1, hd2]
  have he2 : f2 = e2 := by linarith only [hd0, hd1, hdm1, hd2]
  have he3 : f3 = e3 := by linarith only [hd0, hd1, hdm1, hd2]
  have hPp_id : ∀ x : ℤ,
      4 * x ^ 3 + (-3 * e1) * x ^ 2 + (2 * e2) * x + (-e3) =
        (x - p₂) * (x - p₃) * (x - p₄) + (x - p₁) * (x - p₃) * (x - p₄) +
        (x - p₁) * (x - p₂) * (x - p₄) + (x - p₁) * (x - p₂) * (x - p₃) := by
    intro x; dsimp [e1, e2, e3]; ring
  have hQp_id : ∀ x : ℤ,
      4 * x ^ 3 + (-3 * e1) * x ^ 2 + (2 * e2) * x + (-e3) =
        (x - q₂) * (x - q₃) * (x - q₄) + (x - q₁) * (x - q₃) * (x - q₄) +
        (x - q₁) * (x - q₂) * (x - q₄) + (x - q₁) * (x - q₂) * (x - q₃) := by
    intro x; rw [← he1, ← he2, ← he3]; dsimp [f1, f2, f3]; ring
  have hf_p2 : 0 < 4 * p₂ ^ 3 + (-3 * e1) * p₂ ^ 2 + (2 * e2) * p₂ + (-e3) := by
    have hid : 4 * p₂ ^ 3 + (-3 * e1) * p₂ ^ 2 + (2 * e2) * p₂ + (-e3) = (p₂ - p₁) * (p₂ - p₃) * (p₂ - p₄) := by
      rw [hPp_id p₂]; ring
    have hpos : 0 < (p₂ - p₁) * (p₂ - p₃) * (p₂ - p₄) :=
      mul_pos_of_neg_of_neg
        (mul_neg_of_pos_of_neg (by linarith only [hp12]) (by linarith only [hp23]))
        (by linarith only [hp23, hp34])
    linarith only [hid, hpos]
  have hf_p3 : 4 * p₃ ^ 3 + (-3 * e1) * p₃ ^ 2 + (2 * e2) * p₃ + (-e3) < 0 := by
    have hid : 4 * p₃ ^ 3 + (-3 * e1) * p₃ ^ 2 + (2 * e2) * p₃ + (-e3) = (p₃ - p₁) * (p₃ - p₂) * (p₃ - p₄) := by
      rw [hPp_id p₃]; ring
    have hneg : (p₃ - p₁) * (p₃ - p₂) * (p₃ - p₄) < 0 :=
      mul_neg_of_pos_of_neg
        (mul_pos (by linarith only [hp12, hp23]) (by linarith only [hp23]))
        (by linarith only [hp34])
    linarith only [hid, hneg]
  have hf_q1 : 4 * q₁ ^ 3 + (-3 * e1) * q₁ ^ 2 + (2 * e2) * q₁ + (-e3) < 0 := by
    have hid : 4 * q₁ ^ 3 + (-3 * e1) * q₁ ^ 2 + (2 * e2) * q₁ + (-e3) = (q₁ - q₂) * (q₁ - q₃) * (q₁ - q₄) := by
      rw [hQp_id q₁]; ring
    have hneg : (q₁ - q₂) * (q₁ - q₃) * (q₁ - q₄) < 0 :=
      mul_neg_of_pos_of_neg
        (mul_pos_of_neg_of_neg (by linarith only [hq12]) (by linarith only [hq12, hq23]))
        (by linarith only [hq12, hq23, hq34])
    linarith only [hid, hneg]
  have hf_q2 : 0 < 4 * q₂ ^ 3 + (-3 * e1) * q₂ ^ 2 + (2 * e2) * q₂ + (-e3) := by
    have hid : 4 * q₂ ^ 3 + (-3 * e1) * q₂ ^ 2 + (2 * e2) * q₂ + (-e3) = (q₂ - q₁) * (q₂ - q₃) * (q₂ - q₄) := by
      rw [hQp_id q₂]; ring
    have hpos : 0 < (q₂ - q₁) * (q₂ - q₃) * (q₂ - q₄) :=
      mul_pos_of_neg_of_neg
        (mul_neg_of_pos_of_neg (by linarith only [hq12]) (by linarith only [hq23]))
        (by linarith only [hq23, hq34])
    linarith only [hid, hpos]
  have hf_q3 : 4 * q₃ ^ 3 + (-3 * e1) * q₃ ^ 2 + (2 * e2) * q₃ + (-e3) < 0 := by
    have hid : 4 * q₃ ^ 3 + (-3 * e1) * q₃ ^ 2 + (2 * e2) * q₃ + (-e3) = (q₃ - q₁) * (q₃ - q₂) * (q₃ - q₄) := by
      rw [hQp_id q₃]; ring
    have hneg : (q₃ - q₁) * (q₃ - q₂) * (q₃ - q₄) < 0 :=
      mul_neg_of_pos_of_neg
        (mul_pos (by linarith only [hq12, hq23]) (by linarith only [hq23]))
        (by linarith only [hq34])
    linarith only [hid, hneg]
  have hf_q4 : 0 < 4 * q₄ ^ 3 + (-3 * e1) * q₄ ^ 2 + (2 * e2) * q₄ + (-e3) := by
    have hid : 4 * q₄ ^ 3 + (-3 * e1) * q₄ ^ 2 + (2 * e2) * q₄ + (-e3) = (q₄ - q₁) * (q₄ - q₂) * (q₄ - q₃) := by
      rw [hQp_id q₄]; ring
    have hpos : 0 < (q₄ - q₁) * (q₄ - q₂) * (q₄ - q₃) :=
      mul_pos (mul_pos (by linarith only [hq12, hq23, hq34]) (by linarith only [hq23, hq34]))
        (by linarith only [hq34])
    linarith only [hid, hpos]
  have hq2_p2 : q₂ < p₂ := by
    by_contra hge
    have hp2_le_q2 : p₂ ≤ q₂ := le_of_not_gt hge
    rcases hq2_int with ⟨_, h2⟩ | ⟨h2, _⟩
    · linarith only [hp2_le_q2, h2]
    · rcases hq1_int with ⟨_, h1⟩ | ⟨h1, _⟩
      · have hQp2 := hQ_pos p₂ (by ring)
        have hneg : (p₂ - q₁) * (p₂ - q₂) * (p₂ - q₃) * (p₂ - q₄) < 0 :=
          mul_neg_of_pos_of_neg
            (mul_pos_of_neg_of_neg
              (mul_neg_of_pos_of_neg (by linarith only [h1]) (by linarith only [hp23, h2]))
              (by linarith only [hp23, h2, hq23]))
            (by linarith only [hp23, h2, hq23, hq34])
        linarith only [hQp2, hneg]
      · exact cubic_no_alt_four (by linarith only [hp23, h1]) hq12 hq23 hf_p2 hf_q1 hf_q2 hf_q3
  have hp3_q3 : p₃ < q₃ := by
    by_contra hge
    have hq3_le_p3 : q₃ ≤ p₃ := le_of_not_gt hge
    rcases hq3_int with ⟨_, h3⟩ | ⟨h3, _⟩
    · have hq4_lt_p3 : q₄ < p₃ := by
        rcases hq4_int with ⟨_, h4⟩ | ⟨h4, _⟩
        · linarith only [h4, hp23]
        · exfalso
          have hQp3 := hQ_pos p₃ (by ring)
          have hneg : (p₃ - q₁) * (p₃ - q₂) * (p₃ - q₃) * (p₃ - q₄) < 0 :=
            mul_neg_of_pos_of_neg
              (mul_pos
                (mul_pos (by linarith only [hq12, hq23, h3, hp23]) (by linarith only [hq23, h3, hp23]))
                (by linarith only [h3, hp23]))
              (by linarith only [h4])
          linarith only [hQp3, hneg]
      exact cubic_no_alt_four hq23 hq34 hq4_lt_p3 hf_q2 hf_q3 hf_q4 hf_p3
    · linarith only [hq3_le_p3, h3]
  exact ⟨hp1_q1, hq12, hq2_p2, hp23, hp3_q3, hq34, hq4_p4⟩

/-! ## Modulo 4 and modulo 9 divisibility (`576 ∣ h`) -/

private def checkPteMod4 : Bool :=
  (List.range 4).all fun v₁ =>
  (List.range 4).all fun v₂ =>
  (List.range 4).all fun v₃ =>
  (List.range 4).all fun v₄ =>
  (List.range 4).all fun u₂ =>
  (List.range 4).all fun u₃ =>
    let u₄ := (v₁ + v₂ + v₃ + v₄ + 8 - u₂ - u₃) % 4
    if (v₁ * v₂ + v₁ * v₃ + v₁ * v₄ + v₂ * v₃ + v₂ * v₄ + v₃ * v₄) % 4 ==
         (u₂ * u₃ + u₂ * u₄ + u₃ * u₄) % 4 &&
       (v₁ * v₂ * v₃ + v₁ * v₂ * v₄ + v₁ * v₃ * v₄ + v₂ * v₃ * v₄) % 4 ==
         (u₂ * u₃ * u₄) % 4 then
      (v₁ * v₂ * v₃ * v₄) % 4 == 0
    else true

private theorem checkPteMod4_ok : checkPteMod4 = true := by decide +kernel

private def checkPteMod3 : Bool :=
  (List.range 3).all fun v₁ =>
  (List.range 3).all fun v₂ =>
  (List.range 3).all fun v₃ =>
  (List.range 3).all fun v₄ =>
  (List.range 3).all fun u₂ =>
  (List.range 3).all fun u₃ =>
    let u₄ := (v₁ + v₂ + v₃ + v₄ + 6 - u₂ - u₃) % 3
    if (v₁ * v₂ + v₁ * v₃ + v₁ * v₄ + v₂ * v₃ + v₂ * v₄ + v₃ * v₄) % 3 ==
         (u₂ * u₃ + u₂ * u₄ + u₃ * u₄) % 3 &&
       (v₁ * v₂ * v₃ + v₁ * v₂ * v₄ + v₁ * v₃ * v₄ + v₂ * v₃ * v₄) % 3 ==
         (u₂ * u₃ * u₄) % 3 then
      (v₁ * v₂ * v₃ * v₄) % 3 == 0
    else true

private theorem checkPteMod3_ok : checkPteMod3 = true := by decide +kernel

private def checkPteMod9Single : Bool :=
  [3, 6].all fun va =>
  [1, 2, 4, 5, 7, 8].all fun vb =>
  [1, 2, 4, 5, 7, 8].all fun vc =>
  [1, 2, 4, 5, 7, 8].all fun vd =>
  (List.range 9).all fun u₂ =>
  (List.range 9).all fun u₃ =>
    let u₄ := (va + vb + vc + vd + 18 - u₂ - u₃) % 9
    !((va * vb + va * vc + va * vd + vb * vc + vb * vd + vc * vd) % 9 ==
        (u₂ * u₃ + u₂ * u₄ + u₃ * u₄) % 9 &&
      (va * vb * vc + va * vb * vd + va * vc * vd + vb * vc * vd) % 9 ==
        (u₂ * u₃ * u₄) % 9)

private theorem checkPteMod9Single_ok : checkPteMod9Single = true := by decide +kernel

private def remNat (m : ℕ) (x : ℤ) : ℕ := (x % (m : ℤ)).toNat

private theorem remNat_lt {m : ℕ} (hm : 0 < m) (x : ℤ) : remNat m x < m := by
  unfold remNat
  have h0 : 0 ≤ x % (m : ℤ) := Int.emod_nonneg x (by omega)
  have h1 : x % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos x (by omega)
  omega

private theorem modEq_remNat {m : ℕ} (hm : 0 < m) (x : ℤ) :
    Int.ModEq (m : ℤ) x (remNat m x : ℤ) := by
  unfold remNat
  change x % (m : ℤ) = ((x % (m : ℤ)).toNat : ℤ) % (m : ℤ)
  rw [Int.toNat_of_nonneg (Int.emod_nonneg x (by omega)), Int.emod_emod]

private theorem int_cast_nat_mod (A m : ℕ) : (A : ℤ) % (m : ℤ) = ((A % m : ℕ) : ℤ) := by
  by_cases hm : m = 0
  · subst hm; simp
  · have hdiv : (A : ℤ) = (m : ℤ) * (A / m : ℕ) + (A % m : ℕ) := by
      exact_mod_cast (Nat.div_add_mod A m).symm
    have hlt : ((A % m : ℕ) : ℤ) < (m : ℤ) := by
      exact_mod_cast Nat.mod_lt A (Nat.pos_of_ne_zero hm)
    have hnn : (0 : ℤ) ≤ ((A % m : ℕ) : ℤ) := Nat.cast_nonneg _
    rw [hdiv, add_comm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hnn hlt]

private theorem nat_mod_eq_of_int_modEq {m A B : ℕ}
    (h : Int.ModEq (m : ℤ) (A : ℤ) (B : ℤ)) : A % m = B % m := by
  change (A : ℤ) % (m : ℤ) = (B : ℤ) % (m : ℤ) at h
  rw [int_cast_nat_mod, int_cast_nat_mod] at h
  exact Nat.cast_inj.mp h

private theorem pte_mod_transfer (m : ℕ) (hm : 0 < m)
    {u₂ u₃ u₄ v₁ v₂ v₃ v₄ : ℤ}
    (he1 : v₁ + v₂ + v₃ + v₄ = u₂ + u₃ + u₄)
    (he2 : v₁ * v₂ + v₁ * v₃ + v₁ * v₄ + v₂ * v₃ + v₂ * v₄ + v₃ * v₄ =
           u₂ * u₃ + u₂ * u₄ + u₃ * u₄)
    (he3 : v₁ * v₂ * v₃ + v₁ * v₂ * v₄ + v₁ * v₃ * v₄ + v₂ * v₃ * v₄ =
           u₂ * u₃ * u₄) :
    let r₁ := remNat m v₁
    let r₂ := remNat m v₂
    let r₃ := remNat m v₃
    let r₄ := remNat m v₄
    let s₂ := remNat m u₂
    let s₃ := remNat m u₃
    let s₄ := remNat m u₄
    (r₁ + r₂ + r₃ + r₄ + 2 * m - s₂ - s₃) % m = s₄ ∧
    (r₁ * r₂ + r₁ * r₃ + r₁ * r₄ + r₂ * r₃ + r₂ * r₄ + r₃ * r₄) % m =
      (s₂ * s₃ + s₂ * s₄ + s₃ * s₄) % m ∧
    (r₁ * r₂ * r₃ + r₁ * r₂ * r₄ + r₁ * r₃ * r₄ + r₂ * r₃ * r₄) % m =
      (s₂ * s₃ * s₄) % m ∧
    Int.ModEq (m : ℤ) (v₁ * v₂ * v₃ * v₄) ((r₁ * r₂ * r₃ * r₄ : ℕ) : ℤ) := by
  dsimp only
  have mv1 := modEq_remNat hm v₁
  have mv2 := modEq_remNat hm v₂
  have mv3 := modEq_remNat hm v₃
  have mv4 := modEq_remNat hm v₄
  have mu2 := modEq_remNat hm u₂
  have mu3 := modEq_remNat hm u₃
  have mu4 := modEq_remNat hm u₄
  have hs2_lt := remNat_lt hm u₂
  have hs3_lt := remNat_lt hm u₃
  have hs4_lt := remNat_lt hm u₄
  have me1 : Int.ModEq (m : ℤ)
      (((remNat m v₁ + remNat m v₂ + remNat m v₃ + remNat m v₄ : ℕ) : ℤ))
      (((remNat m u₂ + remNat m u₃ + remNat m u₄ : ℕ) : ℤ)) := by
    push_cast
    exact (((mv1.symm.add mv2.symm).add mv3.symm).add mv4.symm).trans
      (he1 ▸ ((mu2.add mu3).add mu4))
  have hs4_eq : (remNat m v₁ + remNat m v₂ + remNat m v₃ + remNat m v₄ + 2 * m -
      remNat m u₂ - remNat m u₃) % m = remNat m u₄ := by
    have hle1 : remNat m u₂ ≤ remNat m v₁ + remNat m v₂ + remNat m v₃ + remNat m v₄ + 2 * m := by omega
    have hle2 : remNat m u₃ ≤ remNat m v₁ + remNat m v₂ + remNat m v₃ + remNat m v₄ + 2 * m - remNat m u₂ := by omega
    have hcast : ((remNat m v₁ + remNat m v₂ + remNat m v₃ + remNat m v₄ + 2 * m -
        remNat m u₂ - remNat m u₃ : ℕ) : ℤ) =
        ((remNat m v₁ + remNat m v₂ + remNat m v₃ + remNat m v₄ : ℕ) : ℤ) + 2 * (m : ℤ) -
        (remNat m u₂ : ℤ) - (remNat m u₃ : ℤ) := by
      zify [hle1, hle2]
    have m_lhs : Int.ModEq (m : ℤ)
        (((remNat m v₁ + remNat m v₂ + remNat m v₃ + remNat m v₄ + 2 * m -
          remNat m u₂ - remNat m u₃ : ℕ) : ℤ))
        (remNat m u₄ : ℤ) := by
      rw [hcast]
      have m_2m : Int.ModEq (m : ℤ) (2 * (m : ℤ)) 0 := by
        change (2 * (m : ℤ)) % (m : ℤ) = 0 % (m : ℤ)
        rw [mul_comm, Int.mul_emod_right, Int.zero_emod]
      have m_step := ((me1.add m_2m).sub (Int.ModEq.refl (remNat m u₂ : ℤ))).sub
        (Int.ModEq.refl (remNat m u₃ : ℤ))
      have hr : (((remNat m u₂ + remNat m u₃ + remNat m u₄ : ℕ) : ℤ) + 0 -
          (remNat m u₂ : ℤ) - (remNat m u₃ : ℤ)) = (remNat m u₄ : ℤ) := by push_cast; ring
      rwa [hr] at m_step
    have hmod_eq := nat_mod_eq_of_int_modEq m_lhs
    rwa [Nat.mod_eq_of_lt hs4_lt] at hmod_eq
  have me2 : Int.ModEq (m : ℤ)
      (((remNat m v₁ * remNat m v₂ + remNat m v₁ * remNat m v₃ + remNat m v₁ * remNat m v₄ +
         remNat m v₂ * remNat m v₃ + remNat m v₂ * remNat m v₄ + remNat m v₃ * remNat m v₄ : ℕ) : ℤ))
      (((remNat m u₂ * remNat m u₃ + remNat m u₂ * remNat m u₄ + remNat m u₃ * remNat m u₄ : ℕ) : ℤ)) := by
    push_cast
    have mL := (((((mv1.mul mv2).add (mv1.mul mv3)).add (mv1.mul mv4)).add (mv2.mul mv3)).add
      (mv2.mul mv4)).add (mv3.mul mv4)
    have mR := ((mu2.mul mu3).add (mu2.mul mu4)).add (mu3.mul mu4)
    exact mL.symm.trans (he2 ▸ mR)
  have me3 : Int.ModEq (m : ℤ)
      (((remNat m v₁ * remNat m v₂ * remNat m v₃ + remNat m v₁ * remNat m v₂ * remNat m v₄ +
         remNat m v₁ * remNat m v₃ * remNat m v₄ + remNat m v₂ * remNat m v₃ * remNat m v₄ : ℕ) : ℤ))
      (((remNat m u₂ * remNat m u₃ * remNat m u₄ : ℕ) : ℤ)) := by
    push_cast
    have mL := ((((mv1.mul mv2).mul mv3).add ((mv1.mul mv2).mul mv4)).add
      ((mv1.mul mv3).mul mv4)).add ((mv2.mul mv3).mul mv4)
    have mR := (mu2.mul mu3).mul mu4
    exact mL.symm.trans (he3 ▸ mR)
  have mprod : Int.ModEq (m : ℤ) (v₁ * v₂ * v₃ * v₄)
      (((remNat m v₁ * remNat m v₂ * remNat m v₃ * remNat m v₄ : ℕ) : ℤ)) := by
    push_cast
    exact ((mv1.mul mv2).mul mv3).mul mv4
  exact ⟨hs4_eq, nat_mod_eq_of_int_modEq me2, nat_mod_eq_of_int_modEq me3, mprod⟩

private theorem pte_half_offsets_dvd_36 {u₂ u₃ u₄ v₁ v₂ v₃ v₄ : ℤ}
    (he1 : v₁ + v₂ + v₃ + v₄ = u₂ + u₃ + u₄)
    (he2 : v₁ * v₂ + v₁ * v₃ + v₁ * v₄ + v₂ * v₃ + v₂ * v₄ + v₃ * v₄ =
           u₂ * u₃ + u₂ * u₄ + u₃ * u₄)
    (he3 : v₁ * v₂ * v₃ + v₁ * v₂ * v₄ + v₁ * v₃ * v₄ + v₂ * v₃ * v₄ =
           u₂ * u₃ * u₄) :
    (36 : ℤ) ∣ v₁ * v₂ * v₃ * v₄ := by
  -- 1. Divisibility by 4 via checkPteMod4
  have h4 : (4 : ℤ) ∣ v₁ * v₂ * v₃ * v₄ := by
    obtain ⟨hs4, hm2, hm3, mprod⟩ := pte_mod_transfer 4 (by decide) he1 he2 he3
    have hok := checkPteMod4_ok
    simp only [checkPteMod4, List.all_eq_true, List.mem_range] at hok
    have hspec := hok (remNat 4 v₁) (remNat_lt (by decide) v₁)
      (remNat 4 v₂) (remNat_lt (by decide) v₂)
      (remNat 4 v₃) (remNat_lt (by decide) v₃)
      (remNat 4 v₄) (remNat_lt (by decide) v₄)
      (remNat 4 u₂) (remNat_lt (by decide) u₂)
      (remNat 4 u₃) (remNat_lt (by decide) u₃)
    rw [show 2 * 4 = 8 from rfl] at hs4
    rw [hs4] at hspec
    simp only [hm2, hm3, beq_self_eq_true, Bool.and_self, ↓reduceIte, beq_iff_eq] at hspec
    have hmodZ : (v₁ * v₂ * v₃ * v₄) % 4 = 0 := by
      have hmZ : (v₁ * v₂ * v₃ * v₄) % 4 =
          (((remNat 4 v₁ * remNat 4 v₂ * remNat 4 v₃ * remNat 4 v₄ : ℕ) : ℤ)) % 4 := mprod
      rw [hmZ, show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, int_cast_nat_mod, hspec]; rfl
    exact Int.dvd_of_emod_eq_zero hmodZ
  -- 2. Divisibility by 3 via checkPteMod3
  have h3_exists : v₁ % 3 = 0 ∨ v₂ % 3 = 0 ∨ v₃ % 3 = 0 ∨ v₄ % 3 = 0 := by
    obtain ⟨hs4, hm2, hm3, mprod⟩ := pte_mod_transfer 3 (by decide) he1 he2 he3
    have hok := checkPteMod3_ok
    simp only [checkPteMod3, List.all_eq_true, List.mem_range] at hok
    have hspec := hok (remNat 3 v₁) (remNat_lt (by decide) v₁)
      (remNat 3 v₂) (remNat_lt (by decide) v₂)
      (remNat 3 v₃) (remNat_lt (by decide) v₃)
      (remNat 3 v₄) (remNat_lt (by decide) v₄)
      (remNat 3 u₂) (remNat_lt (by decide) u₂)
      (remNat 3 u₃) (remNat_lt (by decide) u₃)
    rw [show 2 * 3 = 6 from rfl] at hs4
    rw [hs4] at hspec
    simp only [hm2, hm3, beq_self_eq_true, Bool.and_self, ↓reduceIte, beq_iff_eq] at hspec
    have h3dvd : 3 ∣ remNat 3 v₁ * remNat 3 v₂ * remNat 3 v₃ * remNat 3 v₄ :=
      Nat.dvd_of_mod_eq_zero hspec
    have hp3 : Nat.Prime 3 := by decide
    have rem3_zero : ∀ x : ℤ, 3 ∣ remNat 3 x → x % 3 = 0 := fun x hx => by
      have hlt := remNat_lt (by decide : 0 < 3) x
      have h0 : remNat 3 x = 0 := by omega
      unfold remNat at h0
      have hnn := Int.emod_nonneg x (by decide : (3 : ℤ) ≠ 0)
      omega
    rcases (hp3.dvd_mul).mp h3dvd with h123 | h4_
    · rcases (hp3.dvd_mul).mp h123 with h12 | h3_
      · rcases (hp3.dvd_mul).mp h12 with h1_ | h2_
        · exact Or.inl (rem3_zero v₁ h1_)
        · exact Or.inr (Or.inl (rem3_zero v₂ h2_))
      · exact Or.inr (Or.inr (Or.inl (rem3_zero v₃ h3_)))
    · exact Or.inr (Or.inr (Or.inr (rem3_zero v₄ h4_)))
  -- 3. Divisibility by 9: rule out single multiple of 3 not divisible by 9
  have h_no_single : ∀ va vb vc vd : ℤ,
      va + vb + vc + vd = u₂ + u₃ + u₄ →
      va * vb + va * vc + va * vd + vb * vc + vb * vd + vc * vd =
        u₂ * u₃ + u₂ * u₄ + u₃ * u₄ →
      va * vb * vc + va * vb * vd + va * vc * vd + vb * vc * vd = u₂ * u₃ * u₄ →
      va % 3 = 0 → va % 9 ≠ 0 → vb % 3 ≠ 0 → vc % 3 ≠ 0 → vd % 3 ≠ 0 → False := by
    intro va vb vc vd hs1 hs2 hs3 hva0 hva9 hvb hvc hvd
    obtain ⟨hs4, hm2, hm3, _⟩ := pte_mod_transfer 9 (by decide) hs1 hs2 hs3
    have hok := checkPteMod9Single_ok
    simp only [checkPteMod9Single, List.all_eq_true] at hok
    have mem36 : remNat 9 va ∈ ([3, 6] : List ℕ) := by
      unfold remNat
      have : va % 9 = 3 ∨ va % 9 = 6 := by omega
      rcases this with h | h <;> simp [h]
    have mem_unit : ∀ x : ℤ, x % 3 ≠ 0 → remNat 9 x ∈ ([1, 2, 4, 5, 7, 8] : List ℕ) :=
      fun x hx => by
        unfold remNat
        have : x % 9 = 1 ∨ x % 9 = 2 ∨ x % 9 = 4 ∨ x % 9 = 5 ∨ x % 9 = 7 ∨ x % 9 = 8 := by omega
        rcases this with h | h | h | h | h | h <;> simp [h]
    have hspec := hok (remNat 9 va) mem36
      (remNat 9 vb) (mem_unit vb hvb)
      (remNat 9 vc) (mem_unit vc hvc)
      (remNat 9 vd) (mem_unit vd hvd)
      (remNat 9 u₂) (List.mem_range.mpr (remNat_lt (by decide) u₂))
      (remNat 9 u₃) (List.mem_range.mpr (remNat_lt (by decide) u₃))
    rw [show 2 * 9 = 18 from rfl] at hs4
    rw [hs4] at hspec
    simp only [hm2, hm3, beq_self_eq_true, Bool.and_self, Bool.not_true] at hspec
    exact Bool.false_ne_true hspec
  have h9_of_perm : ∀ va vb vc vd : ℤ,
      va * vb * vc * vd = v₁ * v₂ * v₃ * v₄ →
      va + vb + vc + vd = u₂ + u₃ + u₄ →
      va * vb + va * vc + va * vd + vb * vc + vb * vd + vc * vd =
        u₂ * u₃ + u₂ * u₄ + u₃ * u₄ →
      va * vb * vc + va * vb * vd + va * vc * vd + vb * vc * vd = u₂ * u₃ * u₄ →
      va % 3 = 0 → (9 : ℤ) ∣ v₁ * v₂ * v₃ * v₄ := by
    intro va vb vc vd hp hs1 hs2 hs3 hva3
    by_cases hva9 : va % 9 = 0
    · obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero hva9
      exact ⟨k * vb * vc * vd, by rw [← hp, hk]; ring⟩
    · by_cases hvb3 : vb % 3 = 0
      · obtain ⟨k1, hk1⟩ := Int.dvd_of_emod_eq_zero hva3
        obtain ⟨k2, hk2⟩ := Int.dvd_of_emod_eq_zero hvb3
        exact ⟨k1 * k2 * vc * vd, by rw [← hp, hk1, hk2]; ring⟩
      · by_cases hvc3 : vc % 3 = 0
        · obtain ⟨k1, hk1⟩ := Int.dvd_of_emod_eq_zero hva3
          obtain ⟨k2, hk2⟩ := Int.dvd_of_emod_eq_zero hvc3
          exact ⟨k1 * vb * k2 * vd, by rw [← hp, hk1, hk2]; ring⟩
        · by_cases hvd3 : vd % 3 = 0
          · obtain ⟨k1, hk1⟩ := Int.dvd_of_emod_eq_zero hva3
            obtain ⟨k2, hk2⟩ := Int.dvd_of_emod_eq_zero hvd3
            exact ⟨k1 * vb * vc * k2, by rw [← hp, hk1, hk2]; ring⟩
          · exact False.elim (h_no_single va vb vc vd hs1 hs2 hs3 hva3 hva9 hvb3 hvc3 hvd3)
  have h9 : (9 : ℤ) ∣ v₁ * v₂ * v₃ * v₄ := by
    rcases h3_exists with h1 | h2 | h3 | h4_
    · exact h9_of_perm v₁ v₂ v₃ v₄ rfl he1 he2 he3 h1
    · exact h9_of_perm v₂ v₁ v₃ v₄ (by ring) (by linarith only [he1])
        (by linarith only [he2]) (by linarith only [he3]) h2
    · exact h9_of_perm v₃ v₁ v₂ v₄ (by ring) (by linarith only [he1])
        (by linarith only [he2]) (by linarith only [he3]) h3
    · exact h9_of_perm v₄ v₁ v₂ v₃ (by ring) (by linarith only [he1])
        (by linarith only [he2]) (by linarith only [he3]) h4_
  obtain ⟨a, ha⟩ := h4
  obtain ⟨b, hb⟩ := h9
  exact ⟨a - 2 * b, by linarith only [ha, hb]⟩

/-! ## Main Theorem 4: Sharp threshold `h ≥ 5760` and OEIS `A022012` classification -/

private theorem phi_sigma_4_primes_of_prod {m a b c d : ℕ}
    (hm : IsProdOf4Primes m a b c d) :
    Nat.totient m = (a - 1) * (b - 1) * (c - 1) * (d - 1) ∧
      divisorSum m = (a + 1) * (b + 1) * (c + 1) * (d + 1) := by
  rcases hm with ⟨ha, hb, hc, hd, hab, hbc, hcd, hm_eq⟩
  have cop_lt : ∀ x y : ℕ, Nat.Prime x → Nat.Prime y → x < y → Nat.Coprime x y := by
    intro x y hx hy hlt
    exact (hx.coprime_iff_not_dvd).mpr (fun h => by
      rcases hy.eq_one_or_self_of_dvd x h with h1 | h2
      · exact hx.ne_one h1
      · omega)
  have hab' : Nat.Coprime a b := cop_lt a b ha hb hab
  have hac' : Nat.Coprime a c := cop_lt a c ha hc (by omega)
  have had' : Nat.Coprime a d := cop_lt a d ha hd (by omega)
  have hbc' : Nat.Coprime b c := cop_lt b c hb hc hbc
  have hbd' : Nat.Coprime b d := cop_lt b d hb hd (by omega)
  have hcd' : Nat.Coprime c d := cop_lt c d hc hd hcd
  have hc123 : Nat.Coprime (a * b) c := hac'.mul_left hbc'
  have hc1234 : Nat.Coprime (a * b * c) d := (had'.mul_left hbd').mul_left hcd'
  rw [hm_eq]
  refine ⟨?_, ?_⟩
  · rw [Nat.totient_mul hc1234, Nat.totient_mul hc123, Nat.totient_mul hab',
        Nat.totient_prime ha, Nat.totient_prime hb, Nat.totient_prime hc, Nat.totient_prime hd]
  · rw [divisorSum_mul_of_coprime hc1234, divisorSum_mul_of_coprime hc123,
        divisorSum_mul_of_coprime hab',
        divisorSum_prime ha, divisorSum_prime hb, divisorSum_prime hc, divisorSum_prime hd]

private def checkSmallPte : Bool :=
  (List.range 3).all fun v₁ =>
  (List.range 6).all fun v₂ =>
  (List.range 13).all fun v₃ =>
  (List.range 37).all fun v₄ =>
    if 1 ≤ v₁ && v₁ < v₂ && v₂ + 3 ≤ v₃ && v₃ < v₄ &&
       v₁ * v₂ * v₃ * v₄ ≤ 360 && (v₁ * v₂ * v₃ * v₄) % 36 == 0 then
      (List.range 13).all fun u₂ =>
      (List.range 13).all fun u₃ =>
        if v₂ < u₂ && u₂ < u₃ && u₃ < v₃ && u₂ + u₃ < v₁ + v₂ + v₃ + v₄ then
          let u₄ := v₁ + v₂ + v₃ + v₄ - u₂ - u₃
          if v₄ < u₄ &&
             v₁ * v₂ + v₁ * v₃ + v₁ * v₄ + v₂ * v₃ + v₂ * v₄ + v₃ * v₄ ==
               u₂ * u₃ + u₂ * u₄ + u₃ * u₄ &&
             v₁ * v₂ * v₃ + v₁ * v₂ * v₄ + v₁ * v₃ * v₄ + v₂ * v₃ * v₄ ==
               u₂ * u₃ * u₄ then
            (v₁ == 1 && v₂ == 2 && v₃ == 9 && v₄ == 10 && u₂ == 4 && u₃ == 7 && u₄ == 11) ||
            (v₁ == 1 && v₂ == 3 && v₃ == 10 && v₄ == 12 && u₂ == 6 && u₃ == 7 && u₄ == 13)
          else true
        else true
    else true

private theorem checkSmallPte_ok : checkSmallPte = true := by decide +kernel

set_option maxHeartbeats 800000 in
theorem ideal_pte_4_prime_sharp_threshold {n h p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : ℕ}
    (hp : IsProdOf4Primes n p₁ p₂ p₃ p₄)
    (hq : IsProdOf4Primes (n + h) q₁ q₂ q₃ q₄)
    (hh : 1 ≤ h) (hj : SimultaneousJump n h)
    (hpte : p₁ + p₂ + p₃ + p₄ = q₁ + q₂ + q₃ + q₄) :
    576 ∣ h ∧ 5760 ≤ h ∧
      (h = 5760 ↔
        q₁ = p₁ + 2 ∧ q₂ = p₁ + 6 ∧ p₂ = p₁ + 12 ∧ p₃ = p₁ + 14 ∧
        q₃ = p₁ + 20 ∧ q₄ = p₁ + 24 ∧ p₄ = p₁ + 26) := by
  have h32 : 32 ∣ h := shift_divisible_by_32_of_4_primes hp hq hh hj
  have hh_even : 2 ∣ h := dvd_trans (by decide : 2 ∣ 32) h32
  have hp_ps := phi_sigma_4_primes_of_prod hp
  have hq_ps := phi_sigma_4_primes_of_prod hq
  rcases hp with ⟨hp1, hp2, hp3, hp4, hp12, hp23, hp34, hn_eq⟩
  rcases hq with ⟨hq1, hq2, hq3, hq4, hq12, hq23, hq34, hnh_eq⟩
  have prime_eq_two_of_two_dvd : ∀ {x : ℕ}, Nat.Prime x → 2 ∣ x → x = 2 := by
    intro x hx h2
    rcases (Nat.dvd_prime hx).mp h2 with h1 | h_eq
    · cases h1
    · exact h_eq.symm
  have two_dvd_four_prod : ∀ {a b c d : ℕ},
      Nat.Prime a → Nat.Prime b → Nat.Prime c → Nat.Prime d →
      a < b → b < c → c < d → 2 ∣ a * b * c * d → a = 2 := by
    intro a b c d ha hb hc hd hab hbc hcd h2
    rcases (Nat.Prime.dvd_mul Nat.prime_two).mp h2 with h123 | hd2
    · rcases (Nat.Prime.dvd_mul Nat.prime_two).mp h123 with h12 | hc2
      · rcases (Nat.Prime.dvd_mul Nat.prime_two).mp h12 with ha2 | hb2
        · exact prime_eq_two_of_two_dvd ha ha2
        · have := prime_eq_two_of_two_dvd hb hb2; have := ha.two_le; omega
      · have := prime_eq_two_of_two_dvd hc hc2; have := ha.two_le; omega
    · have := prime_eq_two_of_two_dvd hd hd2; have := ha.two_le; omega
  have hp1_ne2 : p₁ ≠ 2 := by
    intro hp1_2
    have hq1_2 : q₁ = 2 := by
      have h2n : 2 ∣ n := by rw [hn_eq, hp1_2]; exact ⟨p₂ * p₃ * p₄, by ring⟩
      have h2nh : 2 ∣ q₁ * q₂ * q₃ * q₄ := by
        rw [← hnh_eq]; exact dvd_add h2n hh_even
      exact two_dvd_four_prod hq1 hq2 hq3 hq4 hq12 hq23 hq34 h2nh
    have hp' : IsProdOf4Primes n 2 p₂ p₃ p₄ :=
      ⟨Nat.prime_two, hp2, hp3, hp4, by omega, hp23, hp34, by rw [← hp1_2, hn_eq]⟩
    have hq' : IsProdOf4Primes (n + h) 2 q₂ q₃ q₄ :=
      ⟨Nat.prime_two, hq2, hq3, hq4, by omega, hq23, hq34, by rw [← hq1_2, hnh_eq]⟩
    obtain ⟨_, _, _, _, _, _, hcubic⟩ := even_4_prime_cubic_shift_and_interlacing hp' hq' hh hj
    have hsum : (p₂ : ℤ) + p₃ + p₄ = q₂ + q₃ + q₄ := by omega
    have h0 := hcubic 0
    have h1 := hcubic 1
    have hm1 := hcubic (-1)
    have hexp : (6 * (((1 : ℤ) - q₂) * (1 - q₃) * (1 - q₄) - (1 - p₂) * (1 - p₃) * (1 - p₄))) +
        (6 * (((-1 : ℤ) - q₂) * (-1 - q₃) * (-1 - q₄) - (-1 - p₂) * (-1 - p₃) * (-1 - p₄))) -
        2 * (6 * (((0 : ℤ) - q₂) * (0 - q₃) * (0 - q₄) - (0 - p₂) * (0 - p₃) * (0 - p₄))) =
        12 * (((p₂ : ℤ) + p₃ + p₄) - (q₂ + q₃ + q₄)) := by ring
    have hrhs : (-(h : ℤ) * ((1 : ℤ) ^ 2 + 2 * 1 + 3)) +
        (-(h : ℤ) * ((-1 : ℤ) ^ 2 + 2 * (-1) + 3)) -
        2 * (-(h : ℤ) * ((0 : ℤ) ^ 2 + 2 * 0 + 3)) = -2 * (h : ℤ) := by ring
    have hh0 : -2 * (h : ℤ) = 0 := by linarith only [h0, h1, hm1, hexp, hrhs, hsum]
    have hhZ : (0 : ℤ) < h := by exact_mod_cast hh
    linarith only [hh0, hhZ]
  have hq1_ne2 : q₁ ≠ 2 := by
    intro hq1_2
    have h2nh : 2 ∣ n + h := by rw [hnh_eq, hq1_2]; exact ⟨q₂ * q₃ * q₄, by ring⟩
    have h2n : 2 ∣ p₁ * p₂ * p₃ * p₄ := by
      rw [← hn_eq]
      rcases h2nh with ⟨a, ha⟩; rcases hh_even with ⟨b, hb⟩
      exact ⟨a - b, by omega⟩
    exact hp1_ne2 (two_dvd_four_prod hp1 hp2 hp3 hp4 hp12 hp23 hp34 h2n)
  -- All 8 primes are odd
  have odd_of_gt2 : ∀ {x : ℕ}, Nat.Prime x → 2 < x → x % 2 = 1 := by
    intro x hx hgt
    rcases Nat.even_or_odd x with ⟨k, hk⟩ | ⟨k, hk⟩
    · exfalso; have := (hx.even_iff).mp ⟨k, hk⟩; omega
    · omega
  have hp1_ge3 : 2 < p₁ := by have := hp1.two_le; omega
  have hq1_ge3 : 2 < q₁ := by have := hq1.two_le; omega
  have hp1_odd : p₁ % 2 = 1 := odd_of_gt2 hp1 hp1_ge3
  have hp2_odd : p₂ % 2 = 1 := odd_of_gt2 hp2 (by omega)
  have hp3_odd : p₃ % 2 = 1 := odd_of_gt2 hp3 (by omega)
  have hp4_odd : p₄ % 2 = 1 := odd_of_gt2 hp4 (by omega)
  have hq1_odd : q₁ % 2 = 1 := odd_of_gt2 hq1 hq1_ge3
  have hq2_odd : q₂ % 2 = 1 := odd_of_gt2 hq2 (by omega)
  have hq3_odd : q₃ % 2 = 1 := odd_of_gt2 hq3 (by omega)
  have hq4_odd : q₄ % 2 = 1 := odd_of_gt2 hq4 (by omega)
  -- Establish quartic shift identity Q(X) = P(X) + h
  have hphi_Z : ((q₁ : ℤ) - 1) * (q₂ - 1) * (q₃ - 1) * (q₄ - 1) -
      ((p₁ : ℤ) - 1) * (p₂ - 1) * (p₃ - 1) * (p₄ - 1) = (h : ℤ) := by
    have h1 := hp1.one_le; have h2 := hp2.one_le; have h3 := hp3.one_le; have h4 := hp4.one_le
    have g1 := hq1.one_le; have g2 := hq2.one_le; have g3 := hq3.one_le; have g4 := hq4.one_le
    have hp_e : (Nat.totient n : ℤ) = ((p₁ : ℤ) - 1) * (p₂ - 1) * (p₃ - 1) * (p₄ - 1) := by
      rw [hp_ps.1]; zify [h1, h2, h3, h4]
    have hq_e : (Nat.totient (n + h) : ℤ) = ((q₁ : ℤ) - 1) * (q₂ - 1) * (q₃ - 1) * (q₄ - 1) := by
      rw [hq_ps.1]; zify [g1, g2, g3, g4]
    have hj1 : (Nat.totient (n + h) : ℤ) = (Nat.totient n : ℤ) + h := by exact_mod_cast hj.1
    linarith only [hp_e, hq_e, hj1]
  have hsig_Z : ((q₁ : ℤ) + 1) * (q₂ + 1) * (q₃ + 1) * (q₄ + 1) -
      ((p₁ : ℤ) + 1) * (p₂ + 1) * (p₃ + 1) * (p₄ + 1) = (h : ℤ) := by
    have hp_e : (divisorSum n : ℤ) = ((p₁ : ℤ) + 1) * (p₂ + 1) * (p₃ + 1) * (p₄ + 1) := by
      rw [hp_ps.2]; push_cast; rfl
    have hq_e : (divisorSum (n + h) : ℤ) = ((q₁ : ℤ) + 1) * (q₂ + 1) * (q₃ + 1) * (q₄ + 1) := by
      rw [hq_ps.2]; push_cast; rfl
    have hj2 : (divisorSum (n + h) : ℤ) = (divisorSum n : ℤ) + h := by exact_mod_cast hj.2
    linarith only [hp_e, hq_e, hj2]
  have hprod_Z : (q₁ : ℤ) * q₂ * q₃ * q₄ - (p₁ : ℤ) * p₂ * p₃ * p₄ = (h : ℤ) := by
    have hnhZ : (q₁ : ℤ) * q₂ * q₃ * q₄ = (n : ℤ) + h := by exact_mod_cast hnh_eq.symm
    have hnZ : (p₁ : ℤ) * p₂ * p₃ * p₄ = (n : ℤ) := by exact_mod_cast hn_eq.symm
    linarith only [hnhZ, hnZ]
  have he1_Z : (q₁ : ℤ) + q₂ + q₃ + q₄ = p₁ + p₂ + p₃ + p₄ := by exact_mod_cast hpte.symm
  have he2_Z : (q₁ : ℤ) * q₂ + q₁ * q₃ + q₁ * q₄ + q₂ * q₃ + q₂ * q₄ + q₃ * q₄ =
      p₁ * p₂ + p₁ * p₃ + p₁ * p₄ + p₂ * p₃ + p₂ * p₄ + p₃ * p₄ := by
    have hsum_id : (((q₁ : ℤ) + 1) * (q₂ + 1) * (q₃ + 1) * (q₄ + 1) -
        ((p₁ : ℤ) + 1) * (p₂ + 1) * (p₃ + 1) * (p₄ + 1)) +
        (((q₁ : ℤ) - 1) * (q₂ - 1) * (q₃ - 1) * (q₄ - 1) -
        ((p₁ : ℤ) - 1) * (p₂ - 1) * (p₃ - 1) * (p₄ - 1)) =
        2 * ((q₁ : ℤ) * q₂ * q₃ * q₄ - (p₁ : ℤ) * p₂ * p₃ * p₄) +
        2 * (((q₁ : ℤ) * q₂ + q₁ * q₃ + q₁ * q₄ + q₂ * q₃ + q₂ * q₄ + q₃ * q₄) -
             ((p₁ : ℤ) * p₂ + p₁ * p₃ + p₁ * p₄ + p₂ * p₃ + p₂ * p₄ + p₃ * p₄)) := by ring
    linarith only [hsig_Z, hphi_Z, hprod_Z, hsum_id]
  have he3_Z : (q₁ : ℤ) * q₂ * q₃ + q₁ * q₂ * q₄ + q₁ * q₃ * q₄ + q₂ * q₃ * q₄ =
      p₁ * p₂ * p₃ + p₁ * p₂ * p₄ + p₁ * p₃ * p₄ + p₂ * p₃ * p₄ := by
    have hdiff_id : (((q₁ : ℤ) + 1) * (q₂ + 1) * (q₃ + 1) * (q₄ + 1) -
        ((p₁ : ℤ) + 1) * (p₂ + 1) * (p₃ + 1) * (p₄ + 1)) -
        (((q₁ : ℤ) - 1) * (q₂ - 1) * (q₃ - 1) * (q₄ - 1) -
        ((p₁ : ℤ) - 1) * (p₂ - 1) * (p₃ - 1) * (p₄ - 1)) =
        2 * (((q₁ : ℤ) * q₂ * q₃ + q₁ * q₂ * q₄ + q₁ * q₃ * q₄ + q₂ * q₃ * q₄) -
             ((p₁ : ℤ) * p₂ * p₃ + p₁ * p₂ * p₄ + p₁ * p₃ * p₄ + p₂ * p₃ * p₄)) +
        2 * (((q₁ : ℤ) + q₂ + q₃ + q₄) - ((p₁ : ℤ) + p₂ + p₃ + p₄)) := by ring
    linarith only [hsig_Z, hphi_Z, he1_Z, hdiff_id]
  have hshift : ∀ X : ℤ,
      (X - q₁) * (X - q₂) * (X - q₃) * (X - q₄) =
        (X - p₁) * (X - p₂) * (X - p₃) * (X - p₄) + (h : ℤ) := by
    intro X
    have hexp : ((X - q₁) * (X - q₂) * (X - q₃) * (X - q₄)) -
        ((X - p₁) * (X - p₂) * (X - p₃) * (X - p₄)) =
        -(((q₁ : ℤ) + q₂ + q₃ + q₄) - ((p₁ : ℤ) + p₂ + p₃ + p₄)) * X ^ 3 +
        (((q₁ : ℤ) * q₂ + q₁ * q₃ + q₁ * q₄ + q₂ * q₃ + q₂ * q₄ + q₃ * q₄) -
         ((p₁ : ℤ) * p₂ + p₁ * p₃ + p₁ * p₄ + p₂ * p₃ + p₂ * p₄ + p₃ * p₄)) * X ^ 2 -
        (((q₁ : ℤ) * q₂ * q₃ + q₁ * q₂ * q₄ + q₁ * q₃ * q₄ + q₂ * q₃ * q₄) -
         ((p₁ : ℤ) * p₂ * p₃ + p₁ * p₂ * p₄ + p₁ * p₃ * p₄ + p₂ * p₃ * p₄)) * X +
        ((q₁ : ℤ) * q₂ * q₃ * q₄ - (p₁ : ℤ) * p₂ * p₃ * p₄) := by ring
    rw [he1_Z, he2_Z, he3_Z, hprod_Z] at hexp
    linarith only [hexp]
  obtain ⟨hp1_q1, hq12', hq2_p2, hp23', hp3_q3, hq34', hq4_p4⟩ :=
    quartic_shift_interlacing
      (by exact_mod_cast hp12) (by exact_mod_cast hp23) (by exact_mod_cast hp34)
      (by exact_mod_cast hq12) (by exact_mod_cast hq23) (by exact_mod_cast hq34)
      (by exact_mod_cast hh) hshift
  -- Half-offsets
  set u₂ : ℤ := ((p₂ : ℤ) - p₁) / 2
  set u₃ : ℤ := ((p₃ : ℤ) - p₁) / 2
  set u₄ : ℤ := ((p₄ : ℤ) - p₁) / 2
  set v₁ : ℤ := ((q₁ : ℤ) - p₁) / 2
  set v₂ : ℤ := ((q₂ : ℤ) - p₁) / 2
  set v₃ : ℤ := ((q₃ : ℤ) - p₁) / 2
  set v₄ : ℤ := ((q₄ : ℤ) - p₁) / 2
  have even_diff_of_odd : ∀ {x y : ℕ}, x % 2 = 1 → y % 2 = 1 →
      2 * (((x : ℤ) - y) / 2) = (x : ℤ) - y := by
    clear * -; intro x y hx hy; omega
  have hu2 : 2 * u₂ = (p₂ : ℤ) - p₁ := even_diff_of_odd hp2_odd hp1_odd
  have hu3 : 2 * u₃ = (p₃ : ℤ) - p₁ := even_diff_of_odd hp3_odd hp1_odd
  have hu4 : 2 * u₄ = (p₄ : ℤ) - p₁ := even_diff_of_odd hp4_odd hp1_odd
  have hv1 : 2 * v₁ = (q₁ : ℤ) - p₁ := even_diff_of_odd hq1_odd hp1_odd
  have hv2 : 2 * v₂ = (q₂ : ℤ) - p₁ := even_diff_of_odd hq2_odd hp1_odd
  have hv3 : 2 * v₃ = (q₃ : ℤ) - p₁ := even_diff_of_odd hq3_odd hp1_odd
  have hv4 : 2 * v₄ = (q₄ : ℤ) - p₁ := even_diff_of_odd hq4_odd hp1_odd
  have hhalf_shift : ∀ Y : ℤ,
      16 * ((Y - v₁) * (Y - v₂) * (Y - v₃) * (Y - v₄)) =
        16 * (Y * (Y - u₂) * (Y - u₃) * (Y - u₄)) + (h : ℤ) := by
    intro Y
    have hs := hshift (p₁ + 2 * Y)
    have hL : ((p₁ : ℤ) + 2 * Y - q₁) * (p₁ + 2 * Y - q₂) * (p₁ + 2 * Y - q₃) * (p₁ + 2 * Y - q₄) =
        16 * ((Y - v₁) * (Y - v₂) * (Y - v₃) * (Y - v₄)) := by
      rw [show (p₁ : ℤ) + 2 * Y - q₁ = 2 * (Y - v₁) by linarith only [hv1],
          show (p₁ : ℤ) + 2 * Y - q₂ = 2 * (Y - v₂) by linarith only [hv2],
          show (p₁ : ℤ) + 2 * Y - q₃ = 2 * (Y - v₃) by linarith only [hv3],
          show (p₁ : ℤ) + 2 * Y - q₄ = 2 * (Y - v₄) by linarith only [hv4]]
      ring
    have hR : ((p₁ : ℤ) + 2 * Y - p₁) * (p₁ + 2 * Y - p₂) * (p₁ + 2 * Y - p₃) * (p₁ + 2 * Y - p₄) =
        16 * (Y * (Y - u₂) * (Y - u₃) * (Y - u₄)) := by
      rw [show ((p₁ : ℤ) + 2 * Y - p₁) = 2 * Y by ring,
          show ((p₁ : ℤ) + 2 * Y - p₂) = 2 * (Y - u₂) by linarith only [hu2],
          show ((p₁ : ℤ) + 2 * Y - p₃) = 2 * (Y - u₃) by linarith only [hu3],
          show ((p₁ : ℤ) + 2 * Y - p₄) = 2 * (Y - u₄) by linarith only [hu4]]
      ring
    linarith only [hs, hL, hR]
  have hh_eq_16 : (h : ℤ) = 16 * (v₁ * v₂ * v₃ * v₄) := by
    have h0 := hhalf_shift 0
    simp only [zero_sub, mul_zero, zero_mul, neg_mul, mul_neg, neg_neg] at h0
    linarith only [h0]
  set dE1 : ℤ := (v₁ + v₂ + v₃ + v₄) - (u₂ + u₃ + u₄)
  set dE2 : ℤ := (v₁ * v₂ + v₁ * v₃ + v₁ * v₄ + v₂ * v₃ + v₂ * v₄ + v₃ * v₄) -
      (u₂ * u₃ + u₂ * u₄ + u₃ * u₄)
  set dE3 : ℤ := (v₁ * v₂ * v₃ + v₁ * v₂ * v₄ + v₁ * v₃ * v₄ + v₂ * v₃ * v₄) -
      (u₂ * u₃ * u₄)
  have hhalf_poly : ∀ Y : ℤ, -16 * dE1 * Y ^ 3 + 16 * dE2 * Y ^ 2 - 16 * dE3 * Y = 0 := by
    intro Y
    have hs := hhalf_shift Y
    have hexp : 16 * ((Y - v₁) * (Y - v₂) * (Y - v₃) * (Y - v₄)) -
        16 * (Y * (Y - u₂) * (Y - u₃) * (Y - u₄)) - 16 * (v₁ * v₂ * v₃ * v₄) =
        -16 * dE1 * Y ^ 3 + 16 * dE2 * Y ^ 2 - 16 * dE3 * Y := by
      dsimp [dE1, dE2, dE3]; ring
    linarith only [hs, hh_eq_16, hexp]
  have hp_1 := hhalf_poly 1
  have hp_m1 := hhalf_poly (-1)
  have hp_2 := hhalf_poly 2
  have h_e1 : v₁ + v₂ + v₃ + v₄ = u₂ + u₃ + u₄ := by
    have : dE1 = 0 := by linarith only [hp_1, hp_m1, hp_2]
    dsimp [dE1] at this; linarith only [this]
  have h_e2 : v₁ * v₂ + v₁ * v₃ + v₁ * v₄ + v₂ * v₃ + v₂ * v₄ + v₃ * v₄ =
      u₂ * u₃ + u₂ * u₄ + u₃ * u₄ := by
    have : dE2 = 0 := by linarith only [hp_1, hp_m1, hp_2]
    dsimp [dE2] at this; linarith only [this]
  have h_e3 : v₁ * v₂ * v₃ + v₁ * v₂ * v₄ + v₁ * v₃ * v₄ + v₂ * v₃ * v₄ = u₂ * u₃ * u₄ := by
    have : dE3 = 0 := by linarith only [hp_1, hp_m1, hp_2]
    dsimp [dE3] at this; linarith only [this]
  have h36 : (36 : ℤ) ∣ v₁ * v₂ * v₃ * v₄ := pte_half_offsets_dvd_36 h_e1 h_e2 h_e3
  have h576 : 576 ∣ h := by
    obtain ⟨k, hk⟩ := h36
    have hz : (576 : ℤ) ∣ (h : ℤ) := ⟨k, by linarith only [hh_eq_16, hk]⟩
    exact Int.ofNat_dvd.mp hz
  -- Strict ordering of half-offsets
  have hord1 : 1 ≤ v₁ := by linarith only [hp1_q1, hv1]
  have hord2 : v₁ < v₂ := by linarith only [hq12', hv1, hv2]
  have hord3 : v₂ < u₂ := by linarith only [hq2_p2, hv2, hu2]
  have hord4 : u₂ < u₃ := by linarith only [hp23', hu2, hu3]
  have hord5 : u₃ < v₃ := by linarith only [hp3_q3, hu3, hv3]
  have hord6 : v₃ < v₄ := by linarith only [hq34', hv3, hv4]
  have hord7 : v₄ < u₄ := by linarith only [hq4_p4, hv4, hu4]
  -- Prove 5760 ≤ h and characterize h = 5760
  have h_le_case : h ≤ 5760 →
      v₁ = 1 ∧ v₂ = 3 ∧ v₃ = 10 ∧ v₄ = 12 ∧ u₂ = 6 ∧ u₃ = 7 ∧ u₄ = 13 := by
    intro hle
    have hleZ : (h : ℤ) ≤ 5760 := by exact_mod_cast hle
    have hprod_le : v₁ * v₂ * v₃ * v₄ ≤ 360 := by linarith only [hh_eq_16, hleZ]
    have hv1_le : v₁ ≤ 2 := by
      by_contra hc
      have h1 : 3 ≤ v₁ := by linarith only [hc]
      have h2 : 4 ≤ v₂ := by linarith only [h1, hord2]
      have h3 : 7 ≤ v₃ := by linarith only [h2, hord3, hord4, hord5]
      have h4 : 8 ≤ v₄ := by linarith only [h3, hord6]
      have h12 : 12 ≤ v₁ * v₂ := by nlinarith only [h1, h2]
      have h34 : 56 ≤ v₃ * v₄ := by nlinarith only [h3, h4]
      have h1234 : (v₁ * v₂) * (v₃ * v₄) = v₁ * v₂ * v₃ * v₄ := by ring
      nlinarith only [h12, h34, h1234, hprod_le]
    have hv2_le : v₂ ≤ 5 := by
      by_contra hc
      have h2 : 6 ≤ v₂ := by linarith only [hc]
      have h3 : 9 ≤ v₃ := by linarith only [h2, hord3, hord4, hord5]
      have h4 : 10 ≤ v₄ := by linarith only [h3, hord6]
      have h12 : 6 ≤ v₁ * v₂ := by nlinarith only [hord1, h2]
      have h34 : 90 ≤ v₃ * v₄ := by nlinarith only [h3, h4]
      have h1234 : (v₁ * v₂) * (v₃ * v₄) = v₁ * v₂ * v₃ * v₄ := by ring
      nlinarith only [h12, h34, h1234, hprod_le]
    have hv3_le : v₃ ≤ 12 := by
      by_contra hc
      have h3 : 13 ≤ v₃ := by linarith only [hc]
      have h4 : 14 ≤ v₄ := by linarith only [h3, hord6]
      have h2 : 2 ≤ v₂ := by linarith only [hord1, hord2]
      have h12 : 2 ≤ v₁ * v₂ := by nlinarith only [hord1, h2]
      have h34 : 182 ≤ v₃ * v₄ := by nlinarith only [h3, h4]
      have h1234 : (v₁ * v₂) * (v₃ * v₄) = v₁ * v₂ * v₃ * v₄ := by ring
      nlinarith only [h12, h34, h1234, hprod_le]
    have hv4_le : v₄ ≤ 36 := by
      have h2 : 2 ≤ v₂ := by linarith only [hord1, hord2]
      have h3 : 5 ≤ v₃ := by linarith only [h2, hord3, hord4, hord5]
      have h4 : 0 ≤ v₄ := by linarith only [h3, hord6]
      have h12 : 2 ≤ v₁ * v₂ := by nlinarith only [hord1, h2]
      have h123 : 10 ≤ v₁ * v₂ * v₃ := by nlinarith only [h12, h3]
      nlinarith only [h123, h4, hprod_le]
    have hu2_le : u₂ ≤ 12 := by linarith only [hord4, hord5, hv3_le]
    have hu3_le : u₃ ≤ 12 := by linarith only [hord5, hv3_le]
    have toNat_cast_pos : ∀ {x : ℤ}, 0 ≤ x → (x.toNat : ℤ) = x := fun hx => Int.toNat_of_nonneg hx
    have cv1 : (v₁.toNat : ℤ) = v₁ := toNat_cast_pos (by linarith only [hord1])
    have cv2 : (v₂.toNat : ℤ) = v₂ := toNat_cast_pos (by linarith only [hord1, hord2])
    have cv3 : (v₃.toNat : ℤ) = v₃ := toNat_cast_pos (by linarith only [hord1, hord2, hord3, hord4, hord5])
    have cv4 : (v₄.toNat : ℤ) = v₄ := toNat_cast_pos (by linarith only [hord1, hord2, hord3, hord4, hord5, hord6])
    have cu2 : (u₂.toNat : ℤ) = u₂ := toNat_cast_pos (by linarith only [hord1, hord2, hord3])
    have cu3 : (u₃.toNat : ℤ) = u₃ := toNat_cast_pos (by linarith only [hord1, hord2, hord3, hord4])
    have cu4 : (u₄.toNat : ℤ) = u₄ := toNat_cast_pos (by linarith only [hord1, hord2, hord3, hord4, hord5, hord6, hord7])
    have mem_range_of_le : ∀ {x : ℤ} {B : ℕ}, (x.toNat : ℤ) = x → x ≤ B → x.toNat ∈ List.range (B + 1) := by
      clear * -; intro x B hcx hle; rw [List.mem_range]; omega
    have hok := checkSmallPte_ok
    simp only [checkSmallPte, List.all_eq_true] at hok
    have hspec := hok v₁.toNat (mem_range_of_le cv1 (show v₁ ≤ (2 : ℕ) from hv1_le))
      v₂.toNat (mem_range_of_le cv2 (show v₂ ≤ (5 : ℕ) from hv2_le))
      v₃.toNat (mem_range_of_le cv3 (show v₃ ≤ (12 : ℕ) from hv3_le))
      v₄.toNat (mem_range_of_le cv4 (show v₄ ≤ (36 : ℕ) from hv4_le))
    have hprod_nat_cast : ((v₁.toNat * v₂.toNat * v₃.toNat * v₄.toNat : ℕ) : ℤ) = v₁ * v₂ * v₃ * v₄ := by
      push_cast; rw [cv1, cv2, cv3, cv4]
    have h36n : (v₁.toNat * v₂.toNat * v₃.toNat * v₄.toNat) % 36 = 0 := by
      have hdvdN : 36 ∣ v₁.toNat * v₂.toNat * v₃.toNat * v₄.toNat :=
        Int.ofNat_dvd.mp (by rw [hprod_nat_cast]; exact h36)
      exact Nat.mod_eq_zero_of_dvd hdvdN
    have hprod_leN : v₁.toNat * v₂.toNat * v₃.toNat * v₄.toNat ≤ 360 :=
      Int.ofNat_le.mp (by rw [hprod_nat_cast]; exact hprod_le)
    have hc1_a : 1 ≤ v₁.toNat := Int.ofNat_le.mp (by rw [cv1]; exact hord1)
    have hc1_b : v₁.toNat < v₂.toNat := Int.ofNat_lt.mp (by rw [cv1, cv2]; exact hord2)
    have hc1_c : v₂.toNat + 3 ≤ v₃.toNat :=
      Nat.cast_le (α := ℤ).mp (by push_cast; rw [cv2, cv3]; linarith only [hord3, hord4, hord5])
    have hc1_d : v₃.toNat < v₄.toNat := Int.ofNat_lt.mp (by rw [cv3, cv4]; exact hord6)
    have hc1_bool : (decide (1 ≤ v₁.toNat) && decide (v₁.toNat < v₂.toNat) &&
        decide (v₂.toNat + 3 ≤ v₃.toNat) && decide (v₃.toNat < v₄.toNat) &&
        decide (v₁.toNat * v₂.toNat * v₃.toNat * v₄.toNat ≤ 360) &&
        ((v₁.toNat * v₂.toNat * v₃.toNat * v₄.toNat) % 36 == 0)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      exact ⟨⟨⟨⟨⟨hc1_a, hc1_b⟩, hc1_c⟩, hc1_d⟩, hprod_leN⟩, h36n⟩
    rw [hc1_bool] at hspec
    simp only [↓reduceIte, List.all_eq_true] at hspec
    have hspec2 := hspec u₂.toNat (mem_range_of_le cu2 (show u₂ ≤ (12 : ℕ) from hu2_le))
      u₃.toNat (mem_range_of_le cu3 (show u₃ ≤ (12 : ℕ) from hu3_le))
    have he1N : v₁.toNat + v₂.toNat + v₃.toNat + v₄.toNat = u₂.toNat + u₃.toNat + u₄.toNat :=
      Nat.cast_inj (R := ℤ).mp (by push_cast; rw [cv1, cv2, cv3, cv4, cu2, cu3, cu4]; exact h_e1)
    have hu4_posN : 0 < u₄.toNat :=
      Nat.cast_lt (α := ℤ).mp (by push_cast; rw [cu4]; linarith only [hord1, hord2, hord3, hord4, hord5, hord6, hord7])
    have hc2_bool : (decide (v₂.toNat < u₂.toNat) && decide (u₂.toNat < u₃.toNat) &&
        decide (u₃.toNat < v₃.toNat) &&
        decide (u₂.toNat + u₃.toNat < v₁.toNat + v₂.toNat + v₃.toNat + v₄.toNat)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, by clear * - he1N hu4_posN; omega⟩
      · exact Int.ofNat_lt.mp (by rw [cv2, cu2]; exact hord3)
      · exact Int.ofNat_lt.mp (by rw [cu2, cu3]; exact hord4)
      · exact Int.ofNat_lt.mp (by rw [cu3, cv3]; exact hord5)
    rw [hc2_bool] at hspec2
    simp only [↓reduceIte] at hspec2
    have hu4n : v₁.toNat + v₂.toNat + v₃.toNat + v₄.toNat - u₂.toNat - u₃.toNat = u₄.toNat := by
      clear * - he1N; omega
    rw [hu4n] at hspec2
    have he2N : v₁.toNat * v₂.toNat + v₁.toNat * v₃.toNat + v₁.toNat * v₄.toNat +
        v₂.toNat * v₃.toNat + v₂.toNat * v₄.toNat + v₃.toNat * v₄.toNat =
        u₂.toNat * u₃.toNat + u₂.toNat * u₄.toNat + u₃.toNat * u₄.toNat :=
      Nat.cast_inj (R := ℤ).mp (by push_cast; rw [cv1, cv2, cv3, cv4, cu2, cu3, cu4]; exact h_e2)
    have he3N : v₁.toNat * v₂.toNat * v₃.toNat + v₁.toNat * v₂.toNat * v₄.toNat +
        v₁.toNat * v₃.toNat * v₄.toNat + v₂.toNat * v₃.toNat * v₄.toNat =
        u₂.toNat * u₃.toNat * u₄.toNat :=
      Nat.cast_inj (R := ℤ).mp (by push_cast; rw [cv1, cv2, cv3, cv4, cu2, cu3, cu4]; exact h_e3)
    have hc3_bool : (decide (v₄.toNat < u₄.toNat) &&
        (v₁.toNat * v₂.toNat + v₁.toNat * v₃.toNat + v₁.toNat * v₄.toNat +
          v₂.toNat * v₃.toNat + v₂.toNat * v₄.toNat + v₃.toNat * v₄.toNat ==
          u₂.toNat * u₃.toNat + u₂.toNat * u₄.toNat + u₃.toNat * u₄.toNat) &&
        (v₁.toNat * v₂.toNat * v₃.toNat + v₁.toNat * v₂.toNat * v₄.toNat +
          v₁.toNat * v₃.toNat * v₄.toNat + v₂.toNat * v₃.toNat * v₄.toNat ==
          u₂.toNat * u₃.toNat * u₄.toNat)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      exact ⟨⟨Int.ofNat_lt.mp (by rw [cv4, cu4]; exact hord7), he2N⟩, he3N⟩
    rw [hc3_bool] at hspec2
    simp only [↓reduceIte] at hspec2
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hspec2
    rcases hspec2 with ⟨⟨⟨⟨⟨⟨r1, r2⟩, r3⟩, r4⟩, r5⟩, r6⟩, r7⟩ |
        ⟨⟨⟨⟨⟨⟨r1, r2⟩, r3⟩, r4⟩, r5⟩, r6⟩, r7⟩
    · -- Rule out (1, 2, 9, 10, 4, 7, 11) (h = 2880) via mod 3 primality
      exfalso
      have zv1 : v₁ = 1 := by rw [← cv1, r1]; rfl
      have zv2 : v₂ = 2 := by rw [← cv2, r2]; rfl
      have zu4 : u₄ = 11 := by rw [← cu4, r7]; rfl
      have hq1_eq : q₁ = p₁ + 2 := Nat.cast_inj (R := ℤ).mp (by push_cast; linarith only [hv1, zv1])
      have hq2_eq : q₂ = p₁ + 4 := Nat.cast_inj (R := ℤ).mp (by push_cast; linarith only [hv2, zv2])
      have hp4_eq : p₄ = p₁ + 22 := Nat.cast_inj (R := ℤ).mp (by push_cast; linarith only [hu4, zu4])
      by_cases hp1_3 : p₁ = 3
      · have hp4_25 : p₄ = 25 := by clear * - hp1_3 hp4_eq; omega
        rw [hp4_25] at hp4
        exact (by decide : ¬ Nat.Prime 25) hp4
      · have hp1_mod3 : p₁ % 3 = 1 ∨ p₁ % 3 = 2 := by
          have hp1_nz : p₁ % 3 ≠ 0 := fun h0 => hp1_3 (by
            have hd3 : 3 ∣ p₁ := Nat.dvd_of_mod_eq_zero h0
            rcases (Nat.dvd_prime hp1).mp hd3 with h1 | h_eq
            · cases h1
            · exact h_eq.symm)
          clear * - hp1_nz; omega
        rcases hp1_mod3 with h1 | h2
        · have hd3 : 3 ∣ q₁ := Nat.dvd_of_mod_eq_zero (by clear * - hq1_eq h1; omega)
          rcases (Nat.dvd_prime hq1).mp hd3 with h_1 | h_eq
          · cases h_1
          · clear * - hp1_ge3 hq1_eq h_eq; omega
        · have hd3 : 3 ∣ q₂ := Nat.dvd_of_mod_eq_zero (by clear * - hq2_eq h2; omega)
          rcases (Nat.dvd_prime hq2).mp hd3 with h_1 | h_eq
          · cases h_1
          · clear * - hp1_ge3 hq2_eq h_eq; omega
    · exact ⟨by rw [← cv1, r1]; rfl, by rw [← cv2, r2]; rfl,
             by rw [← cv3, r3]; rfl, by rw [← cv4, r4]; rfl,
             by rw [← cu2, r5]; rfl, by rw [← cu3, r6]; rfl,
             by rw [← cu4, r7]; rfl⟩
  have h5760 : 5760 ≤ h := by
    by_contra hlt
    have hle : h ≤ 5760 := Nat.le_of_lt (Nat.lt_of_not_le hlt)
    obtain ⟨r1, r2, r3, r4, _, _, _⟩ := h_le_case hle
    rw [r1, r2, r3, r4] at hh_eq_16
    have hhZ : (h : ℤ) = 5760 := by linarith only [hh_eq_16]
    have hhN : h = 5760 := Nat.cast_inj (R := ℤ).mp hhZ
    exact hlt (by rw [hhN])
  refine ⟨h576, h5760, ?_⟩
  constructor
  · intro heq
    obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := h_le_case (le_of_eq heq)
    exact ⟨Nat.cast_inj (R := ℤ).mp (by push_cast; linarith only [hv1, r1]),
           Nat.cast_inj (R := ℤ).mp (by push_cast; linarith only [hv2, r2]),
           Nat.cast_inj (R := ℤ).mp (by push_cast; linarith only [hu2, r5]),
           Nat.cast_inj (R := ℤ).mp (by push_cast; linarith only [hu3, r6]),
           Nat.cast_inj (R := ℤ).mp (by push_cast; linarith only [hv3, r3]),
           Nat.cast_inj (R := ℤ).mp (by push_cast; linarith only [hv4, r4]),
           Nat.cast_inj (R := ℤ).mp (by push_cast; linarith only [hu4, r7])⟩
  · rintro ⟨hq1e, hq2e, hp2e, hp3e, hq3e, hq4e, hp4e⟩
    have h5760Z : (q₁ : ℤ) * q₂ * q₃ * q₄ - (p₁ : ℤ) * p₂ * p₃ * p₄ = 5760 := by
      rw [hq1e, hq2e, hp2e, hp3e, hq3e, hq4e, hp4e]
      push_cast; ring
    have hhZ : (h : ℤ) = 5760 := by linarith only [hprod_Z, h5760Z]
    exact Nat.cast_inj (R := ℤ).mp hhZ

end TruthMines.Results.TotientDivisorJumpShifts
