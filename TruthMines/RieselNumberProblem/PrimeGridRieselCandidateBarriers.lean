import TruthMines.RieselNumberProblem.RieselSignedSliceValuationEngine

set_option autoImplicit false

namespace TruthMines.RieselNumberProblem

open TruthMines.SierpinskiSelfridgeCoverings

/-!
# Quantitative Covering-Set Barriers for Open PrimeGrid Riesel Candidates

Unconditional pure-kernel Lean 4 lower bounds on the number of high-order primes
(`P^2 ∣ multOrderTwo r` and `P^3 ∣ multOrderTwo r`) in any hypothetical finite Riesel prime
covering set `S` for the remaining open PrimeGrid Riesel candidates (`k < 509203`):

- `k = 23669` (`e = 72`, `Q = 2^72 - 23669`, `P = 7365083296027`): `> 8.05 × 10^24` (`P^2 ∣ d_r`).
- `k = 31859` (`e = 12`, `Q = 31859 - 2^12 = 27763`, `P = 661`): `≥ 64778` (`P^2 ∣ d_r`).
- `k = 81041` (`e = 26`, `Q = 2^26 - 81041 = 67027823`, `P = 33513911`):
  `≥ 519471653003980` (`P^2 ∣ d_r`), `> 7.29 × 10^21` (`P^3 ∣ d_r`).
- `k = 121889` (`e = 40`, `Q = 2^40 - 121889 = 1099511505887`, `P = 23902424041`):
  `> 2.32 × 10^20` (`P^2 ∣ d_r`), `> 1.49 × 10^30` (`P^3 ∣ d_r`).
- `k = 129007` (`e = 7`, `Q = 129007 - 2^7 = 128879`, `P = 64439`):
  `≥ 1823817017` (`P^2 ∣ d_r`), `≥ 42269329822029` (`P^3 ∣ d_r`).
-/

/-- 96-bit Pratt primality verifier supporting 72-bit signed-slice primes such as
`2^72 - 23669`. -/
def checkPrattWide (n g : ℕ) (ps : List ℕ) : Bool :=
  Nat.ble 3 n &&
  (listProd ps == n - 1) &&
  (powModBin g (n - 1) n 96 == 1) &&
  ps.all (fun p => powModBin g ((n - 1) / p) n 96 != 1)

theorem prime_of_checkPrattWide {n g : ℕ} {ps : List ℕ}
    (hchk : checkPrattWide n g ps = true)
    (hps : ∀ p ∈ ps, Nat.Prime p) : Nat.Prime n := by
  unfold checkPrattWide at hchk
  rcases Bool.and_eq_true_iff.mp hchk with ⟨h123, hall⟩
  rcases Bool.and_eq_true_iff.mp h123 with ⟨h12, hferm⟩
  rcases Bool.and_eq_true_iff.mp h12 with ⟨hn3, hprod⟩
  have hn_gt2 : 3 ≤ n := Nat.le_of_ble_eq_true hn3
  have hpow32 : powModBin g (n - 1) n 32 = 1 := by
    rw [powModBin_eq g 32 (n - 1) n, ← powModBin_eq g 96 (n - 1) n, beq_iff_eq.mp hferm]
  have hmax32 : ∀ q ∈ ps, powModBin g ((n - 1) / q) n 32 ≠ 1 := by
    intro q hq
    rw [powModBin_eq g 32 ((n - 1) / q) n, ← powModBin_eq g 96 ((n - 1) / q) n]
    exact bne_iff_ne.mp ((List.all_eq_true.mp hall) q hq)
  exact prime_of_pratt_witness (by omega) hps (beq_iff_eq.mp hprod) hpow32 hmax32

/-! ### Pratt Primality Certificates -/

private theorem chk_pratt_one_five_one : checkPrattMed 151 6 [2, 3, 5, 5] = true := by decide
private theorem prime_one_five_one : Nat.Prime 151 :=
  prime_of_checkPrattMed chk_pratt_one_five_one

private theorem chk_pratt_one_five_one_one :
    checkPrattStep 1511 11 [2, 5, 151] = true := by decide
private theorem prime_one_five_one_one : Nat.Prime 1511 := by
  refine prime_of_checkPrattStep ?_ chk_pratt_one_five_one_one
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · decide
  · decide
  · exact prime_one_five_one

private theorem chk_pratt_one_eight_one_three_three :
    checkPrattStep 18133 5 [2, 2, 3, 1511] = true := by decide
private theorem prime_one_eight_one_three_three : Nat.Prime 18133 := by
  refine prime_of_checkPrattStep ?_ chk_pratt_one_eight_one_three_three
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · exact prime_one_five_one_one

private theorem chk_pratt_six_one_six_five_two_two_one :
    checkPrattStep 6165221 2 [2, 2, 5, 17, 18133] = true := by decide
private theorem prime_six_one_six_five_two_two_one : Nat.Prime 6165221 := by
  refine prime_of_checkPrattStep ?_ chk_pratt_six_one_six_five_two_two_one
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · exact prime_one_eight_one_three_three

private theorem chk_pratt_one_two_three_three_zero_four_four_three :
    checkPrattStep 12330443 2 [2, 6165221] = true := by decide
private theorem prime_one_two_three_three_zero_four_four_three : Nat.Prime 12330443 := by
  refine prime_of_checkPrattStep ?_ chk_pratt_one_two_three_three_zero_four_four_three
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · decide
  · exact prime_six_one_six_five_two_two_one

private theorem chk_pratt_three_two_zero_five_nine_one_five_one_nine :
    checkPrattStep 320591519 17 [2, 13, 12330443] = true := by decide
private theorem prime_three_two_zero_five_nine_one_five_one_nine : Nat.Prime 320591519 := by
  refine prime_of_checkPrattStep ?_ chk_pratt_three_two_zero_five_nine_one_five_one_nine
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · decide
  · decide
  · exact prime_one_two_three_three_zero_four_four_three

private theorem chk_pratt_one_zero_one_three :
    checkPrattMed 1013 3 [2, 2, 11, 23] = true := by decide
private theorem prime_one_zero_one_three : Nat.Prime 1013 :=
  prime_of_checkPrattMed chk_pratt_one_zero_one_three

private theorem chk_pratt_seven_two_nine_three_seven :
    checkPrattStep 72937 5 [2, 2, 2, 3, 3, 1013] = true := by decide
private theorem prime_seven_two_nine_three_seven : Nat.Prime 72937 := by
  refine prime_of_checkPrattStep ?_ chk_pratt_seven_two_nine_three_seven
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact prime_one_zero_one_three

private theorem chk_pratt_four_six_seven : checkPrattMed 467 2 [2, 233] = true := by decide
private theorem prime_four_six_seven : Nat.Prime 467 :=
  prime_of_checkPrattMed chk_pratt_four_six_seven

private theorem chk_pratt_four_eight_seven : checkPrattMed 487 3 [2, 3, 3, 3, 3, 3] = true := by decide
private theorem prime_four_eight_seven : Nat.Prime 487 :=
  prime_of_checkPrattMed chk_pratt_four_eight_seven

private theorem chk_pratt_four_five_four_eight_five_nine :
    checkPrattStep 454859 2 [2, 467, 487] = true := by decide
private theorem prime_four_five_four_eight_five_nine : Nat.Prime 454859 := by
  refine prime_of_checkPrattStep ?_ chk_pratt_four_five_four_eight_five_nine
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · decide
  · exact prime_four_six_seven
  · exact prime_four_eight_seven

set_option maxRecDepth 4096 in
private theorem chk_pratt_two_three_six_six_nine_order_factor :
    checkPrattStep 7365083296027 2 [2, 3, 37, 72937, 454859] = true := by decide

/-- Prime order factor `P = 7365083296027` for `k = 23669`. -/
theorem prime_two_three_six_six_nine_order_factor : Nat.Prime 7365083296027 := by
  refine prime_of_checkPrattStep ?_ chk_pratt_two_three_six_six_nine_order_factor
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · exact prime_seven_two_nine_three_seven
  · exact prime_four_five_four_eight_five_nine

set_option maxRecDepth 8192 in
private theorem chk_pratt_two_three_six_six_nine_slice :
    checkPrattWide 4722366482869645190027 2 [2, 320591519, 7365083296027] = true := by decide

/-- Signed-slice prime `Q = 2^72 - 23669 = 4722366482869645190027`. -/
theorem prime_two_three_six_six_nine_slice : Nat.Prime (rieselSliceDiff 23669 72) := by
  have heq : rieselSliceDiff 23669 72 = 4722366482869645190027 := by decide
  rw [heq]
  refine prime_of_checkPrattWide chk_pratt_two_three_six_six_nine_slice ?_
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · decide
  · exact prime_three_two_zero_five_nine_one_five_one_nine
  · exact prime_two_three_six_six_nine_order_factor

/-! ### Candidate `k = 23669` (`e = 72`) -/

private theorem chk_ord_two_three_six_six_nine :
    powModBin 2 ((4722366482869645190027 - 1) / 7365083296027) 4722366482869645190027 32 ≠ 1 := by
  decide

private theorem chk_win_two_three_six_six_nine :
    2 * (2 ^ 72) ^ 128 < ((2 * 7365083296027 * 6271828744359) / 3) ^ 109 := by decide

/-- **Quantitative Barrier for `k = 23669`**: any Riesel prime covering set `S` for `k = 23669`
contains at least `8051910836802838693919063` (`> 8.05 × 10^24`) odd primes `r` with
`7365083296027^2 ∣ multOrderTwo r`. -/
theorem card_primes_sq_dvd_multOrderTwo_two_three_six_six_nine_ge {S : Finset ℕ}
    (hcov : IsRieselPrimeCoveringSet 23669 S) :
    8051910836802838693919063 ≤
      (S.filter (fun r => r ≠ 2 ∧ 7365083296027 ^ 2 ∣ multOrderTwo r)).card := by
  have hQ := prime_two_three_six_six_nine_slice
  have hQ_eq : rieselSliceDiff 23669 72 = 4722366482869645190027 := by decide
  have hP := prime_two_three_six_six_nine_order_factor
  have hPQ : 7365083296027 ∣ multOrderTwo (rieselSliceDiff 23669 72) := by
    rw [hQ_eq]
    exact prime_dvd_multOrderTwo_of_pow_div_ne_one (hQ_eq ▸ hQ) (by decide) hP (by decide)
      chk_ord_two_three_six_six_nine
  have hge := card_primes_sq_dvd_multOrderTwo_riesel_ge
    (k := 23669) (e := 72) (P := 7365083296027) (s₁ := 6271828744359)
    (by decide) hcov hQ hP (by decide) hPQ (by decide) (fun T hp hd hc =>
      card_lt_of_riesel_zero_loop_window (k := 23669) (e := 72) (h := 7365083296027)
        (s := 6271828744359) (u := 109) (w := 128) (M := 2 ^ 72)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) chk_win_two_three_six_six_nine hp hd hc)
  simpa using hge

/-! ### Candidate `k = 31859` (`e = 12`) -/

private theorem chk_pratt_six_six_one :
    checkPrattMed 661 2 [2, 2, 3, 5, 11] = true := by decide
private theorem prime_six_six_one : Nat.Prime 661 :=
  prime_of_checkPrattMed chk_pratt_six_six_one

private theorem chk_pratt_three_one_eight_five_nine_slice :
    checkPrattStep 27763 3 [2, 3, 7, 661] = true := by decide

/-- Signed-slice prime `Q = 31859 - 2^12 = 27763`. -/
theorem prime_three_one_eight_five_nine_slice : Nat.Prime (rieselSliceDiff 31859 12) := by
  have heq : rieselSliceDiff 31859 12 = 27763 := by decide
  rw [heq]
  refine prime_of_checkPrattStep ?_ chk_pratt_three_one_eight_five_nine_slice
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · exact prime_six_six_one

private theorem chk_ord_three_one_eight_five_nine :
    powModBin 2 ((27763 - 1) / 661) 27763 32 ≠ 1 := by decide

private theorem chk_win_three_one_eight_five_nine :
    2 * 31859 ^ 224 < ((2 * 661 * 564) / 3) ^ 188 := by decide

/-- **Quantitative Barrier for `k = 31859`**: any Riesel prime covering set `S` for `k = 31859`
contains at least `64778` odd primes `r` with `661^2 ∣ multOrderTwo r`. -/
theorem card_primes_sq_dvd_multOrderTwo_three_one_eight_five_nine_ge {S : Finset ℕ}
    (hcov : IsRieselPrimeCoveringSet 31859 S) :
    64778 ≤ (S.filter (fun r => r ≠ 2 ∧ 661 ^ 2 ∣ multOrderTwo r)).card := by
  have hQ := prime_three_one_eight_five_nine_slice
  have hQ_eq : rieselSliceDiff 31859 12 = 27763 := by decide
  have hP := prime_six_six_one
  have hPQ : 661 ∣ multOrderTwo (rieselSliceDiff 31859 12) := by
    rw [hQ_eq]
    exact prime_dvd_multOrderTwo_of_pow_div_ne_one (hQ_eq ▸ hQ) (by decide) hP (by decide)
      chk_ord_three_one_eight_five_nine
  have hge := card_primes_sq_dvd_multOrderTwo_riesel_ge
    (k := 31859) (e := 12) (P := 661) (s₁ := 564)
    (by decide) hcov hQ hP (by decide) hPQ (by decide) (fun T hp hd hc =>
      card_lt_of_riesel_zero_loop_window (k := 31859) (e := 12) (h := 661)
        (s := 564) (u := 188) (w := 224) (M := 31859)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) chk_win_three_one_eight_five_nine hp hd hc)
  simpa using hge

/-! ### Candidate `k = 81041` (`e = 26`) -/

private theorem chk_pratt_seven_three_four_nine :
    checkPrattMed 7349 2 [2, 2, 11, 167] = true := by decide
private theorem prime_seven_three_four_nine : Nat.Prime 7349 :=
  prime_of_checkPrattMed chk_pratt_seven_three_four_nine

private theorem chk_pratt_one_four_six_nine_nine :
    checkPrattStep 14699 2 [2, 7349] = true := by decide
private theorem prime_one_four_six_nine_nine : Nat.Prime 14699 := by
  refine prime_of_checkPrattStep ?_ chk_pratt_one_four_six_nine_nine
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · decide
  · exact prime_seven_three_four_nine

private theorem chk_pratt_one_seven_six_three_eight_nine :
    checkPrattStep 176389 2 [2, 2, 3, 14699] = true := by decide
private theorem prime_one_seven_six_three_eight_nine : Nat.Prime 176389 := by
  refine prime_of_checkPrattStep ?_ chk_pratt_one_seven_six_three_eight_nine
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · exact prime_one_four_six_nine_nine

private theorem chk_pratt_eight_one_zero_four_one_order_factor :
    checkPrattStep 33513911 7 [2, 5, 19, 176389] = true := by decide

/-- Prime order factor `P = 33513911` for `k = 81041`. -/
theorem prime_eight_one_zero_four_one_order_factor : Nat.Prime 33513911 := by
  refine prime_of_checkPrattStep ?_ chk_pratt_eight_one_zero_four_one_order_factor
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · exact prime_one_seven_six_three_eight_nine

private theorem chk_pratt_eight_one_zero_four_one_slice :
    checkPrattStep 67027823 5 [2, 33513911] = true := by decide

/-- Signed-slice prime `Q = 2^26 - 81041 = 67027823`. -/
theorem prime_eight_one_zero_four_one_slice : Nat.Prime (rieselSliceDiff 81041 26) := by
  have heq : rieselSliceDiff 81041 26 = 67027823 := by decide
  rw [heq]
  refine prime_of_checkPrattStep ?_ chk_pratt_eight_one_zero_four_one_slice
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · decide
  · exact prime_eight_one_zero_four_one_order_factor

private theorem chk_ord_eight_one_zero_four_one :
    powModBin 2 ((67027823 - 1) / 33513911) 67027823 32 ≠ 1 := by decide

private theorem chk_win_eight_one_zero_four_one_sq :
    2 * (2 ^ 26) ^ 160 < ((2 * 33513911 * 18013732) / 3) ^ 86 := by decide

private theorem chk_win_eight_one_zero_four_one_cube :
    2 * (2 ^ 26) ^ 160 < ((2 * 33513911 ^ 2 * 301855224451175) / 3) ^ 43 := by decide

/-- **Second-Order Quantitative Barrier for `k = 81041`**: any Riesel prime covering set `S`
for `k = 81041` contains at least `519471653003980` odd primes `r` with
`33513911^2 ∣ multOrderTwo r`. -/
theorem card_primes_sq_dvd_multOrderTwo_eight_one_zero_four_one_ge {S : Finset ℕ}
    (hcov : IsRieselPrimeCoveringSet 81041 S) :
    519471653003980 ≤
      (S.filter (fun r => r ≠ 2 ∧ 33513911 ^ 2 ∣ multOrderTwo r)).card := by
  have hQ := prime_eight_one_zero_four_one_slice
  have hQ_eq : rieselSliceDiff 81041 26 = 67027823 := by decide
  have hP := prime_eight_one_zero_four_one_order_factor
  have hPQ : 33513911 ∣ multOrderTwo (rieselSliceDiff 81041 26) := by
    rw [hQ_eq]
    exact prime_dvd_multOrderTwo_of_pow_div_ne_one (hQ_eq ▸ hQ) (by decide) hP (by decide)
      chk_ord_eight_one_zero_four_one
  have hge := card_primes_sq_dvd_multOrderTwo_riesel_ge
    (k := 81041) (e := 26) (P := 33513911) (s₁ := 18013732)
    (by decide) hcov hQ hP (by decide) hPQ (by decide) (fun T hp hd hc =>
      card_lt_of_riesel_zero_loop_window (k := 81041) (e := 26) (h := 33513911)
        (s := 18013732) (u := 86) (w := 160) (M := 2 ^ 26)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) chk_win_eight_one_zero_four_one_sq hp hd hc)
  simpa using hge

/-- **Third-Order Quantitative Barrier for `k = 81041`**: any Riesel prime covering set `S`
for `k = 81041` contains at least `7293177618656599084266` (`> 7.29 × 10^21`) odd primes `r`
with `33513911^3 ∣ multOrderTwo r`. -/
theorem card_primes_cube_dvd_multOrderTwo_eight_one_zero_four_one_ge {S : Finset ℕ}
    (hcov : IsRieselPrimeCoveringSet 81041 S) :
    7293177618656599084266 ≤
      (S.filter (fun r => r ≠ 2 ∧ 33513911 ^ 3 ∣ multOrderTwo r)).card := by
  have hQ := prime_eight_one_zero_four_one_slice
  have hQ_eq : rieselSliceDiff 81041 26 = 67027823 := by decide
  have hP := prime_eight_one_zero_four_one_order_factor
  have hPQ : 33513911 ∣ multOrderTwo (rieselSliceDiff 81041 26) := by
    rw [hQ_eq]
    exact prime_dvd_multOrderTwo_of_pow_div_ne_one (hQ_eq ▸ hQ) (by decide) hP (by decide)
      chk_ord_eight_one_zero_four_one
  have hge := card_primes_cube_dvd_multOrderTwo_riesel_ge
    (k := 81041) (e := 26) (P := 33513911) (s₁ := 18013732) (s₂ := 301855224451175)
    (by decide) hcov hQ hP (by decide) hPQ (by decide) (by decide)
    (fun T hp hd hc =>
      card_lt_of_riesel_zero_loop_window (k := 81041) (e := 26) (h := 33513911)
        (s := 18013732) (u := 86) (w := 160) (M := 2 ^ 26)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) chk_win_eight_one_zero_four_one_sq hp hd hc)
    (fun T hp hd hc =>
      card_lt_of_riesel_zero_loop_window (k := 81041) (e := 26) (h := 33513911 ^ 2)
        (s := 301855224451175) (u := 43) (w := 160) (M := 2 ^ 26)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) chk_win_eight_one_zero_four_one_cube hp hd hc)
  simpa using hge

/-! ### Candidate `k = 121889` (`e = 40`) -/

private theorem chk_pratt_three_zero_six_seven :
    checkPrattMed 3067 2 [2, 3, 7, 73] = true := by decide
private theorem prime_three_zero_six_seven : Nat.Prime 3067 :=
  prime_of_checkPrattMed chk_pratt_three_zero_six_seven

private theorem chk_pratt_five_five_two_zero_seven :
    checkPrattStep 55207 5 [2, 3, 3, 3067] = true := by decide
private theorem prime_five_five_two_zero_seven : Nat.Prime 55207 := by
  refine prime_of_checkPrattStep ?_ chk_pratt_five_five_two_zero_seven
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · exact prime_three_zero_six_seven

private theorem chk_pratt_one_eight_one_zero_seven_eight_nine_seven :
    checkPrattStep 18107897 3 [2, 2, 2, 41, 55207] = true := by decide
private theorem prime_one_eight_one_zero_seven_eight_nine_seven : Nat.Prime 18107897 := by
  refine prime_of_checkPrattStep ?_ chk_pratt_one_eight_one_zero_seven_eight_nine_seven
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · exact prime_five_five_two_zero_seven

private theorem chk_pratt_one_two_one_eight_eight_nine_order_factor :
    checkPrattStep 23902424041 7 [2, 2, 2, 3, 5, 11, 18107897] = true := by decide

/-- Prime order factor `P = 23902424041` for `k = 121889`. -/
theorem prime_one_two_one_eight_eight_nine_order_factor : Nat.Prime 23902424041 := by
  refine prime_of_checkPrattStep ?_ chk_pratt_one_two_one_eight_eight_nine_order_factor
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact prime_one_eight_one_zero_seven_eight_nine_seven

set_option maxRecDepth 2048 in
private theorem chk_pratt_one_two_one_eight_eight_nine_slice :
    checkPrattStep 1099511505887 5 [2, 23, 23902424041] = true := by decide

/-- Signed-slice prime `Q = 2^40 - 121889 = 1099511505887`. -/
theorem prime_one_two_one_eight_eight_nine_slice : Nat.Prime (rieselSliceDiff 121889 40) := by
  have heq : rieselSliceDiff 121889 40 = 1099511505887 := by decide
  rw [heq]
  refine prime_of_checkPrattStep ?_ chk_pratt_one_two_one_eight_eight_nine_slice
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · decide
  · decide
  · exact prime_one_two_one_eight_eight_nine_order_factor

private theorem chk_ord_one_two_one_eight_eight_nine :
    powModBin 2 ((1099511505887 - 1) / 23902424041) 1099511505887 32 ≠ 1 := by decide

private theorem chk_win_one_two_one_eight_eight_nine_sq :
    2 * (2 ^ 40) ^ 32 < ((2 * 23902424041 * 14192064288) / 3) ^ 19 := by decide

private theorem chk_win_one_two_one_eight_eight_nine_cube :
    2 * (2 ^ 40) ^ 64 < ((2 * 23902424041 ^ 2 * 169612369151245634763) / 3) ^ 19 := by decide

/-- **Second-Order Quantitative Barrier for `k = 121889`**: any Riesel prime covering set `S`
for `k = 121889` contains at least `232101136430768445914` (`> 2.32 × 10^20`) odd primes `r`
with `23902424041^2 ∣ multOrderTwo r`. -/
theorem card_primes_sq_dvd_multOrderTwo_one_two_one_eight_eight_nine_ge {S : Finset ℕ}
    (hcov : IsRieselPrimeCoveringSet 121889 S) :
    232101136430768445914 ≤
      (S.filter (fun r => r ≠ 2 ∧ 23902424041 ^ 2 ∣ multOrderTwo r)).card := by
  have hQ := prime_one_two_one_eight_eight_nine_slice
  have hQ_eq : rieselSliceDiff 121889 40 = 1099511505887 := by decide
  have hP := prime_one_two_one_eight_eight_nine_order_factor
  have hPQ : 23902424041 ∣ multOrderTwo (rieselSliceDiff 121889 40) := by
    rw [hQ_eq]
    exact prime_dvd_multOrderTwo_of_pow_div_ne_one (hQ_eq ▸ hQ) (by decide) hP (by decide)
      chk_ord_one_two_one_eight_eight_nine
  have hge := card_primes_sq_dvd_multOrderTwo_riesel_ge
    (k := 121889) (e := 40) (P := 23902424041) (s₁ := 14192064288)
    (by decide) hcov hQ hP (by decide) hPQ (by decide) (fun T hp hd hc =>
      card_lt_of_riesel_zero_loop_window (k := 121889) (e := 40) (h := 23902424041)
        (s := 14192064288) (u := 19) (w := 32) (M := 2 ^ 40)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) chk_win_one_two_one_eight_eight_nine_sq hp hd hc)
  simpa using hge

/-- **Third-Order Quantitative Barrier for `k = 121889`**: any Riesel prime covering set `S`
for `k = 121889` contains at least `1493633013314520208287467705232` (`> 1.49 × 10^30`) odd
primes `r` with `23902424041^3 ∣ multOrderTwo r`. -/
theorem card_primes_cube_dvd_multOrderTwo_one_two_one_eight_eight_nine_ge {S : Finset ℕ}
    (hcov : IsRieselPrimeCoveringSet 121889 S) :
    1493633013314520208287467705232 ≤
      (S.filter (fun r => r ≠ 2 ∧ 23902424041 ^ 3 ∣ multOrderTwo r)).card := by
  have hQ := prime_one_two_one_eight_eight_nine_slice
  have hQ_eq : rieselSliceDiff 121889 40 = 1099511505887 := by decide
  have hP := prime_one_two_one_eight_eight_nine_order_factor
  have hPQ : 23902424041 ∣ multOrderTwo (rieselSliceDiff 121889 40) := by
    rw [hQ_eq]
    exact prime_dvd_multOrderTwo_of_pow_div_ne_one (hQ_eq ▸ hQ) (by decide) hP (by decide)
      chk_ord_one_two_one_eight_eight_nine
  have hge := card_primes_cube_dvd_multOrderTwo_riesel_ge
    (k := 121889) (e := 40) (P := 23902424041) (s₁ := 14192064288) (s₂ := 169612369151245634763)
    (by decide) hcov hQ hP (by decide) hPQ (by decide) (by decide)
    (fun T hp hd hc =>
      card_lt_of_riesel_zero_loop_window (k := 121889) (e := 40) (h := 23902424041)
        (s := 14192064288) (u := 19) (w := 32) (M := 2 ^ 40)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) chk_win_one_two_one_eight_eight_nine_sq hp hd hc)
    (fun T hp hd hc =>
      card_lt_of_riesel_zero_loop_window (k := 121889) (e := 40) (h := 23902424041 ^ 2)
        (s := 169612369151245634763) (u := 19) (w := 64) (M := 2 ^ 40)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) chk_win_one_two_one_eight_eight_nine_cube hp hd hc)
  simpa using hge

/-! ### Candidate `k = 129007` (`e = 7`) -/

private theorem chk_pratt_one_two_nine_zero_zero_seven_order_factor :
    checkPrattMed 64439 7 [2, 11, 29, 101] = true := by decide

/-- Prime order factor `P = 64439` for `k = 129007`. -/
theorem prime_one_two_nine_zero_zero_seven_order_factor : Nat.Prime 64439 :=
  prime_of_checkPrattMed chk_pratt_one_two_nine_zero_zero_seven_order_factor

private theorem chk_pratt_one_two_nine_zero_zero_seven_slice :
    checkPrattStep 128879 7 [2, 64439] = true := by decide

/-- Signed-slice prime `Q = 129007 - 2^7 = 128879`. -/
theorem prime_one_two_nine_zero_zero_seven_slice : Nat.Prime (rieselSliceDiff 129007 7) := by
  have heq : rieselSliceDiff 129007 7 = 128879 := by decide
  rw [heq]
  refine prime_of_checkPrattStep ?_ chk_pratt_one_two_nine_zero_zero_seven_slice
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · decide
  · exact prime_one_two_nine_zero_zero_seven_order_factor

private theorem chk_ord_one_two_nine_zero_zero_seven :
    powModBin 2 ((128879 - 1) / 64439) 128879 32 ≠ 1 := by decide

private theorem chk_win_one_two_nine_zero_zero_seven_sq :
    2 * 129007 ^ 160 < ((2 * 64439 * 36137) / 3) ^ 89 := by decide

private theorem chk_win_one_two_nine_zero_zero_seven_cube :
    2 * 129007 ^ 32 < ((2 * 64439 ^ 2 * 1167858207) / 3) ^ 9 := by decide

/-- **Second-Order Quantitative Barrier for `k = 129007`**: any Riesel prime covering set `S`
for `k = 129007` contains at least `1823817017` odd primes `r` with
`64439^2 ∣ multOrderTwo r`. -/
theorem card_primes_sq_dvd_multOrderTwo_one_two_nine_zero_zero_seven_ge {S : Finset ℕ}
    (hcov : IsRieselPrimeCoveringSet 129007 S) :
    1823817017 ≤ (S.filter (fun r => r ≠ 2 ∧ 64439 ^ 2 ∣ multOrderTwo r)).card := by
  have hQ := prime_one_two_nine_zero_zero_seven_slice
  have hQ_eq : rieselSliceDiff 129007 7 = 128879 := by decide
  have hP := prime_one_two_nine_zero_zero_seven_order_factor
  have hPQ : 64439 ∣ multOrderTwo (rieselSliceDiff 129007 7) := by
    rw [hQ_eq]
    exact prime_dvd_multOrderTwo_of_pow_div_ne_one (hQ_eq ▸ hQ) (by decide) hP (by decide)
      chk_ord_one_two_nine_zero_zero_seven
  have hge := card_primes_sq_dvd_multOrderTwo_riesel_ge
    (k := 129007) (e := 7) (P := 64439) (s₁ := 36137)
    (by decide) hcov hQ hP (by decide) hPQ (by decide) (fun T hp hd hc =>
      card_lt_of_riesel_zero_loop_window (k := 129007) (e := 7) (h := 64439)
        (s := 36137) (u := 89) (w := 160) (M := 129007)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) chk_win_one_two_nine_zero_zero_seven_sq hp hd hc)
  simpa using hge

/-- **Third-Order Quantitative Barrier for `k = 129007`**: any Riesel prime covering set `S`
for `k = 129007` contains at least `42269329822029` odd primes `r` with
`64439^3 ∣ multOrderTwo r`. -/
theorem card_primes_cube_dvd_multOrderTwo_one_two_nine_zero_zero_seven_ge {S : Finset ℕ}
    (hcov : IsRieselPrimeCoveringSet 129007 S) :
    42269329822029 ≤ (S.filter (fun r => r ≠ 2 ∧ 64439 ^ 3 ∣ multOrderTwo r)).card := by
  have hQ := prime_one_two_nine_zero_zero_seven_slice
  have hQ_eq : rieselSliceDiff 129007 7 = 128879 := by decide
  have hP := prime_one_two_nine_zero_zero_seven_order_factor
  have hPQ : 64439 ∣ multOrderTwo (rieselSliceDiff 129007 7) := by
    rw [hQ_eq]
    exact prime_dvd_multOrderTwo_of_pow_div_ne_one (hQ_eq ▸ hQ) (by decide) hP (by decide)
      chk_ord_one_two_nine_zero_zero_seven
  have hge := card_primes_cube_dvd_multOrderTwo_riesel_ge
    (k := 129007) (e := 7) (P := 64439) (s₁ := 36137) (s₂ := 1167858207)
    (by decide) hcov hQ hP (by decide) hPQ (by decide) (by decide)
    (fun T hp hd hc =>
      card_lt_of_riesel_zero_loop_window (k := 129007) (e := 7) (h := 64439)
        (s := 36137) (u := 89) (w := 160) (M := 129007)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) chk_win_one_two_nine_zero_zero_seven_sq hp hd hc)
    (fun T hp hd hc =>
      card_lt_of_riesel_zero_loop_window (k := 129007) (e := 7) (h := 64439 ^ 2)
        (s := 1167858207) (u := 9) (w := 32) (M := 129007)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) chk_win_one_two_nine_zero_zero_seven_cube hp hd hc)
  simpa using hge

end TruthMines.RieselNumberProblem
