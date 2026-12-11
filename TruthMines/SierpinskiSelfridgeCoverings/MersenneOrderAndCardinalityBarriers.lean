import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Pairwise
import Mathlib.Data.Nat.Totient
import TruthMines.SierpinskiSelfridgeCoverings.LandmarkCoveringsAndIzotov

set_option autoImplicit false

namespace TruthMines.SierpinskiSelfridgeCoverings

/-- Structural power-of-two helper avoiding `HPow` exponentiation-threshold limits in `decide`. -/
def pow2Rec : ℕ → ℕ
  | 0 => 1
  | n + 1 => 2 * pow2Rec n

theorem pow2Rec_eq : ∀ n : ℕ, pow2Rec n = 2 ^ n
  | 0 => rfl
  | n + 1 => by rw [pow2Rec, pow2Rec_eq n, Nat.pow_succ, mul_comm]

def listProd : List ℕ → ℕ
  | [] => 1
  | x :: xs => x * listProd xs

theorem dvd_listProd_of_mem : ∀ {x : ℕ} {xs : List ℕ}, x ∈ xs → x ∣ listProd xs
  | _, [], h => by cases h
  | x, y :: ys, h => by
      rcases List.mem_cons.mp h with rfl | hmem
      · exact ⟨listProd ys, rfl⟩
      · exact dvd_mul_of_dvd_right (dvd_listProd_of_mem hmem) y

/-- Every proper divisor `m` of a product of primes divides the quotient `(listProd ps) / q`
for at least one prime `q ∈ ps`. -/
theorem exists_mem_dvd_div_of_dvd_listProd :
    ∀ {ps : List ℕ} {m : ℕ}, (∀ q ∈ ps, Nat.Prime q) →
      m ∣ listProd ps → m < listProd ps → ∃ q ∈ ps, m ∣ listProd ps / q
  | [], m, _, hdvd, hlt => by
      simp [listProd] at hlt
      subst hlt
      simp [listProd] at hdvd
  | q :: rest, m, hprimes, hdvd, hlt => by
      have hq : Nat.Prime q := hprimes q (List.mem_cons.mpr (Or.inl rfl))
      have hrest : ∀ r ∈ rest, Nat.Prime r :=
        fun r hr => hprimes r (List.mem_cons.mpr (Or.inr hr))
      by_cases hqm : q ∣ m
      · rcases hqm with ⟨m', rfl⟩
        have hpos_q : 0 < q := hq.pos
        have hdvd' : m' ∣ listProd rest := by
          rcases hdvd with ⟨c, hc⟩
          exact ⟨c, Nat.eq_of_mul_eq_mul_left hpos_q (by simpa [listProd, mul_assoc] using hc)⟩
        have hlt' : m' < listProd rest :=
          Nat.lt_of_mul_lt_mul_left (by simpa [listProd] using hlt)
        rcases exists_mem_dvd_div_of_dvd_listProd hrest hdvd' hlt' with ⟨q', hq'mem, hm'dvd⟩
        refine ⟨q', List.mem_cons.mpr (Or.inr hq'mem), ?_⟩
        rcases dvd_listProd_of_mem hq'mem with ⟨t, ht⟩
        have hq'_pos : 0 < q' := (hrest q' hq'mem).pos
        have hdiv1 : listProd rest / q' = t := by
          rw [ht, Nat.mul_div_cancel_left t hq'_pos]
        have hdiv2 : listProd (q :: rest) / q' = q * t := by
          change (q * listProd rest) / q' = q * t
          rw [ht, show q * (q' * t) = q' * (q * t) by ring,
            Nat.mul_div_cancel_left _ hq'_pos]
        rw [hdiv1] at hm'dvd
        rw [hdiv2]
        exact Nat.mul_dvd_mul_left q hm'dvd
      · have hcop : Nat.Coprime m q := (hq.coprime_iff_not_dvd.mpr hqm).symm
        have hdvd_rest : m ∣ listProd rest :=
          hcop.dvd_of_dvd_mul_left (by simpa [listProd] using hdvd)
        refine ⟨q, List.mem_cons.mpr (Or.inl rfl), ?_⟩
        change m ∣ (q * listProd rest) / q
        rw [Nat.mul_div_cancel_left _ hq.pos]
        exact hdvd_rest

/-- Pure-`ℕ` Lucas–Pratt primality certificate via primitive root order `p - 1 ∣ φ(p)`. -/
theorem prime_of_pratt_witness {p g : ℕ} {ps : List ℕ}
    (hp2 : 2 < p) (hprimes : ∀ q ∈ ps, Nat.Prime q)
    (hprod : listProd ps = p - 1)
    (hpow1 : powModBin g (p - 1) p 32 = 1)
    (hmax : ∀ q ∈ ps, powModBin g ((p - 1) / q) p 32 ≠ 1) :
    Nat.Prime p := by
  have hp1 : 1 < p := by omega
  have hmod_p1 : g ^ (p - 1) ≡ 1 [MOD p] := by
    change (g ^ (p - 1)) % p = 1 % p
    rw [← powModBin_eq g 32 (p - 1) p, hpow1, Nat.mod_eq_of_lt hp1]
  have hex : ∃ d : ℕ, 0 < d ∧ g ^ d ≡ 1 [MOD p] := ⟨p - 1, by omega, hmod_p1⟩
  classical
  set d₀ := Nat.find hex
  obtain ⟨hd₀_pos, hd₀_mod⟩ : 0 < d₀ ∧ g ^ d₀ ≡ 1 [MOD p] := Nat.find_spec hex
  have hd₀_dvd : ∀ m : ℕ, g ^ m ≡ 1 [MOD p] → d₀ ∣ m := by
    intro m hm
    have hdiv : d₀ * (m / d₀) + m % d₀ = m := Nat.div_add_mod m d₀
    have hpow_q : g ^ (d₀ * (m / d₀)) ≡ 1 [MOD p] := by
      rw [pow_mul]
      simpa using hd₀_mod.pow (m / d₀)
    have hmul_mod : g ^ (d₀ * (m / d₀)) * g ^ (m % d₀) ≡ g ^ (d₀ * (m / d₀)) * 1 [MOD p] := by
      rw [← pow_add, hdiv, mul_one]
      exact hm.trans hpow_q.symm
    have hcop_pow : Nat.Coprime (g ^ (d₀ * (m / d₀))) p := by
      rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec]
      rw [hpow_q, Nat.mod_eq_of_lt hp1, Nat.gcd_one_left]
    have hrem_mod : g ^ (m % d₀) ≡ 1 [MOD p] :=
      Nat.ModEq.cancel_left_of_coprime hcop_pow.symm hmul_mod
    by_contra hndvd
    have hrem_pos : 0 < m % d₀ := Nat.pos_of_ne_zero (fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0))
    have hrem_lt : m % d₀ < d₀ := Nat.mod_lt m hd₀_pos
    exact Nat.find_min hex hrem_lt ⟨hrem_pos, hrem_mod⟩
  have hd₀_dvd_p1 : d₀ ∣ p - 1 := hd₀_dvd (p - 1) hmod_p1
  have hd₀_eq : d₀ = p - 1 := by
    have hle : d₀ ≤ p - 1 := Nat.le_of_dvd (by omega) hd₀_dvd_p1
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact heq
    · rw [← hprod] at hd₀_dvd_p1 hlt
      rcases exists_mem_dvd_div_of_dvd_listProd hprimes hd₀_dvd_p1 hlt with ⟨q, hqmem, hdvdq⟩
      rw [hprod] at hdvdq
      rcases hdvdq with ⟨c, hc⟩
      have hmod_dq : g ^ ((p - 1) / q) ≡ 1 [MOD p] := by
        rw [hc, pow_mul]
        simpa using hd₀_mod.pow c
      have heq1 : powModBin g ((p - 1) / q) p 32 = 1 := by
        rw [powModBin_eq g 32 ((p - 1) / q) p, hmod_dq, Nat.mod_eq_of_lt hp1]
      exact absurd heq1 (hmax q hqmem)
  have hcop_gp : Nat.Coprime g p := by
    have hcop_pow : Nat.Coprime (g ^ (p - 1)) p := by
      rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec]
      rw [hmod_p1, Nat.mod_eq_of_lt hp1, Nat.gcd_one_left]
    exact (Nat.coprime_pow_left_iff (by omega : 0 < p - 1) g p).mp hcop_pow
  have hmod_tot : g ^ p.totient ≡ 1 [MOD p] := Nat.ModEq.pow_totient hcop_gp
  have hdvd_tot : p - 1 ∣ p.totient := hd₀_eq ▸ hd₀_dvd p.totient hmod_tot
  have htot_pos : 0 < p.totient := Nat.totient_pos.mpr (by omega)
  have htot_ge : p - 1 ≤ p.totient := Nat.le_of_dvd htot_pos hdvd_tot
  have htot_lt : p.totient < p := Nat.totient_lt p hp1
  have htot_eq : p.totient = p - 1 := by omega
  exact (Nat.totient_eq_iff_prime (by omega)).mp htot_eq

def checkPrattSmall (p g : ℕ) (ps : List ℕ) : Bool :=
  Nat.ble 3 p &&
  ps.all checkPrimeSmall &&
  (listProd ps == p - 1) &&
  (powModBin g (p - 1) p 32 == 1) &&
  ps.all (fun q => powModBin g ((p - 1) / q) p 32 != 1)

theorem prime_of_checkPrattSmall {p g : ℕ} {ps : List ℕ}
    (h : checkPrattSmall p g ps = true) : Nat.Prime p := by
  unfold checkPrattSmall at h
  rcases Bool.and_eq_true_iff.mp h with ⟨h1, hmax_b⟩
  rcases Bool.and_eq_true_iff.mp h1 with ⟨h2, hpow_b⟩
  rcases Bool.and_eq_true_iff.mp h2 with ⟨h3, hprod_b⟩
  rcases Bool.and_eq_true_iff.mp h3 with ⟨hp3_b, hps_b⟩
  have hp3 : 3 ≤ p := Nat.le_of_ble_eq_true hp3_b
  refine prime_of_pratt_witness (by omega) ?_ (beq_iff_eq.mp hprod_b) (beq_iff_eq.mp hpow_b) ?_
  · intro q hq
    exact prime_of_checkPrimeSmall ((List.all_eq_true.mp hps_b) q hq)
  · intro q hq
    exact bne_iff_ne.mp ((List.all_eq_true.mp hmax_b) q hq)

def checkMultOrderSmall (p d : ℕ) (ps : List ℕ) : Bool :=
  Nat.ble 1 d &&
  ps.all checkPrimeSmall &&
  (listProd ps == d) &&
  (powModBin 2 d p 32 == 1) &&
  ps.all (fun q => powModBin 2 (d / q) p 32 != 1)

theorem multOrderTwo_eq_of_checkMultOrderSmall {p d : ℕ} {ps : List ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (h : checkMultOrderSmall p d ps = true) :
    multOrderTwo p = d := by
  unfold checkMultOrderSmall at h
  rcases Bool.and_eq_true_iff.mp h with ⟨h1, hmax_b⟩
  rcases Bool.and_eq_true_iff.mp h1 with ⟨h2, hpow_b⟩
  rcases Bool.and_eq_true_iff.mp h2 with ⟨h3, hprod_b⟩
  rcases Bool.and_eq_true_iff.mp h3 with ⟨hd1_b, hps_b⟩
  have hd : 1 ≤ d := Nat.le_of_ble_eq_true hd1_b
  have hprod : listProd ps = d := beq_iff_eq.mp hprod_b
  have hpow : powModBin 2 d p 32 = 1 := beq_iff_eq.mp hpow_b
  have hprimes : ∀ q ∈ ps, Nat.Prime q :=
    fun q hq => prime_of_checkPrimeSmall ((List.all_eq_true.mp hps_b) q hq)
  have hodd : Odd p := odd_of_prime_ne_two hp hp2
  have hmod : 2 ^ d ≡ 1 [MOD p] := by
    change (2 ^ d) % p = 1 % p
    rw [← powModBin_eq 2 32 d p, hpow, Nat.mod_eq_of_lt hp.one_lt]
  have hdvd : multOrderTwo p ∣ d := (two_pow_modEq_one_iff_multOrderTwo_dvd hodd).mp hmod
  have hle : multOrderTwo p ≤ d := Nat.le_of_dvd hd hdvd
  rcases eq_or_lt_of_le hle with heq | hlt
  · exact heq
  · rw [← hprod] at hdvd hlt
    rcases exists_mem_dvd_div_of_dvd_listProd hprimes hdvd hlt with ⟨q, hqmem, hmdq⟩
    rw [hprod] at hmdq
    have hmod_dq : 2 ^ (d / q) ≡ 1 [MOD p] :=
      (two_pow_modEq_one_iff_multOrderTwo_dvd hodd).mpr hmdq
    have heq1 : powModBin 2 (d / q) p 32 = 1 := by
      rw [powModBin_eq 2 32 (d / q) p, hmod_dq, Nat.mod_eq_of_lt hp.one_lt]
    have hne : powModBin 2 (d / q) p 32 ≠ 1 :=
      bne_iff_ne.mp ((List.all_eq_true.mp hmax_b) q hqmem)
    exact absurd heq1 hne

def checkMersenneChunk (k r : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, len + 1 =>
      (Nat.gcd (k * pow2Rec (r % d) + 1) (pow2Rec d - 1) == 1) && checkMersenneChunk k r (d + 1) len

def checkMersenneBlocks (k r B chunk : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, outer + 1 =>
      if Nat.ble (B + 1) d then true
      else checkMersenneChunk k r d (natMin chunk (B + 1 - d)) &&
        checkMersenneBlocks k r B chunk (d + chunk) outer

def checkMersenneThreeHundred (k r : ℕ) : Bool :=
  Nat.ble 1 r && checkMersenneBlocks k r 300 20 1 15

theorem coprime_of_checkMersenneChunk {k r : ℕ} :
    ∀ {len base d : ℕ}, base ≤ d → d < base + len → checkMersenneChunk k r base len = true →
      Nat.Coprime (k * 2 ^ (r % d) + 1) (2 ^ d - 1)
  | 0, _, _, hle, hlt, _ => by omega
  | len + 1, base, d, hle, hlt, hchk => by
      unfold checkMersenneChunk at hchk
      rcases Bool.and_eq_true_iff.mp hchk with ⟨hgcd, hrest⟩
      rcases eq_or_lt_of_le hle with rfl | hgt
      · rw [← pow2Rec_eq (r % base), ← pow2Rec_eq base]
        exact beq_iff_eq.mp hgcd
      · exact coprime_of_checkMersenneChunk hgt (by omega) hrest

theorem coprime_of_checkMersenneBlocks {k r B chunk : ℕ} :
    ∀ {outer base d : ℕ}, base ≤ d → d ≤ B → d < base + chunk * outer →
      checkMersenneBlocks k r B chunk base outer = true →
      Nat.Coprime (k * 2 ^ (r % d) + 1) (2 ^ d - 1)
  | 0, _, _, _, _, hlt, _ => by simp at hlt; omega
  | outer + 1, base, d, hle, hdB, hlt, hchk => by
      unfold checkMersenneBlocks at hchk
      by_cases hble : Nat.ble (B + 1) base = true
      · have := Nat.le_of_ble_eq_true hble; omega
      · have hnot : Nat.ble (B + 1) base = false := Bool.eq_false_iff.mpr hble
        rw [hnot] at hchk
        simp only [Bool.false_eq_true, ↓reduceIte] at hchk
        rcases Bool.and_eq_true_iff.mp hchk with ⟨hchunk, hrest⟩
        by_cases hin : d < base + chunk
        · have hmin : d < base + natMin chunk (B + 1 - base) :=
            lt_add_natMin (L := B + 1) (by omega) hin
          exact coprime_of_checkMersenneChunk hle hmin hchunk
        · have hge : base + chunk ≤ d := Nat.le_of_not_lt hin
          have hlt2 : d < (base + chunk) + chunk * outer := by
            have : chunk * (outer + 1) = chunk + chunk * outer := by ring
            omega
          exact coprime_of_checkMersenneBlocks hge hdB hlt2 hrest

/-- Universal CRT Mersenne-Coprimality Order Lower Bound: any exponent `r ≥ 1` whose remainders
`r % d` make `k * 2^(r % d) + 1` coprime to `2^d - 1` for all `1 ≤ d ≤ B` forces every prime
covering set `S` of `k` to contain a prime `p ∈ S` with `multOrderTwo p > B`. -/
theorem exists_prime_multOrderTwo_gt_of_mersenne_coprime {k r B : ℕ} {S : Finset ℕ}
    (hcov : IsPrimeCoveringSet k S) (hr : 1 ≤ r)
    (hcop : ∀ d : ℕ, 1 ≤ d → d ≤ B → Nat.Coprime (k * 2 ^ (r % d) + 1) (2 ^ d - 1)) :
    ∃ p ∈ S, B < multOrderTwo p := by
  rcases hcov.2 r hr with ⟨p, hpS, hdvd⟩
  have hp : Nat.Prime p := hcov.1 p hpS
  have hp2 : p ≠ 2 := by
    intro h2
    subst h2
    exact not_two_dvd_sierpinskiTerm k hr hdvd
  have hodd : Odd p := odd_of_prime_ne_two hp hp2
  obtain ⟨hd_pos, hord⟩ := multOrderTwo_spec hodd
  refine ⟨p, hpS, ?_⟩
  by_contra hle
  have hd_le : multOrderTwo p ≤ B := Nat.le_of_not_lt hle
  set d := multOrderTwo p
  have hdiv_r : r % d + (r / d) * d = r := by
    rw [mul_comm, add_comm]
    exact Nat.div_add_mod r d
  have hdvd_rem : p ∣ k * 2 ^ (r % d) + 1 := by
    rw [← dvd_sierpinskiTerm_add_mul hodd (q := r / d) (dvd_refl d), hdiv_r]
    exact hdvd
  have hdvd_mers : p ∣ 2 ^ d - 1 := dvd_two_pow_sub_one_iff_modEq.mpr hord
  have hgcd : p ∣ Nat.gcd (k * 2 ^ (r % d) + 1) (2 ^ d - 1) :=
    Nat.dvd_gcd hdvd_rem hdvd_mers
  rw [hcop d hd_pos hd_le] at hgcd
  exact hp.not_dvd_one hgcd

theorem exists_prime_multOrderTwo_gt_three_hundred_of_check {k r : ℕ} {S : Finset ℕ}
    (hcov : IsPrimeCoveringSet k S) (hchk : checkMersenneThreeHundred k r = true) :
    ∃ p ∈ S, 300 < multOrderTwo p := by
  unfold checkMersenneThreeHundred at hchk
  rcases Bool.and_eq_true_iff.mp hchk with ⟨hr_b, hblk⟩
  refine exists_prime_multOrderTwo_gt_of_mersenne_coprime hcov (Nat.le_of_ble_eq_true hr_b) ?_
  intro d hd1 hd300
  exact coprime_of_checkMersenneBlocks hd1 hd300 (by omega) hblk

/-- Every prime covering set for any of the six historical/current PrimeGrid Selfridge candidates
`k ∈ {10223, 21181, 22699, 24737, 55459, 67607}` must contain a prime of multiplicative order
`multOrderTwo p > 300` (exceeding Selfridge's `78557` period `36` by more than `8.3×`). -/
theorem exists_prime_multOrderTwo_gt_three_hundred_all_candidates {k : ℕ} {S : Finset ℕ}
    (hk : k = 10223 ∨ k = 21181 ∨ k = 22699 ∨ k = 24737 ∨ k = 55459 ∨ k = 67607)
    (hcov : IsPrimeCoveringSet k S) :
    ∃ p ∈ S, 300 < multOrderTwo p := by
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact exists_prime_multOrderTwo_gt_three_hundred_of_check (r := 18849605) hcov (by decide)
  · exact exists_prime_multOrderTwo_gt_three_hundred_of_check (r := 20) hcov (by decide)
  · exact exists_prime_multOrderTwo_gt_three_hundred_of_check (r := 910) hcov (by decide)
  · exact exists_prime_multOrderTwo_gt_three_hundred_of_check (r := 7) hcov (by decide)
  · exact exists_prime_multOrderTwo_gt_three_hundred_of_check (r := 2570446) hcov (by decide)
  · exact exists_prime_multOrderTwo_gt_three_hundred_of_check (r := 27) hcov (by decide)

theorem prime_factor_67607_left : Nat.Prime 198017 :=
  prime_of_checkPrattSmall (g := 6) (ps := [2, 2, 2, 2, 2, 2, 2, 7, 13, 17]) (by decide)

theorem prime_factor_67607_right : Nat.Prime 45824641 :=
  prime_of_checkPrattSmall (g := 13) (ps := [2, 2, 2, 2, 2, 2, 2, 3, 5, 29, 823]) (by decide)

/-- Sharp Semiprime Order Obstruction for `k = 67607`: because
`67607 * 2^27 + 1 = 198017 * 45824641` is a product of two primes with
`multOrderTwo 198017 = 99008` and `multOrderTwo 45824641 = 381872`, every prime covering set
`S` for `67607` contains a prime `p ∈ S` with `99008 ≤ multOrderTwo p`. -/
theorem exists_prime_multOrderTwo_ge_67607 {S : Finset ℕ}
    (hcov : IsPrimeCoveringSet 67607 S) :
    ∃ p ∈ S, 99008 ≤ multOrderTwo p := by
  rcases hcov.2 27 (by decide) with ⟨p, hpS, hdvd⟩
  have hp : Nat.Prime p := hcov.1 p hpS
  have hfac : 67607 * 2 ^ 27 + 1 = 198017 * 45824641 := by decide
  rw [hfac] at hdvd
  refine ⟨p, hpS, ?_⟩
  rcases hp.dvd_mul.mp hdvd with hd1 | hd2
  · have hp_eq : p = 198017 := (prime_factor_67607_left.dvd_iff_eq hp.ne_one).mp hd1 |>.symm
    subst hp_eq
    have hord : multOrderTwo 198017 = 99008 :=
      multOrderTwo_eq_of_checkMultOrderSmall prime_factor_67607_left (by decide)
        (ps := [2, 2, 2, 2, 2, 2, 7, 13, 17]) (by decide)
    omega
  · have hp_eq : p = 45824641 := (prime_factor_67607_right.dvd_iff_eq hp.ne_one).mp hd2 |>.symm
    subst hp_eq
    have hord : multOrderTwo 45824641 = 381872 :=
      multOrderTwo_eq_of_checkMultOrderSmall prime_factor_67607_right (by decide)
        (ps := [2, 2, 2, 2, 29, 823]) (by decide)
    omega

/-- Pairwise-Coprime Exponent Cardinality Lower Bound: if `us` is a list of positive exponents
whose terms `k * 2^u + 1` are pairwise coprime, then any prime covering set `S` of `k` contains
at least `us.length` distinct primes. -/
theorem card_ge_of_pairwise_coprime_exponents {k : ℕ} {S : Finset ℕ}
    (hcov : IsPrimeCoveringSet k S) {us : List ℕ}
    (hpos : ∀ u ∈ us, 1 ≤ u)
    (hpair : us.Pairwise (fun u v => Nat.Coprime (k * 2 ^ u + 1) (k * 2 ^ v + 1))) :
    us.length ≤ S.card := by
  classical
  have hch : ∀ i : Fin us.length, ∃ q ∈ S, q ∣ k * 2 ^ (us.get i) + 1 :=
    fun i => hcov.2 (us.get i) (hpos _ (List.get_mem us i))
  choose f hf_mem hf_dvd using hch
  have hfinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    wlog hlt : i < j generalizing i j
    · have hjlt : j < i := lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm hne)
      exact this hij.symm (Ne.symm hne) hjlt
    have hcop_ij : Nat.Coprime (k * 2 ^ (us.get i) + 1) (k * 2 ^ (us.get j) + 1) :=
      List.pairwise_iff_get.mp hpair i j hlt
    have hq_prime : Nat.Prime (f i) := hcov.1 (f i) (hf_mem i)
    have hdv2 : f i ∣ k * 2 ^ (us.get j) + 1 := hij ▸ hf_dvd j
    have hgcd : f i ∣ Nat.gcd (k * 2 ^ (us.get i) + 1) (k * 2 ^ (us.get j) + 1) :=
      Nat.dvd_gcd (hf_dvd i) hdv2
    rw [hcop_ij] at hgcd
    exact hq_prime.not_dvd_one hgcd
  have hcard_img : (Finset.univ.image f).card = us.length := by
    rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
  rw [← hcard_img]
  exact Finset.card_le_card (Finset.image_subset_iff.mpr (fun i _ => hf_mem i))

def checkPairwiseCoprime (k : ℕ) : List ℕ → Bool
  | [] => true
  | u :: rest =>
      Nat.ble 1 u &&
      rest.all (fun v => Nat.gcd (k * pow2Rec u + 1) (k * pow2Rec v + 1) == 1) &&
      checkPairwiseCoprime k rest

theorem pos_and_pairwise_of_checkPairwiseCoprime {k : ℕ} :
    ∀ {us : List ℕ}, checkPairwiseCoprime k us = true →
      (∀ u ∈ us, 1 ≤ u) ∧
      us.Pairwise (fun u v => Nat.Coprime (k * 2 ^ u + 1) (k * 2 ^ v + 1))
  | [], _ => ⟨(by intro _ h; cases h), List.Pairwise.nil⟩
  | u :: rest, hchk => by
      unfold checkPairwiseCoprime at hchk
      rcases Bool.and_eq_true_iff.mp hchk with ⟨hpre, hrest⟩
      rcases Bool.and_eq_true_iff.mp hpre with ⟨hu_b, hall⟩
      obtain ⟨hr_pos, hr_pair⟩ := pos_and_pairwise_of_checkPairwiseCoprime hrest
      refine ⟨?_, List.pairwise_cons.mpr ⟨?_, hr_pair⟩⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact Nat.le_of_ble_eq_true hu_b
        · exact hr_pos x hmem
      · intro v hv
        rw [← pow2Rec_eq u, ← pow2Rec_eq v]
        exact beq_iff_eq.mp ((List.all_eq_true.mp hall) v hv)

/-- Explicit pairwise-coprime certificate proving every prime covering set `S` for `67607`
contains at least `10` distinct primes. -/
theorem card_ge_ten_covering_67607 {S : Finset ℕ} (hcov : IsPrimeCoveringSet 67607 S) :
    10 ≤ S.card := by
  have hchk : checkPairwiseCoprime 67607 [1, 2, 3, 7, 11, 27, 35, 51, 59, 131] = true := by decide
  obtain ⟨hpos, hpair⟩ := pos_and_pairwise_of_checkPairwiseCoprime hchk
  exact card_ge_of_pairwise_coprime_exponents hcov hpos hpair

def polignac67607Divisors : List ℕ := [17, 3, 5, 3, 11, 3, 5, 3, 17, 3, 5, 3, 229, 3, 5, 3, 13, 3, 5, 3, 37, 3, 5, 3, 11, 3, 5, 3, 13, 3, 5, 3, 17, 3, 5, 3, 31, 3, 5, 3, 13, 3, 5, 3, 11, 3, 5, 3, 17, 3, 5, 3, 13, 3, 5, 3, 17, 3, 5, 3, 19, 3, 5, 3, 11, 3, 5, 3, 73, 3, 5, 3, 17, 3, 5, 3, 13, 3, 5, 3, 17, 3, 5, 3, 11, 3, 5, 3, 13, 3, 5, 3, 37, 3, 5, 3, 17, 3, 5, 3, 13, 3, 5, 3, 11, 3, 5, 3, 509, 3, 5, 3, 13, 3, 5, 3, 23, 3, 5, 3, 17, 3, 5, 3, 11, 3, 5, 3, 17, 3, 5, 3, 19, 3, 5, 3, 13, 3, 5, 3, 41, 3, 5, 3, 11, 3, 5, 3, 13, 3, 5, 3, 17, 3, 5, 3, 29, 3, 5, 3, 13, 3, 5, 3, 11, 3, 5, 3, 17, 3, 5, 3, 13, 3, 5, 3, 17, 3, 5, 3, 41, 3, 5, 3, 11, 3, 5, 3]

def checkPolignacDivTable : List ℕ → ℕ → Bool
  | [], _ => true
  | d :: ds, e =>
      Nat.ble 2 d && Nat.ble (d + 1) (67607 + pow2Rec e) && ((67607 + pow2Rec e) % d == 0) &&
        checkPolignacDivTable ds (e + 1)

theorem isComposite_of_checkPolignacDivTable :
    ∀ {ds : List ℕ} {base e : ℕ}, base ≤ e → e < base + ds.length →
      checkPolignacDivTable ds base = true →
      IsComposite (67607 + 2 ^ e)
  | [], _, _, _, hlt, _ => by simp at hlt; omega
  | d :: ds, base, e, hle, hlt, hchk => by
      unfold checkPolignacDivTable at hchk
      rcases Bool.and_eq_true_iff.mp hchk with ⟨hpre, hrest⟩
      rcases Bool.and_eq_true_iff.mp hpre with ⟨hpre2, hmod_b⟩
      rcases Bool.and_eq_true_iff.mp hpre2 with ⟨hd2_b, hdlt_b⟩
      rcases eq_or_lt_of_le hle with rfl | hgt
      · have hd2 : 2 ≤ d := Nat.le_of_ble_eq_true hd2_b
        have hdlt : d + 1 ≤ 67607 + pow2Rec base := Nat.le_of_ble_eq_true hdlt_b
        rw [pow2Rec_eq base] at hdlt
        have hmod : (67607 + 2 ^ base) % d = 0 := by
          rw [← pow2Rec_eq base]
          exact beq_iff_eq.mp hmod_b
        exact isComposite_of_dvd_of_lt (by omega) (by omega) (Nat.dvd_of_mod_eq_zero hmod)
      · simp only [List.length_cons] at hlt
        exact isComposite_of_checkPolignacDivTable hgt (by omega) hrest

/-- Polignac Negative-Slice Obstruction on `k = 67607`: every Polignac term `67607 + 2^e`
for `1 ≤ e ≤ 188` is strictly composite (`¬ Nat.Prime (67607 + 2^e)`), blocking direct small-shift
negative-exponent prime slices `Q = 67607 + 2^e` across the entire low-exponent regime. -/
theorem isComposite_polignac_67607_le_188 {e : ℕ} (he1 : 1 ≤ e) (he188 : e ≤ 188) :
    IsComposite (67607 + 2 ^ e) := by
  have hchk : checkPolignacDivTable polignac67607Divisors 1 = true := by decide
  have hlen : polignac67607Divisors.length = 188 := rfl
  exact isComposite_of_checkPolignacDivTable he1 (by omega) hchk

end TruthMines.SierpinskiSelfridgeCoverings
