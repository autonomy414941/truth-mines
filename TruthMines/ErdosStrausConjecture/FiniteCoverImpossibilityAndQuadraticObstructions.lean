import TruthMines.ErdosStrausConjecture.MordellReductionAndPrimePartition
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

/-!
# Finite Congruence-Cover Impossibility and Quadratic Obstructions

This module proves:
1. `no_rep_for_prime_divisor_of_shift` and `no_rep_for_shift_three_when_divisors_mod_three_eq_one`:
   general odd-prime and modulo-3 obstructions to fixed-`x` Type I and Type II
   representations via `typeOne_iff_divisor_sq` and `typeTwo_iff_divisor_sq`.
2. `wang_modulus_has_three_mod_four_prime_factor`: every Type II witness modulus
   `4 * a * c * d - 1` (`a, c, d ≥ 1`) possesses at least one prime factor `q ≡ 3 (mod 4)`.
3. `crt_simultaneous_escape_mod_eightForty` and `infinite_progression_avoids_finite_prime_obstructions`:
   for any finite list of distinct primes `q ≥ 11` with target residues `r_q`, an explicit
   infinite arithmetic progression `R + M * k ≡ 1 (mod 840)` simultaneously hits `r_q (mod q)`
   for all `q` in the list, proving no finite set of non-residue prime obstructions can cover `1 (mod 840)`.
-/

namespace TruthMines.ErdosStrausConjecture

/-- General odd-prime obstruction: if `q ≥ 3` divides `4 * x - p`, `p ≡ x ≡ 1 (mod q)`,
and no divisor `d ∣ x ^ 2` satisfies `d ≡ q - 1 (mod q)`, then neither Type I nor Type II
solutions exist for `(p, x)`. -/
theorem no_rep_for_prime_divisor_of_shift {p q x : ℕ} (hp : p.Prime) (hpFive : 5 ≤ p)
    (hq : 3 ≤ q) (hx : 0 < x) (hpx : ¬ p ∣ x) (hFourX : p < 4 * x)
    (hq_dvd : q ∣ 4 * x - p) (hp_mod : p % q = 1) (hx_mod : x % q = 1)
    (hdiv : ∀ d : ℕ, 0 < d → d ∣ x ^ 2 → d % q ≠ q - 1) :
    ¬ (∃ y z : ℕ, 0 < y ∧ 0 < z ∧ ¬ p ∣ y ∧ p ∣ z ∧
        4 * x * y * z = p * (y * z + x * z + x * y)) ∧
    ¬ (∃ y z : ℕ, 0 < y ∧ 0 < z ∧ p ∣ y ∧ p ∣ z ∧
        4 * x * y * z = p * (y * z + x * z + x * y)) := by
  constructor
  · intro h
    rw [typeOne_iff_divisor_sq hp hpFive hx hpx hFourX] at h
    rcases h with ⟨d, hd_pos, hd_x2, hed⟩
    have hqd : q ∣ p * x + d := dvd_trans hq_dvd hed
    have hmod0 : (p * x + d) % q = 0 := Nat.mod_eq_zero_of_dvd hqd
    have hpx_mod : (p * x) % q = 1 := by
      rw [Nat.mul_mod, hp_mod, hx_mod, Nat.mod_eq_of_lt (by omega)]
    have hd_mod : d % q = q - 1 := by
      have hadd : (p * x + d) % q = ((p * x) % q + d % q) % q := Nat.add_mod _ _ _
      rw [hmod0, hpx_mod] at hadd
      have hlt : d % q < q := Nat.mod_lt d (by omega)
      have hqdvd : q ∣ 1 + d % q := Nat.dvd_of_mod_eq_zero hadd.symm
      have hqle : q ≤ 1 + d % q := Nat.le_of_dvd (by omega) hqdvd
      omega
    exact hdiv d hd_pos hd_x2 hd_mod
  · intro h
    rw [typeTwo_iff_divisor_sq hp hx hpx hFourX] at h
    rcases h with ⟨d, hd_pos, hd_x2, hed⟩
    have hqd : q ∣ x + d := dvd_trans hq_dvd hed
    have hmod0 : (x + d) % q = 0 := Nat.mod_eq_zero_of_dvd hqd
    have hd_mod : d % q = q - 1 := by
      have hadd : (x + d) % q = (x % q + d % q) % q := Nat.add_mod _ _ _
      rw [hmod0, hx_mod] at hadd
      have hlt : d % q < q := Nat.mod_lt d (by omega)
      have hqdvd : q ∣ 1 + d % q := Nat.dvd_of_mod_eq_zero hadd.symm
      have hqle : q ≤ 1 + d % q := Nat.le_of_dvd (by omega) hqdvd
      omega
    exact hdiv d hd_pos hd_x2 hd_mod

/-- Modulo-3 obstruction for `x = (p + 3) / 4` (`4 * x - p = 3`): if `p ≡ 1 (mod 3)`, `p ≡ 1 (mod 4)`,
and every divisor `d ∣ x ^ 2` satisfies `d % 3 = 1`, then no Type I or Type II solution exists at `x`. -/
theorem no_rep_for_shift_three_when_divisors_mod_three_eq_one {p : ℕ} (hp : p.Prime)
    (hpFive : 5 ≤ p) (hpThree : p % 3 = 1) (hpFour : p % 4 = 1)
    (hdiv : ∀ d : ℕ, 0 < d → d ∣ ((p + 3) / 4) ^ 2 → d % 3 = 1) :
    let x := (p + 3) / 4
    ¬ (∃ y z : ℕ, 0 < y ∧ 0 < z ∧ ¬ p ∣ y ∧ p ∣ z ∧
        4 * x * y * z = p * (y * z + x * z + x * y)) ∧
    ¬ (∃ y z : ℕ, 0 < y ∧ 0 < z ∧ p ∣ y ∧ p ∣ z ∧
        4 * x * y * z = p * (y * z + x * z + x * y)) := by
  intro x
  have hx_eq : 4 * x = p + 3 := by omega
  have hx_pos : 0 < x := by omega
  have hFourX : p < 4 * x := by omega
  have hx_lt_p : x < p := by omega
  have hpx : ¬ p ∣ x := Nat.not_dvd_of_pos_of_lt hx_pos hx_lt_p
  have hx_mod : x % 3 = 1 := by omega
  have hq_dvd : 3 ∣ 4 * x - p := by rw [show 4 * x - p = 3 by omega]
  refine no_rep_for_prime_divisor_of_shift hp hpFive (by omega) hx_pos hpx hFourX hq_dvd
    hpThree hx_mod ?_
  intro d hd_pos hd_x2
  have h1 := hdiv d hd_pos hd_x2
  omega

/-- Every integer `m ≡ 3 (mod 4)` has a prime factor `q ≡ 3 (mod 4)`. -/
theorem exists_prime_mod_four_eq_three_of_mod_four_eq_three :
    ∀ m : ℕ, m % 4 = 3 → ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ q % 4 = 3 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    have hm_gt1 : 1 < m := by omega
    by_cases hprime : m.Prime
    · exact ⟨m, hprime, dvd_refl m, hm⟩
    · let q := m.minFac
      have hq_prime : q.Prime := Nat.minFac_prime (by omega)
      have hq_dvd : q ∣ m := Nat.minFac_dvd m
      rcases hq_dvd with ⟨r, hr⟩
      have hq_odd : q % 2 = 1 := by
        by_contra h
        have hq2 : q % 2 = 0 := by omega
        have h2m : 2 ∣ m := dvd_trans (Nat.dvd_of_mod_eq_zero hq2) ⟨r, hr⟩
        omega
      by_cases hq3 : q % 4 = 3
      · exact ⟨q, hq_prime, ⟨r, hr⟩, hq3⟩
      · have hq1 : q % 4 = 1 := by omega
        have hr_lt : r < m := by
          have hq_ge2 : 2 ≤ q := hq_prime.two_le
          have hr_pos : 0 < r := by
            rcases Nat.eq_zero_or_pos r with rfl | h
            · simp at hr; omega
            · exact h
          nlinarith
        have hr_mod : r % 4 = 3 := by
          have hmul : (q * r) % 4 = (q % 4 * (r % 4)) % 4 := Nat.mul_mod q r 4
          rw [← hr, hm, hq1] at hmul
          omega
        rcases ih r hr_lt hr_mod with ⟨q', hq'_prime, hq'_dvd, hq'_mod⟩
        exact ⟨q', hq'_prime, dvd_trans hq'_dvd ⟨q, by rw [hr, Nat.mul_comm]⟩, hq'_mod⟩

/-- Wang's Type II witness modulus `4 * a * c * d - 1` (`a, c, d ≥ 1`) always has
at least one prime factor `q ≡ 3 (mod 4)`. -/
theorem wang_modulus_has_three_mod_four_prime_factor {a c d : ℕ}
    (ha : 0 < a) (hc : 0 < c) (hd : 0 < d) :
    ∃ q : ℕ, q.Prime ∧ q ∣ (4 * a * c * d - 1) ∧ q % 4 = 3 := by
  have hacd : 1 ≤ a * c * d := Nat.mul_pos (Nat.mul_pos ha hc) hd
  have hmod : (4 * a * c * d - 1) % 4 = 3 := by
    have h4 : 4 * (a * c * d) = 4 * a * c * d := by ring
    omega
  exact exists_prime_mod_four_eq_three_of_mod_four_eq_three _ hmod

/-- Any prime `q ≥ 11` is coprime to `840`. -/
theorem coprime_eightForty_of_prime_ge_eleven {q : ℕ} (hq : q.Prime) (hq11 : 11 ≤ q) :
    Nat.Coprime 840 q := by
  rw [Nat.coprime_comm]
  refine hq.coprime_iff_not_dvd.mpr ?_
  intro hdvd
  -- Factor 840 = 2^3 * 3 * 5 * 7: any prime dividing 840 is ≤ 7.
  have h1 : q ∣ 2 ^ 3 * (3 * 5 * 7) := by simpa [show 840 = 2 ^ 3 * (3 * 5 * 7) by norm_num] using hdvd
  rcases hq.dvd_mul.mp h1 with h2 | h357
  · have hq2 : q ∣ 2 := hq.dvd_of_dvd_pow h2
    have := Nat.le_of_dvd (by norm_num) hq2
    omega
  · rcases hq.dvd_mul.mp h357 with h35 | h7
    · rcases hq.dvd_mul.mp h35 with h3 | h5
      · have := Nat.le_of_dvd (by norm_num) h3; omega
      · have := Nat.le_of_dvd (by norm_num) h5; omega
    · have := Nat.le_of_dvd (by norm_num) h7; omega

/-- Helper: CRT combination for a list of pairwise distinct primes `≥ 11` against modulus `840`. -/
theorem crt_simultaneous_escape_mod_eightForty :
    ∀ L : List (ℕ × ℕ),
      (∀ p ∈ L, p.1.Prime ∧ 11 ≤ p.1) →
      (L.map Prod.fst).Nodup →
      ∃ M R : ℕ, 0 < M ∧ 840 ∣ M ∧ R % 840 = 1 ∧
        (∀ p ∈ L, p.1 ∣ M ∧ R % p.1 = p.2 % p.1) ∧
        (∀ q : ℕ, q.Prime → 11 ≤ q → q ∉ L.map Prod.fst → Nat.Coprime M q) := by
  intro L
  induction L with
  | nil =>
    intro _ _
    refine ⟨840, 1, by norm_num, dvd_refl 840, by norm_num, ?_, ?_⟩
    · intro p hp; simp at hp
    · intro q hq hq11 _; exact coprime_eightForty_of_prime_ge_eleven hq hq11
  | cons hd tl ih =>
    intro hmem hnodup
    rcases hd with ⟨q, r⟩
    have hq_mem : (q, r) ∈ (q, r) :: tl := by simp
    obtain ⟨hq_prime, hq11⟩ := hmem (q, r) hq_mem
    have htl_mem : ∀ p ∈ tl, p.1.Prime ∧ 11 ≤ p.1 := fun p hp => hmem p (by simp [hp])
    have hnodup_cons : q ∉ tl.map Prod.fst ∧ (tl.map Prod.fst).Nodup := by
      simpa using hnodup
    obtain ⟨M, R, hM_pos, h840_M, hR_840, htl_sat, hM_cop⟩ :=
      ih htl_mem hnodup_cons.2
    have hcop_Mq : Nat.Coprime M q := hM_cop q hq_prime hq11 hnodup_cons.1
    let crt := Nat.chineseRemainder hcop_Mq R r
    refine ⟨M * q, crt.1, Nat.mul_pos hM_pos hq_prime.pos,
      dvd_mul_of_dvd_left h840_M q, ?_, ?_, ?_⟩
    · have hmod_M : crt.1 ≡ R [MOD M] := crt.2.1
      have hmod_840 : crt.1 ≡ R [MOD 840] := hmod_M.of_dvd h840_M
      change crt.1 % 840 = 1
      rw [Nat.ModEq] at hmod_840
      rw [hmod_840, hR_840]
    · intro p hp
      simp at hp
      rcases hp with rfl | hp_tl
      · refine ⟨dvd_mul_left q M, ?_⟩
        exact crt.2.2
      · obtain ⟨hp_M, hp_R⟩ := htl_sat p hp_tl
        refine ⟨dvd_mul_of_dvd_left hp_M q, ?_⟩
        have hmod_M : crt.1 ≡ R [MOD M] := crt.2.1
        have hmod_p : crt.1 ≡ R [MOD p.1] := hmod_M.of_dvd hp_M
        rw [Nat.ModEq] at hmod_p
        rw [hmod_p, hp_R]
    · intro q' hq' hq'11 hq'_notin
      have hq'_ne : q' ≠ q ∧ q' ∉ tl.map Prod.fst := by
        simpa [not_or] using hq'_notin
      have hcop_M : Nat.Coprime M q' := hM_cop q' hq' hq'11 hq'_ne.2
      have hcop_q : Nat.Coprime q q' := by
        rw [Nat.coprime_comm]
        exact (hq'.coprime_iff_not_dvd.mpr fun h => by
          have heq : q' = q := ((hq_prime.dvd_iff_eq hq'.ne_one).mp h).symm
          exact hq'_ne.1 heq)
      exact hcop_M.mul_left hcop_q

/-- Infinite arithmetic progression simultaneously avoiding any finite list of
prime-modulus obstructions while remaining `≡ 1 (mod 840)`. -/
theorem infinite_progression_avoids_finite_prime_obstructions
    (L : List (ℕ × ℕ))
    (hmem : ∀ p ∈ L, p.1.Prime ∧ 11 ≤ p.1)
    (hnodup : (L.map Prod.fst).Nodup) :
    ∃ M R : ℕ, 0 < M ∧ ∀ k : ℕ,
      (R + M * k) % 840 = 1 ∧
      ∀ p ∈ L, (R + M * k) % p.1 = p.2 % p.1 := by
  obtain ⟨M, R, hM_pos, h840_M, hR_840, hL_sat, _⟩ :=
    crt_simultaneous_escape_mod_eightForty L hmem hnodup
  refine ⟨M, R, hM_pos, fun k => ⟨?_, ?_⟩⟩
  · rcases h840_M with ⟨t, rfl⟩
    rw [show R + 840 * t * k = R + 840 * (t * k) by ring, Nat.add_mul_mod_self_left, hR_840]
  · intro p hp
    obtain ⟨hp_M, hp_R⟩ := hL_sat p hp
    rcases hp_M with ⟨t, ht⟩
    rw [ht, show R + p.1 * t * k = R + p.1 * (t * k) by ring, Nat.add_mul_mod_self_left, hp_R]

end TruthMines.ErdosStrausConjecture
