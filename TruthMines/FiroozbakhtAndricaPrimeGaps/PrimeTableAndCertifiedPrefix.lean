import TruthMines.FiroozbakhtAndricaPrimeGaps.Defs
import Mathlib.Data.Nat.Prime.Basic

set_option autoImplicit false

/-!
# Pure-Kernel Certified Prime Table (`p_1 = 2` through `p_{169} = 1009`) and Prefix Verification

Implements a pure-`ℕ` trial-division primality checker `isPrimeBool` proved equivalent to
`Nat.Prime` (`isPrimeBool_eq_true_iff`), certifies the exact sequence of the first `169`
primes up to `p_{169} = 1009` (`nthPrime_one_sixty_nine`), and unconditionally verifies
by pure kernel reduction (`by rfl`):

- **Firoozbakht's Conjecture** for all `1 ≤ n ≤ 168` (`firoozbakht_verified_prefix`),
- **Andrica's Conjecture** for all `1 ≤ n ≤ 168` (`andrica_verified_prefix`),
- **Oppermann's Conjecture** for all `2 ≤ m ≤ 31` (`oppermann_verified_prefix`).
-/

namespace TruthMines.FiroozbakhtAndricaPrimeGaps

/-- Bounded trial-division helper: checks that no `d' ∈ [d, d + fuel)` with `d'^2 ≤ n` divides `n`. -/
def noDivisorSq (n d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
      if n < d * d then true
      else (n % d != 0) && noDivisorSq n (d + 1) fuel

/-- Pure-kernel Boolean primality test for `n : ℕ`. -/
def isPrimeBool (n : ℕ) : Bool :=
  decide (2 ≤ n) && noDivisorSq n 2 n

private theorem noDivisorSq_true_iff :
    ∀ (fuel n d : ℕ),
      noDivisorSq n d fuel = true ↔
        ∀ k : ℕ, k < fuel → (d + k) * (d + k) ≤ n → n % (d + k) ≠ 0
  | 0, _, _ => by simp [noDivisorSq]
  | fuel + 1, n, d => by
      simp only [noDivisorSq]
      by_cases hlt : n < d * d
      · simp only [hlt, ↓reduceIte, true_iff]
        intro k _ hsq
        have hgt : d * d ≤ (d + k) * (d + k) := Nat.mul_le_mul (by omega) (by omega)
        omega
      · simp only [hlt, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, ne_eq,
          noDivisorSq_true_iff fuel n (d + 1)]
        constructor
        · rintro ⟨hd0, hrest⟩ k hk hsq
          cases k with
          | zero => simpa using hd0
          | succ k' =>
              simpa [Nat.add_assoc, Nat.add_comm 1 k'] using
                hrest k' (by omega) (by simpa [Nat.add_assoc, Nat.add_comm 1 k'] using hsq)
        · intro hall
          refine ⟨hall 0 (by omega) (by simpa using not_lt.mp hlt), ?_⟩
          intro k' hk' hsq
          simpa [Nat.add_assoc, Nat.add_comm 1 k'] using
            hall (k' + 1) (by omega) (by simpa [Nat.add_assoc, Nat.add_comm 1 k'] using hsq)

/-- `isPrimeBool n = true` if and only if `Nat.Prime n`. -/
theorem isPrimeBool_eq_true_iff (n : ℕ) : isPrimeBool n = true ↔ Nat.Prime n := by
  simp only [isPrimeBool, Bool.and_eq_true, decide_eq_true_eq, noDivisorSq_true_iff]
  constructor
  · rintro ⟨hn2, hnodiv⟩
    by_contra hnot
    have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnot
    have hmin_p : Nat.Prime n.minFac := Nat.minFac_prime (by omega)
    have hmin2 : 2 ≤ n.minFac := hmin_p.two_le
    have hmin_lt : n.minFac - 2 < n := by
      have hle : n.minFac ≤ n := Nat.minFac_le (by omega)
      omega
    have hmod := hnodiv (n.minFac - 2) hmin_lt
      (by rw [show 2 + (n.minFac - 2) = n.minFac by omega]; simpa [sq] using hsq)
    rw [show 2 + (n.minFac - 2) = n.minFac by omega] at hmod
    exact hmod (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    intro k _ hsq hmod
    have hdvd : 2 + k ∣ n := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.eq_one_or_self_of_dvd (2 + k) hdvd with h1 | hself
    · omega
    · rw [hself] at hsq
      have h2 : 2 ≤ n := hp.two_le
      nlinarith

private def primesChunkAa : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]
private def primesChunkAb : List ℕ := [101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229]
private def primesChunkAc : List ℕ := [233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379]
private def primesChunkAd : List ℕ := [383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541]
private def primesChunkAe : List ℕ := [547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691]
private def primesChunkAf : List ℕ := [701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863]
private def primesChunkAg : List ℕ := [877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009]

/-- The exact list of all `169` primes `< 1010` (`p_1 = 2` through `p_{169} = 1009`). -/
def primesThousandNine : List ℕ :=
  primesChunkAa ++ primesChunkAb ++ primesChunkAc ++ primesChunkAd ++ primesChunkAe ++ primesChunkAf ++ primesChunkAg

/-- Linear-time verifier checking that `ps` lists precisely the primes in `[cur, cur + fuel)`. -/
def checkPrimeRange : ℕ → ℕ → List ℕ → Bool
  | _, 0, [] => true
  | _, 0, _ :: _ => false
  | cur, fuel + 1, [] => (!isPrimeBool cur) && checkPrimeRange (cur + 1) fuel []
  | cur, fuel + 1, p :: rest =>
      if cur == p then
        isPrimeBool cur && checkPrimeRange (cur + 1) fuel rest
      else
        (!isPrimeBool cur) && checkPrimeRange (cur + 1) fuel (p :: rest)

private theorem checkPrimeRange_spec :
    ∀ (fuel cur : ℕ) (ps : List ℕ),
      checkPrimeRange cur fuel ps = true →
      (∀ k : ℕ, k < ps.length → ps[k]? = some (nthPrimeZero (Nat.count Nat.Prime cur + k))) ∧
      Nat.count Nat.Prime (cur + fuel) = Nat.count Nat.Prime cur + ps.length
  | 0, _, [], _ => ⟨fun _ hk => by simp at hk, by simp⟩
  | 0, _, _ :: _, h => by simp [checkPrimeRange] at h
  | fuel + 1, cur, [], h => by
      simp only [checkPrimeRange, Bool.and_eq_true, Bool.not_eq_true'] at h
      have hnp : ¬Nat.Prime cur := by
        rw [← isPrimeBool_eq_true_iff, h.1]; decide
      rcases checkPrimeRange_spec fuel (cur + 1) [] h.2 with ⟨_, hcnt⟩
      refine ⟨fun _ hk => by simp at hk, ?_⟩
      rw [show cur + (fuel + 1) = (cur + 1) + fuel by omega, hcnt, Nat.count_succ]
      simp [hnp]
  | fuel + 1, cur, p :: rest, h => by
      simp only [checkPrimeRange] at h
      by_cases hcp : (cur == p) = true
      · simp only [hcp, ↓reduceIte, Bool.and_eq_true] at h
        have heq : cur = p := beq_iff_eq.mp hcp
        subst heq
        have hp : Nat.Prime cur := (isPrimeBool_eq_true_iff cur).mp h.1
        rcases checkPrimeRange_spec fuel (cur + 1) rest h.2 with ⟨hget, hcnt⟩
        have hcnt_succ : Nat.count Nat.Prime (cur + 1) = Nat.count Nat.Prime cur + 1 := by
          rw [Nat.count_succ]; simp [hp]
        refine ⟨?_, ?_⟩
        · intro k hk
          cases k with
          | zero =>
              simp only [List.getElem?_cons_zero, Nat.add_zero, Option.some.injEq]
              unfold nthPrimeZero
              exact (Nat.nth_count hp).symm
          | succ k' =>
              simp only [List.length_cons] at hk
              simp only [List.getElem?_cons_succ]
              rw [hget k' (by omega), hcnt_succ]
              congr 2
              omega
        · rw [show cur + (fuel + 1) = (cur + 1) + fuel by omega, hcnt, hcnt_succ, List.length_cons]
          omega
      · simp only [hcp, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at h
        have hnp : ¬Nat.Prime cur := by
          rw [← isPrimeBool_eq_true_iff, h.1]; decide
        rcases checkPrimeRange_spec fuel (cur + 1) (p :: rest) h.2 with ⟨hget, hcnt⟩
        have hcnt_succ : Nat.count Nat.Prime (cur + 1) = Nat.count Nat.Prime cur := by
          rw [Nat.count_succ]; simp [hnp]
        refine ⟨?_, ?_⟩
        · intro k hk
          rw [hget k hk, hcnt_succ]
        · rw [show cur + (fuel + 1) = (cur + 1) + fuel by omega, hcnt, hcnt_succ]

section
set_option maxRecDepth 8192

private theorem checkPrimeRange_thousand_nine :
    checkPrimeRange 0 1010 primesThousandNine = true := by rfl

theorem primesThousandNine_length : primesThousandNine.length = 169 := by rfl

theorem primesThousandNine_getElem? {k : ℕ} (hk : k < 169) :
    primesThousandNine[k]? = some (nthPrimeZero k) := by
  have hspec := (checkPrimeRange_spec 1010 0 primesThousandNine checkPrimeRange_thousand_nine).1
  have hk' : k < primesThousandNine.length := by rw [primesThousandNine_length]; exact hk
  simpa using hspec k hk'

/-- Exact certification that the `169`-th prime is `1009` (`p_{169} = 1009 ≥ 1000`). -/
theorem nthPrime_one_sixty_nine : nthPrime 169 = 1009 := by
  have h := primesThousandNine_getElem? (k := 168) (by omega)
  have hval : primesThousandNine[168]? = some 1009 := by rfl
  rw [hval, Option.some.injEq] at h
  exact h.symm

/-- Every prime `p_n` with `n ≥ 169` satisfies `1009 ≤ nthPrime n`. -/
theorem thousand_nine_le_nthPrime {n : ℕ} (hn : 169 ≤ n) : 1009 ≤ nthPrime n := by
  rw [← nthPrime_one_sixty_nine]
  rcases eq_or_lt_of_le hn with rfl | hlt
  · exact le_refl _
  · exact le_of_lt (nthPrime_strictMono (by omega) hlt)

/-- Checks `q^idx < p^(idx + 1)` across all adjacent pairs `(p, q)` in `ps` starting at `idx`. -/
def checkFiroozbakhtList : ℕ → List ℕ → Bool
  | _, [] => true
  | _, [_] => true
  | idx, p :: q :: rest =>
      decide (q ^ idx < p ^ (idx + 1)) && checkFiroozbakhtList (idx + 1) (q :: rest)

private theorem checkFiroozbakhtList_spec :
    ∀ (ps : List ℕ) (idx j : ℕ) (p q : ℕ),
      checkFiroozbakhtList idx ps = true →
      ps[j]? = some p →
      ps[j + 1]? = some q →
      q ^ (idx + j) < p ^ (idx + j + 1)
  | [], _, _, _, _, _, hp, _ => by simp at hp
  | [_], _, j, _, _, _, hp, hq => by
      cases j with
      | zero => simp at hq
      | succ _ => simp at hp
  | a :: b :: rest, idx, j, p, q, hchk, hp, hq => by
      simp only [checkFiroozbakhtList, Bool.and_eq_true, decide_eq_true_eq] at hchk
      cases j with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hp
          simp only [Nat.zero_add, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.some.injEq] at hq
          subst hp; subst hq
          simpa using hchk.1
      | succ j' =>
          simp only [List.getElem?_cons_succ] at hp hq
          have hrec := checkFiroozbakhtList_spec (b :: rest) (idx + 1) j' p q hchk.2 hp hq
          simpa [Nat.add_assoc, Nat.add_comm 1 j'] using hrec

/-- Unconditional verification of Firoozbakht's Conjecture for all `1 ≤ n ≤ 168`. -/
theorem firoozbakht_verified_prefix :
    ∀ n : ℕ, 1 ≤ n → n ≤ 168 →
      nthPrime (n + 1) ^ n < nthPrime n ^ (n + 1) ∧
      (nthPrime (n + 1) : ℝ) ^ (1 / ((n + 1 : ℕ) : ℝ)) <
        (nthPrime n : ℝ) ^ (1 / (n : ℝ)) := by
  have hchk : checkFiroozbakhtList 1 primesThousandNine = true := by rfl
  intro n hn1 hn168
  have hp := primesThousandNine_getElem? (k := n - 1) (by omega)
  have hq := primesThousandNine_getElem? (k := (n - 1) + 1) (by omega)
  have hnat := checkFiroozbakhtList_spec primesThousandNine 1 (n - 1) _ _ hchk hp hq
  rw [show 1 + (n - 1) = n by omega, show nthPrimeZero (n - 1) = nthPrime n by rfl,
    show nthPrimeZero (n - 1 + 1) = nthPrime (n + 1) by
      unfold nthPrime nthPrimeZero; congr 1; omega] at hnat
  exact ⟨hnat, (rpow_inv_lt_iff_pow_lt hn1).mpr hnat⟩

/-- Checks `(q - p - 1)^2 < 4 * p` across all adjacent pairs `(p, q)` in `ps`. -/
def checkAndricaList : List ℕ → Bool
  | [] => true
  | [_] => true
  | p :: q :: rest =>
      decide ((q - p - 1) ^ 2 < 4 * p) && checkAndricaList (q :: rest)

private theorem checkAndricaList_spec :
    ∀ (ps : List ℕ) (j : ℕ) (p q : ℕ),
      checkAndricaList ps = true →
      ps[j]? = some p →
      ps[j + 1]? = some q →
      (q - p - 1) ^ 2 < 4 * p
  | [], _, _, _, _, hp, _ => by simp at hp
  | [_], j, _, _, _, hp, hq => by
      cases j with
      | zero => simp at hq
      | succ _ => simp at hp
  | a :: b :: rest, j, p, q, hchk, hp, hq => by
      simp only [checkAndricaList, Bool.and_eq_true, decide_eq_true_eq] at hchk
      cases j with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hp
          simp only [Nat.zero_add, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.some.injEq] at hq
          subst hp; subst hq
          exact hchk.1
      | succ j' =>
          simp only [List.getElem?_cons_succ] at hp hq
          exact checkAndricaList_spec (b :: rest) j' p q hchk.2 hp hq

/-- Unconditional verification of Andrica's Conjecture for all `1 ≤ n ≤ 168`. -/
theorem andrica_verified_prefix :
    ∀ n : ℕ, 1 ≤ n → n ≤ 168 →
      Real.sqrt (nthPrime (n + 1) : ℝ) - Real.sqrt (nthPrime n : ℝ) < 1 := by
  have hchk : checkAndricaList primesThousandNine = true := by rfl
  intro n hn1 hn168
  rw [sqrt_sub_lt_one_iff_nat (nthPrime_lt_succ hn1)]
  have hp := primesThousandNine_getElem? (k := n - 1) (by omega)
  have hq := primesThousandNine_getElem? (k := (n - 1) + 1) (by omega)
  have hnat := checkAndricaList_spec primesThousandNine (n - 1) _ _ hchk hp hq
  rwa [show nthPrimeZero (n - 1) = nthPrime n by rfl,
    show nthPrimeZero (n - 1 + 1) = nthPrime (n + 1) by
      unfold nthPrime nthPrimeZero; congr 1; omega] at hnat

/-- Checks whether `(lo, lo + span]` contains at least one prime using `isPrimeBool`. -/
def existsPrimeBetweenBool (lo : ℕ) : ℕ → Bool
  | 0 => false
  | span + 1 => isPrimeBool (lo + 1) || existsPrimeBetweenBool (lo + 1) span

private theorem existsPrimeBetweenBool_true :
    ∀ (span lo : ℕ),
      existsPrimeBetweenBool lo span = true →
      ∃ p : ℕ, Nat.Prime p ∧ lo < p ∧ p ≤ lo + span
  | 0, _, h => by simp [existsPrimeBetweenBool] at h
  | span + 1, lo, h => by
      simp only [existsPrimeBetweenBool, Bool.or_eq_true] at h
      rcases h with hp | hrest
      · exact ⟨lo + 1, (isPrimeBool_eq_true_iff _).mp hp, by omega, by omega⟩
      · rcases existsPrimeBetweenBool_true span (lo + 1) hrest with ⟨p, hp, hlo, hhi⟩
        exact ⟨p, hp, by omega, by omega⟩

def checkOppermannPrefix : ℕ → ℕ → Bool
  | _, 0 => true
  | m, cnt + 1 =>
      existsPrimeBetweenBool (m * (m - 1)) (m - 1) &&
      existsPrimeBetweenBool (m * m) (m - 1) &&
      checkOppermannPrefix (m + 1) cnt

private theorem checkOppermannPrefix_spec :
    ∀ (cnt m k : ℕ),
      checkOppermannPrefix m cnt = true →
      k < cnt →
      (∃ p : ℕ, Nat.Prime p ∧ (m + k) * (m + k - 1) < p ∧ p < (m + k) ^ 2) ∧
      (∃ q : ℕ, Nat.Prime q ∧ (m + k) ^ 2 < q ∧ q < (m + k) * (m + k + 1))
  | 0, _, _, _, hk => by omega
  | cnt + 1, m, k, hchk, hk => by
      simp only [checkOppermannPrefix, Bool.and_eq_true] at hchk
      cases k with
      | zero =>
          simp only [Nat.add_zero]
          rcases existsPrimeBetweenBool_true (m - 1) (m * (m - 1)) hchk.1.1 with
            ⟨p, hp, hplo, hphi⟩
          rcases existsPrimeBetweenBool_true (m - 1) (m * m) hchk.1.2 with
            ⟨q, hq, hqlo, hqhi⟩
          refine ⟨⟨p, hp, hplo, ?_⟩, ⟨q, hq, by simpa [sq] using hqlo, ?_⟩⟩
          · by_cases hm0 : m = 0
            · subst hm0; simp at hplo hphi; omega
            · have hsq : m * (m - 1) + (m - 1) < m ^ 2 := by
                rcases Nat.exists_eq_add_of_le (by omega : 1 ≤ m) with ⟨t, rfl⟩
                have hsub : 1 + t - 1 = t := by omega
                rw [hsub]; nlinarith
              exact lt_of_le_of_lt hphi hsq
          · by_cases hm0 : m = 0
            · subst hm0; simp at hqlo hqhi; omega
            · have hmul : m * m + (m - 1) < m * (m + 1) := by
                rcases Nat.exists_eq_add_of_le (by omega : 1 ≤ m) with ⟨t, rfl⟩
                have hsub : 1 + t - 1 = t := by omega
                rw [hsub]; nlinarith
              exact lt_of_le_of_lt hqhi hmul
      | succ k' =>
          simpa [Nat.add_assoc, Nat.add_comm 1 k'] using
            checkOppermannPrefix_spec cnt (m + 1) k' hchk.2 (by omega)

/-- Unconditional verification of Oppermann's Conjecture for all `2 ≤ m ≤ 31`. -/
theorem oppermann_verified_prefix :
    ∀ m : ℕ, 2 ≤ m → m ≤ 31 →
      (∃ p : ℕ, Nat.Prime p ∧ m * (m - 1) < p ∧ p < m ^ 2) ∧
      (∃ q : ℕ, Nat.Prime q ∧ m ^ 2 < q ∧ q < m * (m + 1)) := by
  have hchk : checkOppermannPrefix 2 30 = true := by rfl
  intro m hm2 hm31
  simpa [show 2 + (m - 2) = m by omega] using
    checkOppermannPrefix_spec 30 2 (m - 2) hchk (by omega)

end

end TruthMines.FiroozbakhtAndricaPrimeGaps
