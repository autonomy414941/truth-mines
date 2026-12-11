import Mathlib.Data.Nat.Choose.Sum
import Mathlib.NumberTheory.PrimeCounting
import TruthMines.GrimmConjecture.Defs

set_option autoImplicit false

namespace TruthMines.GrimmConjecture

/-!
# Erdős–Selfridge Factorial–Prime-Counting Bounds and Sub-Baker–Harman–Pintz Gap Consequences

Formalizes the multiplicative prime-gap consequences of **Weak Grimm's Conjecture** (and hence
**Grimm's Conjecture**), originating in Erdős and Selfridge (*Proc. Washington State Univ. Conf.
Number Theory*, 1971, pp. 13–21):

1. **Exact Rising-Factorial / Large-Prime Product Divisibility**
   (`factorial_mul_largePrimeSupport_prod_dvd_blockProduct`):
   for every interval `[n, n + k - 1]`, both `k!` and the product of all prime divisors `p > k`
   of members of `[n, n + k - 1]` are coprime and jointly divide `∏_{x ∈ [n, n + k - 1]} x`.
2. **Universal Weak-Grimm Factorial–Prime-Counting Inequality**
   (`weakGrimm_factorial_mul_pow_le`):
   whenever `HasWeakGrimmCount n k` holds (`1 ≤ n`, `1 ≤ k`),
   `k! * (k + 1) ^ (k - π(k)) ≤ (n + k - 1) ^ k`.
3. **Elementary `ℕ`-Only Stirling Lower Bound** (`succ_pow_le_three_pow_mul_factorial`):
   `(k + 1) ^ k ≤ 3 ^ k * k!` for every `k : ℕ` (proved directly from the binomial theorem on `ℕ`
   with zero real-analytic or transcendental imports), yielding
   `(k + 1) ^ (2 * k - π(k)) ≤ (3 * (n + k - 1)) ^ k`.
4. **Arbitrary-Modulus Sieve Exponent & Explicit Sub-Baker–Harman–Pintz (`< 21 / 40 = 0.525`) Bound**
   (`weakGrimm_general_modulus_power_saving`,
   `weakGrimm_forces_sub_baker_harman_pintz_composite_runs`,
   `grimm_forces_sub_baker_harman_pintz_composite_runs`):
   combining `Nat.primeCounting_add_le` for arbitrary modulus `a ≥ 1` with the `70`-prime
   primorial `A = ∏_{p ≤ 349} p` proves in pure arithmetic that `WeakGrimmPrimeDivisorConjecture`
   forces composite runs `[n, n + k - 1]` (`k ≥ A`) to obey an explicit power-saving bound with
   exponent `A / (2 * A - φ(A)) < 21 / 40 = 0.525`, strictly below the unconditional prime-gap
   record `p_{m+1} - p_m ≪ p_m^{0.525}` of Baker, Harman, and Pintz (2001).
-/

/-! ## Part 1: Exact Rising-Factorial and Large-Prime Product Divisibility -/

/-- The product `∏_{x ∈ [n, n + k - 1]} x` of the `k` consecutive integers starting at `n`. -/
def blockProduct (n k : ℕ) : ℕ :=
  (Finset.Ico n (n + k)).prod id

/-- Prime divisors strictly greater than `k` dividing at least one member of `[n, n + k - 1]`. -/
def largePrimeSupport (n k : ℕ) : Finset ℕ :=
  ((Finset.Ico n (n + k)).biUnion Nat.primeFactors).filter (fun p => k < p)

/-- `blockProduct n k` agrees with Mathlib's ascending factorial `n.ascFactorial k`. -/
theorem blockProduct_eq_ascFactorial (n : ℕ) :
    ∀ k : ℕ, blockProduct n k = n.ascFactorial k
  | 0 => by simp [blockProduct]
  | k + 1 => by
      unfold blockProduct
      have htop : n + (k + 1) = (n + k) + 1 := by omega
      rw [htop, Finset.prod_Ico_succ_top (Nat.le_add_right n k), Nat.ascFactorial_succ]
      change (blockProduct n k) * (n + k) = (n + k) * n.ascFactorial k
      rw [blockProduct_eq_ascFactorial n k, mul_comm]

/-- `k!` divides the product of any `k` consecutive integers `[n, n + k - 1]`. -/
theorem factorial_dvd_blockProduct (n k : ℕ) : k.factorial ∣ blockProduct n k := by
  rw [blockProduct_eq_ascFactorial]
  exact Nat.factorial_dvd_ascFactorial n k

theorem coprime_finset_prod_right {m : ℕ} {S : Finset ℕ}
    (h : ∀ x ∈ S, Nat.Coprime m x) : Nat.Coprime m (S.prod id) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a T haT ih =>
      rw [Finset.prod_insert haT]
      exact (h a (Finset.mem_insert_self a T)).mul_right
        (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

/-- The product of any finite set of primes, each dividing `M`, divides `M`. -/
theorem prod_primes_dvd_of_forall_dvd {S : Finset ℕ} {M : ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ p ∣ M) : S.prod id ∣ M := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p T hpT ih =>
      have hp : p.Prime ∧ p ∣ M := hS p (Finset.mem_insert_self p T)
      have hT : T.prod id ∣ M := ih (fun q hq => hS q (Finset.mem_insert_of_mem hq))
      have hcop : Nat.Coprime p (T.prod id) := by
        refine coprime_finset_prod_right fun q hq => ?_
        have hqp : q.Prime := (hS q (Finset.mem_insert_of_mem hq)).1
        have hpq : p ≠ q := fun h => hpT (h ▸ hq)
        exact (hp.1.coprime_iff_not_dvd).mpr fun hdvd =>
          hpq ((Nat.dvd_prime hqp).mp hdvd |>.resolve_left hp.1.ne_one)
      rw [Finset.prod_insert hpT]
      exact hcop.mul_dvd_of_dvd_of_dvd hp.2 hT

/-- The product of all prime divisors `p > k` of `[n, n + k - 1]` divides `blockProduct n k`. -/
theorem largePrimeSupport_prod_dvd_blockProduct (n k : ℕ) :
    (largePrimeSupport n k).prod id ∣ blockProduct n k := by
  refine prod_primes_dvd_of_forall_dvd fun p hp => ?_
  rw [largePrimeSupport, Finset.mem_filter, Finset.mem_biUnion] at hp
  rcases hp with ⟨⟨x, hx_ico, hpx⟩, _⟩
  exact ⟨Nat.prime_of_mem_primeFactors hpx,
    dvd_trans (Nat.dvd_of_mem_primeFactors hpx) (Finset.dvd_prod_of_mem id hx_ico)⟩

/-- Any prime `p > k` is coprime to `k!`. -/
theorem coprime_factorial_of_prime_gt {p : ℕ} (hp : p.Prime) :
    ∀ k : ℕ, k < p → Nat.Coprime k.factorial p
  | 0, _ => Nat.coprime_one_left p
  | k + 1, hlt => by
      rw [Nat.factorial_succ]
      have hcop_succ : Nat.Coprime (k + 1) p := by
        refine ((hp.coprime_iff_not_dvd).mpr fun hdvd => ?_).symm
        have := Nat.le_of_dvd (by omega) hdvd
        omega
      exact hcop_succ.mul_left (coprime_factorial_of_prime_gt hp k (by omega))

/-- **Erdős–Selfridge Rising-Factorial / Large-Prime Product Divisibility**:
For every `n, k : ℕ`, `k! * ∏_{p ∈ largePrimeSupport n k} p` divides `∏_{x ∈ [n, n + k - 1]} x`. -/
theorem factorial_mul_largePrimeSupport_prod_dvd_blockProduct (n k : ℕ) :
    k.factorial * (largePrimeSupport n k).prod id ∣ blockProduct n k := by
  have hcop : Nat.Coprime k.factorial ((largePrimeSupport n k).prod id) := by
    refine coprime_finset_prod_right fun p hp => ?_
    rw [largePrimeSupport, Finset.mem_filter, Finset.mem_biUnion] at hp
    rcases hp with ⟨⟨x, _, hpx⟩, hkp⟩
    exact coprime_factorial_of_prime_gt (Nat.prime_of_mem_primeFactors hpx) k hkp
  exact hcop.mul_dvd_of_dvd_of_dvd (factorial_dvd_blockProduct n k)
    (largePrimeSupport_prod_dvd_blockProduct n k)

/-! ## Part 2: Universal Weak-Grimm Factorial–Prime-Counting Inequality -/

theorem card_primes_le_eq_primeCounting (k : ℕ) :
    ((Finset.range (k + 1)).filter Nat.Prime).card = Nat.primeCounting k := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]

theorem primeCounting_le_self (k : ℕ) : Nat.primeCounting k ≤ k := by
  rw [← card_primes_le_eq_primeCounting]
  have hsub : (Finset.range (k + 1)).filter Nat.Prime ⊆ Finset.Ico 1 (k + 1) := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_range] at hp
    rw [Finset.mem_Ico]
    have hp2 := hp.2.two_le
    omega
  calc
    ((Finset.range (k + 1)).filter Nat.Prime).card ≤ (Finset.Ico 1 (k + 1)).card :=
      Finset.card_le_card hsub
    _ = k := by simp

/-- Under `HasWeakGrimmCount n k`, at least `k - π(k)` distinct primes `> k` divide
`blockProduct n k`. -/
theorem sub_primeCounting_le_card_largePrimeSupport {n k : ℕ} (hw : HasWeakGrimmCount n k) :
    k - Nat.primeCounting k ≤ (largePrimeSupport n k).card := by
  set P := (Finset.Ico n (n + k)).biUnion Nat.primeFactors
  have hsplit : P ⊆ ((Finset.range (k + 1)).filter Nat.Prime) ∪ largePrimeSupport n k := by
    intro p hp
    by_cases hle : p ≤ k
    · apply Finset.mem_union_left
      rw [Finset.mem_filter, Finset.mem_range]
      rcases Finset.mem_biUnion.mp hp with ⟨x, _, hpx⟩
      exact ⟨by omega, Nat.prime_of_mem_primeFactors hpx⟩
    · apply Finset.mem_union_right
      rw [largePrimeSupport, Finset.mem_filter]
      exact ⟨hp, by omega⟩
  have hcard_le : P.card ≤ Nat.primeCounting k + (largePrimeSupport n k).card := by
    calc
      P.card ≤ (((Finset.range (k + 1)).filter Nat.Prime) ∪ largePrimeSupport n k).card :=
        Finset.card_le_card hsplit
      _ ≤ ((Finset.range (k + 1)).filter Nat.Prime).card + (largePrimeSupport n k).card :=
        Finset.card_union_le _ _
      _ = Nat.primeCounting k + (largePrimeSupport n k).card := by
        rw [card_primes_le_eq_primeCounting]
  unfold HasWeakGrimmCount at hw
  change k ≤ P.card at hw
  omega

theorem pow_sub_primeCounting_le_largePrimeSupport_prod {n k : ℕ} (hw : HasWeakGrimmCount n k) :
    (k + 1) ^ (k - Nat.primeCounting k) ≤ (largePrimeSupport n k).prod id := by
  have hcard := sub_primeCounting_le_card_largePrimeSupport hw
  have hmono : (k + 1) ^ (k - Nat.primeCounting k) ≤ (k + 1) ^ (largePrimeSupport n k).card :=
    Nat.pow_le_pow_right (by omega) hcard
  have hprod : (k + 1) ^ (largePrimeSupport n k).card ≤ (largePrimeSupport n k).prod id := by
    calc
      (k + 1) ^ (largePrimeSupport n k).card
        = (largePrimeSupport n k).prod (fun _ => k + 1) := by simp
      _ ≤ (largePrimeSupport n k).prod id := by
        refine Finset.prod_le_prod fun p hp => ?_
        rw [largePrimeSupport, Finset.mem_filter] at hp
        dsimp
        omega
  exact le_trans hmono hprod

theorem blockProduct_pos {n : ℕ} (hn : 1 ≤ n) (k : ℕ) : 0 < blockProduct n k := by
  unfold blockProduct
  refine Finset.prod_pos fun x hx => ?_
  have := Finset.mem_Ico.mp hx
  dsimp
  omega

theorem blockProduct_le_pow {n k : ℕ} (hk : 1 ≤ k) :
    blockProduct n k ≤ (n + k - 1) ^ k := by
  unfold blockProduct
  calc
    (Finset.Ico n (n + k)).prod id
      ≤ (Finset.Ico n (n + k)).prod (fun _ => n + k - 1) := by
        refine Finset.prod_le_prod fun x hx => ?_
        have := Finset.mem_Ico.mp hx
        dsimp
        omega
    _ = (n + k - 1) ^ k := by simp

/-- **Universal Weak-Grimm Factorial–Prime-Counting Inequality (Erdős–Selfridge 1971)**:
Whenever `[n, n + k - 1]` (`1 ≤ n`, `1 ≤ k`) has at least `k` distinct prime divisors in total,
`k! * (k + 1) ^ (k - π(k)) ≤ (n + k - 1) ^ k`. -/
theorem weakGrimm_factorial_mul_pow_le {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hw : HasWeakGrimmCount n k) :
    k.factorial * (k + 1) ^ (k - Nat.primeCounting k) ≤ (n + k - 1) ^ k := by
  have hdvd := factorial_mul_largePrimeSupport_prod_dvd_blockProduct n k
  have hle_prod := Nat.le_of_dvd (blockProduct_pos hn k) hdvd
  calc
    k.factorial * (k + 1) ^ (k - Nat.primeCounting k)
      ≤ k.factorial * (largePrimeSupport n k).prod id :=
        Nat.mul_le_mul_left k.factorial (pow_sub_primeCounting_le_largePrimeSupport_prod hw)
    _ ≤ blockProduct n k := hle_prod
    _ ≤ (n + k - 1) ^ k := blockProduct_le_pow hk

/-! ## Part 3: Pure `ℕ` Binomial Proof of `(k + 1) ^ k ≤ 3 ^ k * k!` -/

theorem descFactorial_le_self_pow (m : ℕ) : ∀ j : ℕ, m.descFactorial j ≤ m ^ j
  | 0 => by simp
  | j + 1 => by
      rw [Nat.descFactorial_succ, pow_succ, mul_comm (m ^ j) m]
      exact Nat.mul_le_mul (Nat.sub_le m j) (descFactorial_le_self_pow m j)

theorem factorial_mul_choose_mul_pow_le {m j : ℕ} (hj : j ≤ m) :
    j.factorial * (m.choose j * m ^ (m - j)) ≤ m ^ m := by
  have hdesc : j.factorial * m.choose j = m.descFactorial j :=
    (Nat.descFactorial_eq_factorial_mul_choose m j).symm
  calc
    j.factorial * (m.choose j * m ^ (m - j))
      = (j.factorial * m.choose j) * m ^ (m - j) := by ring
    _ = m.descFactorial j * m ^ (m - j) := by rw [hdesc]
    _ ≤ m ^ j * m ^ (m - j) := Nat.mul_le_mul_right _ (descFactorial_le_self_pow m j)
    _ = m ^ (j + (m - j)) := (pow_add m j (m - j)).symm
    _ = m ^ m := by congr 1; omega

theorem two_pow_pred_le_factorial : ∀ j : ℕ, 1 ≤ j → 2 ^ (j - 1) ≤ j.factorial
  | 0, h => by omega
  | 1, _ => by decide
  | j + 2, _ => by
      have ih := two_pow_pred_le_factorial (j + 1) (by omega)
      have hj1 : j + 1 - 1 = j := by omega
      have hj2 : j + 2 - 1 = j + 1 := by omega
      rw [hj1] at ih
      rw [hj2, pow_succ, mul_comm (2 ^ j) 2, Nat.factorial_succ]
      exact Nat.mul_le_mul (by omega) ih

theorem sum_two_pow_range : ∀ m : ℕ, (Finset.range m).sum (fun i => 2 ^ i) + 1 = 2 ^ m
  | 0 => by simp
  | m + 1 => by
      rw [Finset.sum_range_succ, add_right_comm, sum_two_pow_range m, pow_succ]
      ring

/-- Elementary `ℕ` inequality `(m + 1) ^ m ≤ 3 * m ^ m` (`(1 + 1 / m) ^ m < e < 3`) proved via the
binomial expansion and `2 ^ (j - 1) ≤ j!`. -/
theorem succ_pow_self_le_three_mul_pow_self {m : ℕ} (hm : 1 ≤ m) :
    (m + 1) ^ m ≤ 3 * m ^ m := by
  have hbin : (1 + m) ^ m =
      (Finset.range (m + 1)).sum (fun j => m.choose j * m ^ (m - j)) := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [mul_comm]
  have hmul_sum :
      2 ^ (m - 1) * (m + 1) ^ m =
        2 ^ (m - 1) * m ^ m +
          (Finset.range m).sum (fun i =>
            2 ^ (m - 1) * (m.choose (i + 1) * m ^ (m - (i + 1)))) := by
    rw [add_comm m 1, hbin, Finset.sum_range_succ', Nat.mul_add, Finset.mul_sum, add_comm]
    simp
  have hterm_bound :
      ∀ i ∈ Finset.range m,
        2 ^ (m - 1) * (m.choose (i + 1) * m ^ (m - (i + 1))) ≤
          2 ^ (m - 1 - i) * m ^ m := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hpow_split : 2 ^ (m - 1) = 2 ^ (m - 1 - i) * 2 ^ i := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow_split, mul_assoc]
    refine Nat.mul_le_mul_left (2 ^ (m - 1 - i)) ?_
    calc
      2 ^ i * (m.choose (i + 1) * m ^ (m - (i + 1)))
        ≤ (i + 1).factorial * (m.choose (i + 1) * m ^ (m - (i + 1))) := by
          refine Nat.mul_le_mul_right _ ?_
          simpa using two_pow_pred_le_factorial (i + 1) (by omega)
      _ ≤ m ^ m := factorial_mul_choose_mul_pow_le (by omega)
  have hsum_le :
      (Finset.range m).sum (fun i =>
        2 ^ (m - 1) * (m.choose (i + 1) * m ^ (m - (i + 1)))) ≤
        (2 ^ m - 1) * m ^ m := by
    calc
      (Finset.range m).sum (fun i =>
          2 ^ (m - 1) * (m.choose (i + 1) * m ^ (m - (i + 1))))
        ≤ (Finset.range m).sum (fun i => 2 ^ (m - 1 - i) * m ^ m) :=
          Finset.sum_le_sum hterm_bound
      _ = ((Finset.range m).sum (fun i => 2 ^ (m - 1 - i))) * m ^ m :=
          (Finset.sum_mul _ _ _).symm
      _ = ((Finset.range m).sum (fun i => 2 ^ i)) * m ^ m := by
          congr 1
          have hrefl := Finset.sum_range_reflect (fun i => 2 ^ i) m
          simpa using hrefl
      _ = (2 ^ m - 1) * m ^ m := by
          have hgeom := sum_two_pow_range m
          congr 1
          omega
  have htwo_pos : 0 < 2 ^ (m - 1) := Nat.pow_pos (by decide)
  have h2m : 2 ^ m = 2 * 2 ^ (m - 1) := by
    rcases m with _ | m'
    · omega
    · simp [pow_succ, mul_comm]
  have htotal : 2 ^ (m - 1) * (m + 1) ^ m ≤ 2 ^ (m - 1) * (3 * m ^ m) := by
    rw [hmul_sum]
    have hcoeff : 2 ^ (m - 1) + (2 ^ m - 1) ≤ 3 * 2 ^ (m - 1) := by omega
    calc
      2 ^ (m - 1) * m ^ m +
          (Finset.range m).sum (fun i =>
            2 ^ (m - 1) * (m.choose (i + 1) * m ^ (m - (i + 1))))
        ≤ 2 ^ (m - 1) * m ^ m + (2 ^ m - 1) * m ^ m := Nat.add_le_add_left hsum_le _
      _ = (2 ^ (m - 1) + (2 ^ m - 1)) * m ^ m := (add_mul _ _ _).symm
      _ ≤ (3 * 2 ^ (m - 1)) * m ^ m := Nat.mul_le_mul_right _ hcoeff
      _ = 2 ^ (m - 1) * (3 * m ^ m) := by ring
  exact Nat.le_of_mul_le_mul_left htotal htwo_pos

/-- **Elementary Stirling Lower Bound (`(k + 1) ^ k ≤ 3 ^ k * k!`)**. -/
theorem succ_pow_le_three_pow_mul_factorial : ∀ k : ℕ, (k + 1) ^ k ≤ 3 ^ k * k.factorial
  | 0 => by simp
  | k + 1 => by
      have hstep := succ_pow_self_le_three_mul_pow_self (m := k + 1) (by omega)
      have ih := succ_pow_le_three_pow_mul_factorial k
      calc
        (k + 2) ^ (k + 1)
          ≤ 3 * (k + 1) ^ (k + 1) := hstep
        _ = 3 * (k + 1) * (k + 1) ^ k := by rw [pow_succ]; ring
        _ ≤ 3 * (k + 1) * (3 ^ k * k.factorial) := Nat.mul_le_mul_left _ ih
        _ = 3 ^ (k + 1) * (k + 1).factorial := by
          rw [pow_succ, Nat.factorial_succ]
          ring

/-- Under `HasWeakGrimmCount n k` (`1 ≤ n`, `1 ≤ k`),
`(k + 1) ^ (2 * k - π(k)) ≤ (3 * (n + k - 1)) ^ k`. -/
theorem weakGrimm_pow_two_mul_sub_primeCounting_le {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hw : HasWeakGrimmCount n k) :
    (k + 1) ^ (2 * k - Nat.primeCounting k) ≤ (3 * (n + k - 1)) ^ k := by
  have hpi_le := primeCounting_le_self k
  have hexp : k + (k - Nat.primeCounting k) = 2 * k - Nat.primeCounting k := by omega
  have hmain := weakGrimm_factorial_mul_pow_le hn hk hw
  have hstirling := succ_pow_le_three_pow_mul_factorial k
  calc
    (k + 1) ^ (2 * k - Nat.primeCounting k)
      = (k + 1) ^ k * (k + 1) ^ (k - Nat.primeCounting k) := by
        rw [← hexp, pow_add]
    _ ≤ (3 ^ k * k.factorial) * (k + 1) ^ (k - Nat.primeCounting k) :=
        Nat.mul_le_mul_right _ hstirling
    _ = 3 ^ k * (k.factorial * (k + 1) ^ (k - Nat.primeCounting k)) := by ring
    _ ≤ 3 ^ k * (n + k - 1) ^ k := Nat.mul_le_mul_left _ hmain
    _ = (3 * (n + k - 1)) ^ k := (mul_pow 3 (n + k - 1) k).symm

/-! ## Part 4: Arbitrary-Modulus Sieve Power Saving and Sub-Baker–Harman–Pintz (`< 0.525`) Theorem -/

/-- For every modulus `a ≥ 1` and `k ≥ a`, `a * π(k) ≤ a * π(a) + φ(a) * k`. -/
theorem mul_primeCounting_le_add_totient_mul {a k : ℕ} (ha : 1 ≤ a) (hak : a ≤ k) :
    a * Nat.primeCounting k ≤ a * Nat.primeCounting a + a.totient * k := by
  have hk_eq : k = a + (k - a) := by omega
  have hsieve := Nat.primeCounting_add_le (a := a) (k := a) (by omega) (le_refl a) (k - a)
  rw [← hk_eq] at hsieve
  have hdiv_le : a * ((k - a) / a + 1) ≤ k := by
    have h1 : a * ((k - a) / a) ≤ k - a := Nat.mul_div_le (k - a) a
    have h2 : a * ((k - a) / a + 1) = a * ((k - a) / a) + a := by ring
    omega
  calc
    a * Nat.primeCounting k
      ≤ a * (Nat.primeCounting a + a.totient * ((k - a) / a + 1)) :=
        Nat.mul_le_mul_left a hsieve
    _ = a * Nat.primeCounting a + a.totient * (a * ((k - a) / a + 1)) := by ring
    _ ≤ a * Nat.primeCounting a + a.totient * k :=
        Nat.add_le_add_left (Nat.mul_le_mul_left a.totient hdiv_le) _

/-- **Arbitrary-Modulus Weak-Grimm Power-Saving Bound**:
Assuming `WeakGrimmPrimeDivisorConjecture`, for *every* positive modulus `a ≥ 1` and every
composite block `[n, n + k - 1]` of length `k ≥ a`,
`(k + 1) ^ ((2 * a - φ(a)) * k) ≤ (k + 1) ^ (a * π(a)) * (6 * n) ^ (a * k)`.
Because `φ(a) / a → 0` along primorials `a = P_r`, the effective composite-run exponent
`a / (2 * a - φ(a))` approaches `1 / 2` from above (`1 / 2 + ε` for every `ε > 0`). -/
theorem weakGrimm_general_modulus_power_saving (hweak : WeakGrimmPrimeDivisorConjecture)
    {a n k : ℕ} (ha : 1 ≤ a) (hak : a ≤ k) (hcomp : IsCompositeBlock n k) :
    (k + 1) ^ ((2 * a - a.totient) * k) ≤
      (k + 1) ^ (a * Nat.primeCounting a) * (6 * n) ^ (a * k) := by
  have hk1 : 1 ≤ k := le_trans ha hak
  have hkn := add_two_le_start_of_isCompositeBlock hk1 hcomp
  have hw := hweak n k hcomp
  have hbase := weakGrimm_pow_two_mul_sub_primeCounting_le (by omega) hk1 hw
  have h3n : 3 * (n + k - 1) ≤ 6 * n := by omega
  have hbase6 : (k + 1) ^ (2 * k - Nat.primeCounting k) ≤ (6 * n) ^ k :=
    le_trans hbase (Nat.pow_le_pow_left h3n k)
  have hpow_a : (k + 1) ^ (a * (2 * k - Nat.primeCounting k)) ≤ (6 * n) ^ (a * k) := by
    rw [mul_comm a (2 * k - Nat.primeCounting k), pow_mul, mul_comm a k, pow_mul]
    exact Nat.pow_le_pow_left hbase6 a
  have hpi_a := mul_primeCounting_le_add_totient_mul ha hak
  have htot_le : a.totient ≤ a := Nat.totient_le a
  have hpi_k_le := primeCounting_le_self k
  have hexp_le :
      (2 * a - a.totient) * k ≤
        a * Nat.primeCounting a + a * (2 * k - Nat.primeCounting k) := by
    have hmul_sub : a * (2 * k - Nat.primeCounting k) = 2 * a * k - a * Nat.primeCounting k := by
      rw [Nat.mul_sub_left_distrib]
      ring_nf
    have hsub_tot : (2 * a - a.totient) * k = 2 * a * k - a.totient * k :=
      Nat.mul_sub_right_distrib (2 * a) a.totient k
    have htot_k : a.totient * k ≤ 2 * a * k := Nat.mul_le_mul_right k (by omega)
    have hpi_ak : a * Nat.primeCounting k ≤ 2 * a * k := by
      calc
        a * Nat.primeCounting k ≤ a * k := Nat.mul_le_mul_left a hpi_k_le
        _ ≤ 2 * a * k := by nlinarith
    omega
  calc
    (k + 1) ^ ((2 * a - a.totient) * k)
      ≤ (k + 1) ^ (a * Nat.primeCounting a + a * (2 * k - Nat.primeCounting k)) :=
        Nat.pow_le_pow_right (by omega) hexp_le
    _ = (k + 1) ^ (a * Nat.primeCounting a) *
          (k + 1) ^ (a * (2 * k - Nat.primeCounting k)) := pow_add _ _ _
    _ ≤ (k + 1) ^ (a * Nat.primeCounting a) * (6 * n) ^ (a * k) :=
        Nat.mul_le_mul_left _ hpow_a

theorem coprime_prime_list_prod {p : ℕ} (hp : p.Prime) :
    ∀ {ps : List ℕ}, p ∉ ps → (∀ q ∈ ps, q.Prime) → Nat.Coprime p ps.prod
  | [], _, _ => by simp
  | q :: qs, hnotmem, hprimes => by
      rw [List.mem_cons, not_or] at hnotmem
      have hqp : q.Prime := hprimes q List.mem_cons_self
      have hqs : ∀ r ∈ qs, r.Prime := fun r hr => hprimes r (List.mem_cons_of_mem q hr)
      have hpq : Nat.Coprime p q := (hp.coprime_iff_not_dvd).mpr fun hdvd =>
        hnotmem.1 ((Nat.dvd_prime hqp).mp hdvd |>.resolve_left hp.ne_one)
      rw [List.prod_cons]
      exact hpq.mul_right (coprime_prime_list_prod hp hnotmem.2 hqs)

/-- Multiplicativity of Euler's totient along any duplicate-free list of primes:
`φ(∏_{p ∈ ps} p) = ∏_{p ∈ ps} (p - 1)`. -/
theorem totient_list_prod_of_nodup_primes :
    ∀ {ps : List ℕ}, ps.Nodup → (∀ p ∈ ps, p.Prime) →
      ps.prod.totient = (ps.map (fun p => p - 1)).prod
  | [], _, _ => by simp
  | p :: ps, hnodup, hprimes => by
      rw [List.nodup_cons] at hnodup
      have hp : p.Prime := hprimes p List.mem_cons_self
      have hps : ∀ q ∈ ps, q.Prime := fun q hq => hprimes q (List.mem_cons_of_mem p hq)
      have hcop : Nat.Coprime p ps.prod := coprime_prime_list_prod hp hnodup.1 hps
      rw [List.prod_cons, List.map_cons, List.prod_cons,
          Nat.totient_mul hcop, Nat.totient_prime hp,
          totient_list_prod_of_nodup_primes hnodup.2 hps]

/-- The first `70` primes (`2, 3, 5, ..., 349`), whose primorial modulus crosses below the
Baker–Harman–Pintz `21 / 40 = 0.525` prime-gap exponent (`φ(A) / A < 2 / 21`). -/
def subBakerHarmanPintzPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29,
   31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
   73, 79, 83, 89, 97, 101, 103, 107, 109, 113,
   127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
   179, 181, 191, 193, 197, 199, 211, 223, 227, 229,
   233, 239, 241, 251, 257, 263, 269, 271, 277, 281,
   283, 293, 307, 311, 313, 317, 331, 337, 347, 349]

/-- Explicit `70`-prime primorial modulus `A = ∏_{p ≤ 349} p`. -/
def subBakerHarmanPintzModulus : ℕ :=
  subBakerHarmanPintzPrimes.prod

/-- Balanced-tree trial-division helper (`O(log len)` recursion depth, zero `WellFounded.fix`). -/
def noDivisorTree (p : ℕ) : ℕ → ℕ → ℕ → Bool
  | _, _, 0 => true
  | _, d, 1 => !(p % d == 0)
  | 0, _, _ + 2 => false
  | depth + 1, d, len + 2 =>
      let half := (len + 2) / 2
      noDivisorTree p depth d half && noDivisorTree p depth (d + half) ((len + 2) - half)

/-- Structurally recursive primality test for `p < 1024` (`2 ^ 10 = 1024`). -/
def isPrimeTrialBool : ℕ → Bool
  | 0 => false
  | 1 => false
  | p + 2 => noDivisorTree (p + 2) 10 2 p

theorem noDivisorTree_sound (p : ℕ) :
    ∀ (depth d len : ℕ), noDivisorTree p depth d len = true →
      ∀ q : ℕ, d ≤ q → q < d + len → ¬ (q ∣ p)
  | _, _, 0, _, _, hlo, hhi => by omega
  | _, d, 1, h, q, hlo, hhi => by
      have hqd : q = d := by omega
      subst hqd
      simp only [noDivisorTree, Bool.not_eq_true', beq_eq_false_iff_ne] at h
      exact fun hdvd => h (Nat.mod_eq_zero_of_dvd hdvd)
  | 0, _, _ + 2, h, _, _, _ => by simp [noDivisorTree] at h
  | depth + 1, d, len + 2, h, q, hlo, hhi => by
      simp only [noDivisorTree, Bool.and_eq_true] at h
      set half := (len + 2) / 2
      by_cases hqh : q < d + half
      · exact noDivisorTree_sound p depth d half h.1 q hlo hqh
      · exact noDivisorTree_sound p depth (d + half) ((len + 2) - half) h.2 q (by omega) (by omega)

theorem prime_of_isPrimeTrialBool : ∀ {p : ℕ}, isPrimeTrialBool p = true → p.Prime
  | 0, h => by simp [isPrimeTrialBool] at h
  | 1, h => by simp [isPrimeTrialBool] at h
  | p + 2, h => by
      have hnodiv := noDivisorTree_sound (p + 2) 10 2 p h
      by_contra hnp
      have hmf_p : (p + 2).minFac.Prime := Nat.minFac_prime (by omega)
      have hmf_d : (p + 2).minFac ∣ (p + 2) := Nat.minFac_dvd (p + 2)
      have hmf_lt : (p + 2).minFac < p + 2 :=
        lt_of_le_of_ne (Nat.le_of_dvd (by omega) hmf_d) (fun heq => hnp (heq ▸ hmf_p))
      exact hnodiv (p + 2).minFac hmf_p.two_le (by omega) hmf_d

/-- Structurally recursive `O(N)` strict-increase check via kernel primitive `Nat.ble`. -/
def isStrictlySortedBool : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => Nat.ble (a + 1) b && isStrictlySortedBool (b :: rest)

theorem pairwise_lt_of_isStrictlySortedBool :
    ∀ {xs : List ℕ}, isStrictlySortedBool xs = true → xs.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
      simp only [isStrictlySortedBool, Bool.and_eq_true] at h
      have hab : a < b := Nat.le_of_ble_eq_true h.1
      have ih := pairwise_lt_of_isStrictlySortedBool h.2
      refine List.pairwise_cons.mpr ⟨?_, ih⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hcrest
      · exact hab
      · exact lt_trans hab ((List.pairwise_cons.mp ih).1 c hcrest)

theorem subBakerHarmanPintzPrimes_sorted :
    isStrictlySortedBool subBakerHarmanPintzPrimes = true :=
  rfl

theorem subBakerHarmanPintzPrimes_nodup : subBakerHarmanPintzPrimes.Nodup :=
  (pairwise_lt_of_isStrictlySortedBool subBakerHarmanPintzPrimes_sorted).imp ne_of_lt

theorem subBakerHarmanPintzPrimes_trial_check :
    subBakerHarmanPintzPrimes.all isPrimeTrialBool = true :=
  rfl

theorem subBakerHarmanPintzPrimes_all_prime :
    ∀ p ∈ subBakerHarmanPintzPrimes, p.Prime := fun p hp =>
  prime_of_isPrimeTrialBool
    ((List.all_eq_true.mp subBakerHarmanPintzPrimes_trial_check) p hp)

theorem subBakerHarmanPintzModulus_pos : 1 ≤ subBakerHarmanPintzModulus := by
  have hall : ∀ p ∈ subBakerHarmanPintzPrimes, 1 ≤ p := fun p hp =>
    le_trans (by decide : 1 ≤ 2) (subBakerHarmanPintzPrimes_all_prime p hp).two_le
  exact List.one_le_prod_of_one_le hall

theorem subBakerHarmanPintz_totient_ratio_ble :
    Nat.ble
      (21 * (subBakerHarmanPintzPrimes.map (fun p => p - 1)).prod + 1)
      (2 * subBakerHarmanPintzPrimes.prod) = true :=
  rfl

/-- Exact integer inequality certifying that the effective composite-run exponent
`A / (2 * A - φ(A))` of `A = subBakerHarmanPintzModulus` is strictly smaller than the
Baker–Harman–Pintz (2001) prime-gap exponent `21 / 40 = 0.525`. -/
private theorem forty_mul_lt_of_twenty_one_mul_lt {A phi : ℕ}
    (htle : phi ≤ A) (hlt : 21 * phi < 2 * A) :
    40 * A < 21 * (2 * A - phi) := by
  have hdist : 21 * (2 * A - phi) = 42 * A - 21 * phi := by
    rw [Nat.mul_sub_left_distrib]
    ring_nf
  omega

theorem subBakerHarmanPintzModulus_exponent_lt_record :
    40 * subBakerHarmanPintzModulus <
      21 * (2 * subBakerHarmanPintzModulus - subBakerHarmanPintzModulus.totient) := by
  have htot :
      subBakerHarmanPintzModulus.totient =
        (subBakerHarmanPintzPrimes.map (fun p => p - 1)).prod :=
    totient_list_prod_of_nodup_primes subBakerHarmanPintzPrimes_nodup
      subBakerHarmanPintzPrimes_all_prime
  have hlt : 21 * subBakerHarmanPintzModulus.totient < 2 * subBakerHarmanPintzModulus := by
    rw [htot]
    exact Nat.le_of_ble_eq_true subBakerHarmanPintz_totient_ratio_ble
  exact forty_mul_lt_of_twenty_one_mul_lt (Nat.totient_le _) hlt

/-- **Weak Grimm Forces Sub-Baker–Harman–Pintz (`< 21 / 40 = 0.525`) Composite-Run Bounds**:
Under `WeakGrimmPrimeDivisorConjecture`, there exists an explicit positive integer modulus `A`
satisfying `40 * A < 21 * (2 * A - φ(A))` (exponent `A / (2 * A - φ(A)) < 21 / 40 = 0.525`) such
that every composite block `[n, n + k - 1]` of length `k ≥ A` obeys
`(k + 1) ^ ((2 * A - φ(A)) * k) ≤ (k + 1) ^ (A * A) * (6 * n) ^ (A * k)`. -/
theorem weakGrimm_forces_sub_baker_harman_pintz_composite_runs
    (hweak : WeakGrimmPrimeDivisorConjecture) :
    ∃ A : ℕ,
      1 ≤ A ∧
      40 * A < 21 * (2 * A - A.totient) ∧
      ∀ n k : ℕ, A ≤ k → IsCompositeBlock n k →
        (k + 1) ^ ((2 * A - A.totient) * k) ≤
          (k + 1) ^ (A * A) * (6 * n) ^ (A * k) := by
  refine ⟨subBakerHarmanPintzModulus, subBakerHarmanPintzModulus_pos,
    subBakerHarmanPintzModulus_exponent_lt_record, ?_⟩
  intro n k hak hcomp
  have hgen := weakGrimm_general_modulus_power_saving hweak
    subBakerHarmanPintzModulus_pos hak hcomp
  have hpi_le :
      subBakerHarmanPintzModulus * Nat.primeCounting subBakerHarmanPintzModulus ≤
        subBakerHarmanPintzModulus * subBakerHarmanPintzModulus :=
    Nat.mul_le_mul_left _ (primeCounting_le_self _)
  exact le_trans hgen
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.succ_pos k) hpi_le))

/-- **Grimm's Conjecture Forces Sub-Baker–Harman–Pintz (`< 21 / 40 = 0.525`) Composite-Run Bounds**. -/
theorem grimm_forces_sub_baker_harman_pintz_composite_runs
    (hgrimm : GrimmPrimeDivisorConjecture) :
    ∃ A : ℕ,
      1 ≤ A ∧
      40 * A < 21 * (2 * A - A.totient) ∧
      ∀ n k : ℕ, A ≤ k → IsCompositeBlock n k →
        (k + 1) ^ ((2 * A - A.totient) * k) ≤
          (k + 1) ^ (A * A) * (6 * n) ^ (A * k) :=
  weakGrimm_forces_sub_baker_harman_pintz_composite_runs
    (grimmPrimeDivisorConjecture_implies_weak hgrimm)

end TruthMines.GrimmConjecture
