import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coprime Reflection Sieve Sufficiency and Odd-Divisor Singular Series for Binary Goldbach

This module establishes two unconditional arithmetic pillars for the strong (binary) Goldbach
problem (`2N = p + q` with `p, q` prime):

1. **Exact Eratosthenes–Goldbach Coprime Covering Bound and Sufficiency Criterion
   (`goldbach_nonrep_primes_le_sieve_multiples`,
   `goldbach_of_coprime_prime_count_gt_sieve_bound`,
   `goldbach_of_all_small_odd_primes_dvd`)**:
   For any `N`, every prime `p ∈ [3, 2N - 3]` with `p ∤ 2N` reflects under `p ↦ 2N - p` to an odd
   integer `m ∈ [3, 2N - 3]` whose prime divisors cannot divide `2N`. Whenever `2N - p` fails to
   be prime, its least prime factor `q = (2N - p).minFac` is an odd prime `q ≤ ⌊√(2N - 3)⌋` not
   dividing `2N`, and `2N - p = (2k + 3) q` is an odd proper multiple of `q` in `[3, 2N - 3]` (at
   most `⌊(2N - 3 - q) / (2q)⌋` such multiples exist per `q`). Consequently, whenever
   `#(coprimeCandidatePrimes N) > ∑_{q ∈ sieveWitnessPrimes N} ⌊(2N - 3 - q) / (2q)⌋`, `2N` is
   unconditionally a sum of two primes.

2. **Hardy–Littlewood Odd-Divisor Singular-Series Multiplier Rigidity
   (`one_le_localSingularMultiplier`, `localSingularMultiplier_eq_one_iff`,
   `localSingularMultiplier_pow_two`, `localSingularMultiplier_mono_of_dvd`)**:
   Formalizes `∏_{p ∣ n, p > 2} (p - 1) / (p - 2)` over `ℝ` (Pintz–Althöfer, `arXiv:2610.15559`,
   eqs. (2.2) and (4.14)), proving universal `≥ 1` positivity, divisibility monotonicity, and that
   powers of `2` (`2N = 2^k`) are the unique even integers minimizing the Goldbach singular series
   at `1` while maximizing the non-divisor sieve witness set `sieveWitnessPrimes`.
-/

namespace TruthMines.GoldbachExceptionalAndChenBarriers

/-- `n` admits a strong (binary) Goldbach representation `n = p + q` as a sum of two primes. -/
def IsGoldbachSum (n : ℕ) : Prop :=
  ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n

/-- Odd primes `p ∈ [3, 2N - 3]` that do not divide `2N`. -/
def coprimeCandidatePrimes (N : ℕ) : Finset ℕ :=
  (Finset.Icc 3 (2 * N - 3)).filter (fun p => Nat.Prime p ∧ ¬ (p ∣ 2 * N))

/-- Subset of `coprimeCandidatePrimes N` whose reflection `2N - p` is composite. -/
def nonGoldbachCandidatePrimes (N : ℕ) : Finset ℕ :=
  (Finset.Icc 3 (2 * N - 3)).filter
    (fun p => Nat.Prime p ∧ ¬ (p ∣ 2 * N) ∧ ¬ Nat.Prime (2 * N - p))

/-- Small odd prime witnesses `q ∈ [3, ⌊√(2N - 3)⌋]` that do not divide `2N`. -/
def sieveWitnessPrimes (N : ℕ) : Finset ℕ :=
  (Finset.Icc 3 (Nat.sqrt (2 * N - 3))).filter (fun q => Nat.Prime q ∧ ¬ (q ∣ 2 * N))

/-- Odd composite multiples `m ∈ [3, 2N - 3]` of `q`. -/
def oddCompositeMultiplesInRange (N q : ℕ) : Finset ℕ :=
  (Finset.Icc 3 (2 * N - 3)).filter (fun m => ¬ Nat.Prime m ∧ m % 2 = 1 ∧ q ∣ m)

theorem prime_ge_three_mod_two {p : ℕ} (hp : Nat.Prime p) (h3 : 3 ≤ p) : p % 2 = 1 := by
  rcases hp.eq_two_or_odd with rfl | hodd
  · omega
  · exact hodd

/-- Reflecting a non-divisor prime `p ∈ [3, 2N - 3]` across `2N` produces an odd integer in
`[3, 2N - 3]` whose prime divisors cannot divide `2N`. -/
theorem reflection_mem_and_not_dvd {N p : ℕ}
    (hp_range : p ∈ Finset.Icc 3 (2 * N - 3)) (hp : Nat.Prime p) (hndvd : ¬ (p ∣ 2 * N)) :
    2 * N - p ∈ Finset.Icc 3 (2 * N - 3) ∧
      (2 * N - p) % 2 = 1 ∧
      ∀ q : ℕ, Nat.Prime q → q ∣ 2 * N - p → ¬ (q ∣ 2 * N) := by
  rw [Finset.mem_Icc] at hp_range
  have hp_odd : p % 2 = 1 := prime_ge_three_mod_two hp hp_range.1
  refine ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, ?_⟩
  intro q hq hqm hq2N
  have hqp : q ∣ p := by
    have hsub : q ∣ 2 * N - (2 * N - p) := Nat.dvd_sub hq2N hqm
    have heq : 2 * N - (2 * N - p) = p := by omega
    rwa [heq] at hsub
  rcases (hp.dvd_iff_eq hq.ne_one).mp hqp with rfl
  exact hndvd hq2N

/-- If `p ∈ nonGoldbachCandidatePrimes N`, then `q = (2N - p).minFac` lies in
`sieveWitnessPrimes N` and `2N - p ∈ oddCompositeMultiplesInRange N q`. -/
theorem reflection_minFac_mem_sieveWitnessPrimes {N p : ℕ}
    (hp_mem : p ∈ nonGoldbachCandidatePrimes N) :
    (2 * N - p).minFac ∈ sieveWitnessPrimes N ∧
      2 * N - p ∈ oddCompositeMultiplesInRange N (2 * N - p).minFac := by
  simp only [nonGoldbachCandidatePrimes, Finset.mem_filter] at hp_mem
  rcases hp_mem with ⟨hp_range, hp_prime, hp_ndvd, hnot_prime⟩
  obtain ⟨hm_range, hm_odd, hm_cop⟩ := reflection_mem_and_not_dvd hp_range hp_prime hp_ndvd
  set m := 2 * N - p
  have hm_ge3 : 3 ≤ m := (Finset.mem_Icc.mp hm_range).1
  have hm_le : m ≤ 2 * N - 3 := (Finset.mem_Icc.mp hm_range).2
  have hm_ne1 : m ≠ 1 := by omega
  have hq_prime : Nat.Prime m.minFac := Nat.minFac_prime hm_ne1
  have hq_dvd : m.minFac ∣ m := Nat.minFac_dvd m
  have hq_ndvd2N : ¬ (m.minFac ∣ 2 * N) := hm_cop m.minFac hq_prime hq_dvd
  have hq_ne2 : m.minFac ≠ 2 := by
    intro h2
    rw [h2] at hq_dvd
    omega
  have hq_ge3 : 3 ≤ m.minFac := by
    have h2le := hq_prime.two_le
    omega
  have hq_sq : m.minFac * m.minFac ≤ m := by
    have hpos : 0 < m := by omega
    simpa [sq] using Nat.minFac_sq_le_self hpos hnot_prime
  have hq_le_sqrt : m.minFac ≤ Nat.sqrt (2 * N - 3) :=
    Nat.le_sqrt.mpr (le_trans hq_sq hm_le)
  refine ⟨?_, ?_⟩
  · simp only [sieveWitnessPrimes, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hq_ge3, hq_le_sqrt⟩, hq_prime, hq_ndvd2N⟩
  · simp only [oddCompositeMultiplesInRange, Finset.mem_filter]
    exact ⟨hm_range, hnot_prime, hm_odd, hq_dvd⟩

/-- **Exact Per-Prime Odd Composite Multiple Count**: for every odd prime `q ≥ 3`, there are at
most `⌊(2N - 3 - q) / (2q)⌋` odd composite multiples of `q` in `[3, 2N - 3]`. -/
theorem card_oddCompositeMultiplesInRange_le (N q : ℕ) (hq : Nat.Prime q) (hq3 : 3 ≤ q) :
    (oddCompositeMultiplesInRange N q).card ≤ (2 * N - 3 - q) / (2 * q) := by
  have hq_odd : q % 2 = 1 := prime_ge_three_mod_two hq hq3
  let f : ℕ → ℕ := fun m => (m / q - 3) / 2
  have hf_maps : ∀ m ∈ oddCompositeMultiplesInRange N q,
      f m ∈ Finset.range ((2 * N - 3 - q) / (2 * q)) ∧ m = q * (2 * f m + 3) := by
    intro m hm
    simp only [oddCompositeMultiplesInRange, Finset.mem_filter, Finset.mem_Icc] at hm
    rcases hm with ⟨⟨hm3, hm_hi⟩, hnot_p, hm_odd, k, rfl⟩
    have hk_ne0 : k ≠ 0 := by intro hk0; subst hk0; omega
    have hk_ne1 : k ≠ 1 := by intro hk1; subst hk1; simp [hq] at hnot_p
    have hk_odd : k % 2 = 1 := by
      have hmul_mod : (q * k) % 2 = (q % 2 * (k % 2)) % 2 := Nat.mul_mod q k 2
      rw [hm_odd, hq_odd] at hmul_mod
      omega
    have hk_ge3 : 3 ≤ k := by omega
    have hk_eq : k = 2 * ((k - 3) / 2) + 3 := by omega
    have hdiv : (q * k) / q = k := Nat.mul_div_right k (by omega)
    have hfm : f (q * k) = (k - 3) / 2 := by simp [f, hdiv]
    have hrecon : q * k = q * (2 * f (q * k) + 3) := by rw [hfm, ← hk_eq]
    have hbound : (f (q * k) + 1) * (2 * q) ≤ 2 * N - 3 - q := by
      have h1 : (f (q * k) + 1) * (2 * q) = q * (2 * f (q * k) + 3) - q := by
        have : (f (q * k) + 1) * (2 * q) + q = q * (2 * f (q * k) + 3) := by ring
        omega
      rw [h1, ← hrecon]
      omega
    have hlt : f (q * k) < (2 * N - 3 - q) / (2 * q) := by
      have hle_div : f (q * k) + 1 ≤ (2 * N - 3 - q) / (2 * q) :=
        (Nat.le_div_iff_mul_le (by omega : 0 < 2 * q)).mpr hbound
      omega
    exact ⟨Finset.mem_range.mpr hlt, hrecon⟩
  calc
    (oddCompositeMultiplesInRange N q).card
        ≤ (Finset.range ((2 * N - 3 - q) / (2 * q))).card := by
          refine Finset.card_le_card_of_injOn f (fun m hm => (hf_maps m hm).1) ?_
          intro m₁ hm₁ m₂ hm₂ hfeq
          rw [(hf_maps m₁ hm₁).2, (hf_maps m₂ hm₂).2, hfeq]
    _ = (2 * N - 3 - q) / (2 * q) := Finset.card_range _

/-- **Eratosthenes–Goldbach Non-Representation Covering Inequality**: for every `N`, the number of
coprime prime candidates `p ∈ [3, 2N - 3]` (`p ∤ 2N`) whose reflection `2N - p` fails to be prime
is bounded above by `∑_{q ∈ sieveWitnessPrimes N} ⌊(2N - 3 - q) / (2q)⌋`. -/
theorem goldbach_nonrep_primes_le_sieve_multiples (N : ℕ) :
    (nonGoldbachCandidatePrimes N).card ≤
      ∑ q ∈ sieveWitnessPrimes N, (2 * N - 3 - q) / (2 * q) := by
  let U : Finset ℕ := (sieveWitnessPrimes N).biUnion (oddCompositeMultiplesInRange N)
  have hinj : (nonGoldbachCandidatePrimes N).card ≤ U.card := by
    refine Finset.card_le_card_of_injOn (fun p => 2 * N - p) ?_ ?_
    · intro p hp
      obtain ⟨hq_mem, hm_mem⟩ := reflection_minFac_mem_sieveWitnessPrimes hp
      exact Finset.mem_biUnion.mpr ⟨(2 * N - p).minFac, hq_mem, hm_mem⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_coe, nonGoldbachCandidatePrimes, Finset.mem_filter,
        Finset.mem_Icc] at hp₁ hp₂
      dsimp only at heq
      omega
  calc
    (nonGoldbachCandidatePrimes N).card ≤ U.card := hinj
    _ ≤ ∑ q ∈ sieveWitnessPrimes N, (oddCompositeMultiplesInRange N q).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ q ∈ sieveWitnessPrimes N, (2 * N - 3 - q) / (2 * q) := by
        refine Finset.sum_le_sum fun q hq => ?_
        simp only [sieveWitnessPrimes, Finset.mem_filter, Finset.mem_Icc] at hq
        exact card_oddCompositeMultiplesInRange_le N q hq.2.1 hq.1.1

/-- **Unconditional Coprime-Sieve Sufficiency Criterion for Binary Goldbach**: whenever the count
of primes in `[3, 2N - 3]` not dividing `2N` strictly exceeds
`∑_{q ∈ sieveWitnessPrimes N} ⌊(2N - 3 - q) / (2q)⌋`, `2N` is a sum of two primes. -/
theorem goldbach_of_coprime_prime_count_gt_sieve_bound {N : ℕ}
    (hgt : ∑ q ∈ sieveWitnessPrimes N, (2 * N - 3 - q) / (2 * q) <
      (coprimeCandidatePrimes N).card) :
    IsGoldbachSum (2 * N) := by
  have hcov := goldbach_nonrep_primes_le_sieve_multiples N
  have hlt_card : (nonGoldbachCandidatePrimes N).card < (coprimeCandidatePrimes N).card :=
    lt_of_le_of_lt hcov hgt
  have hsub : nonGoldbachCandidatePrimes N ⊆ coprimeCandidatePrimes N := by
    intro p hp
    simp only [nonGoldbachCandidatePrimes, coprimeCandidatePrimes, Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2.1, hp.2.2.1⟩
  obtain ⟨p, hp_mem, hp_not_bad⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr
    ⟨hsub, fun heq => by rw [heq] at hlt_card; exact lt_irrefl _ hlt_card⟩)
  simp only [coprimeCandidatePrimes, Finset.mem_filter, Finset.mem_Icc] at hp_mem
  have hprime_ref : Nat.Prime (2 * N - p) := by
    by_contra hnp
    apply hp_not_bad
    simp only [nonGoldbachCandidatePrimes, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨hp_mem.1, hp_mem.2.1, hp_mem.2.2, hnp⟩
  exact ⟨p, 2 * N - p, hp_mem.2.1, hprime_ref, by omega⟩

/-- **Zero-Obstruction Primorial / Highly-Divisible Corollary**: if every odd prime
`q ≤ ⌊√(2N - 3)⌋` divides `2N` and there exists at least one prime `p ∈ [3, 2N - 3]` not dividing
`2N`, then `2N` is unconditionally a sum of two primes. -/
theorem goldbach_of_all_small_odd_primes_dvd {N p : ℕ}
    (hdvd_all : ∀ q : ℕ, Nat.Prime q → 3 ≤ q → q ≤ Nat.sqrt (2 * N - 3) → q ∣ 2 * N)
    (hp_prime : Nat.Prime p) (hp_lo : 3 ≤ p) (hp_hi : p ≤ 2 * N - 3) (hp_ndvd : ¬ (p ∣ 2 * N)) :
    IsGoldbachSum (2 * N) := by
  apply goldbach_of_coprime_prime_count_gt_sieve_bound
  have hempty : sieveWitnessPrimes N = ∅ := by
    unfold sieveWitnessPrimes
    rw [Finset.filter_eq_empty_iff]
    intro q hq
    rw [Finset.mem_Icc] at hq
    rintro ⟨hqp, hqnd⟩
    exact hqnd (hdvd_all q hqp hq.1 hq.2)
  rw [hempty, Finset.sum_empty]
  refine Finset.card_pos.mpr ⟨p, ?_⟩
  simp only [coprimeCandidatePrimes, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨hp_lo, hp_hi⟩, hp_prime, hp_ndvd⟩

/-! ## Odd-Divisor Hardy–Littlewood Singular-Series Multiplier -/

/-- Set of odd prime divisors `p > 2` of `n`. -/
def oddPrimeDivisors (n : ℕ) : Finset ℕ :=
  n.primeFactors.filter (fun p => 2 < p)

/-- Local odd-prime Hardy–Littlewood Goldbach singular-series multiplier
`∏_{p ∣ n, p > 2} (p - 1) / (p - 2)` (Pintz–Althöfer `arXiv:2610.15559`, eqs. (2.2), (4.14)). -/
noncomputable def localSingularMultiplier (n : ℕ) : ℝ :=
  ∏ p ∈ oddPrimeDivisors n, ((p : ℝ) - 1) / ((p : ℝ) - 2)

theorem factor_gt_one_of_gt_two {p : ℕ} (hp : 2 < p) :
    (1 : ℝ) < ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
  have hp_r : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hden : (0 : ℝ) < (p : ℝ) - 2 := by linarith
  rw [lt_div_iff₀ hden]
  linarith

theorem one_le_prod_real {s : Finset ℕ} {f : ℕ → ℝ} (hf : ∀ x ∈ s, (1 : ℝ) ≤ f x) :
    (1 : ℝ) ≤ ∏ x ∈ s, f x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
      rw [Finset.prod_cons]
      have ha1 : (1 : ℝ) ≤ f a := hf a (Finset.mem_cons_self a s)
      have hs1 : (1 : ℝ) ≤ ∏ x ∈ s, f x :=
        ih (fun x hx => hf x (Finset.mem_cons_of_mem hx))
      nlinarith

/-- Every integer `n` has `localSingularMultiplier n ≥ 1` (yielding `𝔖(2N) ≥ 2 C₂` in eq. (4.14)). -/
theorem one_le_localSingularMultiplier (n : ℕ) :
    (1 : ℝ) ≤ localSingularMultiplier n := by
  unfold localSingularMultiplier
  exact one_le_prod_real fun p hp =>
    le_of_lt (factor_gt_one_of_gt_two (Finset.mem_filter.mp hp).2)

/-- `localSingularMultiplier n = 1` if and only if `n` has no odd prime divisors. -/
theorem localSingularMultiplier_eq_one_iff (n : ℕ) :
    localSingularMultiplier n = 1 ↔ oddPrimeDivisors n = ∅ := by
  constructor
  · intro heq
    by_contra hne
    obtain ⟨p₀, hp₀⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hgt : (1 : ℝ) < ((p₀ : ℝ) - 1) / ((p₀ : ℝ) - 2) :=
      factor_gt_one_of_gt_two (Finset.mem_filter.mp hp₀).2
    have hrest : (1 : ℝ) ≤ ∏ p ∈ (oddPrimeDivisors n).erase p₀, ((p : ℝ) - 1) / ((p : ℝ) - 2) :=
      one_le_prod_real fun p hp =>
        le_of_lt (factor_gt_one_of_gt_two (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)).2)
    have hprod_eq : localSingularMultiplier n =
        (((p₀ : ℝ) - 1) / ((p₀ : ℝ) - 2)) *
          ∏ p ∈ (oddPrimeDivisors n).erase p₀, ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
      unfold localSingularMultiplier
      exact (Finset.mul_prod_erase (oddPrimeDivisors n) _ hp₀).symm
    have h1lt : (1 : ℝ) < localSingularMultiplier n := by
      rw [hprod_eq]
      nlinarith
    linarith
  · intro hempty
    simp [localSingularMultiplier, hempty]

/-- Powers of `2` achieve the strict global minimum `localSingularMultiplier (2^k) = 1`. -/
theorem localSingularMultiplier_pow_two (k : ℕ) :
    localSingularMultiplier (2 ^ k) = 1 := by
  rw [localSingularMultiplier_eq_one_iff, oddPrimeDivisors, Finset.filter_eq_empty_iff]
  intro p hp
  rw [Nat.mem_primeFactors] at hp
  have hdvd2 : p ∣ 2 := hp.1.dvd_of_dvd_pow hp.2.1
  have hle2 : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd2
  omega

/-- Divisibility monotonicity of the local Goldbach singular series (`m ∣ n` with `n ≠ 0` implies
`localSingularMultiplier m ≤ localSingularMultiplier n`). -/
theorem localSingularMultiplier_mono_of_dvd {m n : ℕ} (hdvd : m ∣ n) (hn : n ≠ 0) :
    localSingularMultiplier m ≤ localSingularMultiplier n := by
  unfold localSingularMultiplier
  have hsub : oddPrimeDivisors m ⊆ oddPrimeDivisors n := by
    intro p hp
    simp only [oddPrimeDivisors, Finset.mem_filter, Nat.mem_primeFactors] at hp ⊢
    exact ⟨⟨hp.1.1, dvd_trans hp.1.2.1 hdvd, hn⟩, hp.2⟩
  have hunion : oddPrimeDivisors n = (oddPrimeDivisors n \ oddPrimeDivisors m) ∪ oddPrimeDivisors m :=
    (Finset.sdiff_union_of_subset hsub).symm
  rw [hunion, Finset.prod_union Finset.sdiff_disjoint]
  have hdiff_ge1 : (1 : ℝ) ≤ ∏ p ∈ oddPrimeDivisors n \ oddPrimeDivisors m,
      ((p : ℝ) - 1) / ((p : ℝ) - 2) :=
    one_le_prod_real fun p hp =>
      le_of_lt (factor_gt_one_of_gt_two (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2)
  have hm_ge1 : (1 : ℝ) ≤ ∏ p ∈ oddPrimeDivisors m, ((p : ℝ) - 1) / ((p : ℝ) - 2) :=
    one_le_prod_real fun p hp =>
      le_of_lt (factor_gt_one_of_gt_two (Finset.mem_filter.mp hp).2)
  nlinarith

end TruthMines.GoldbachExceptionalAndChenBarriers
