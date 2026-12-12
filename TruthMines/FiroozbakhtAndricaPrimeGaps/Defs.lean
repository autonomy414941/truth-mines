import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false

/-!
# Firoozbakht, Andrica, Oppermann, Brocard, and Cramér–Granville Prime-Gap Conjectures

Core definitions and exact algebraic equivalences for the sequence of prime numbers
`nthPrime n` (`1`-indexed: `nthPrime 1 = 2`, `nthPrime 2 = 3`, `nthPrime 3 = 5`, ...)
and consecutive prime gaps `primeGap n = nthPrime (n + 1) - nthPrime n`:

1. **Firoozbakht's Conjecture (1982)**:
   `FiroozbakhtConjecture` (`(nthPrime (n + 1) : ℝ) ^ (1 / (n + 1 : ℝ)) < (nthPrime n : ℝ) ^ (1 / (n : ℝ))`)
   and its exact pure-integer reformulation `FiroozbakhtNatConjecture`
   (`nthPrime (n + 1) ^ n < nthPrime n ^ (n + 1)`), proved equivalent in
   `firoozbakhtConjecture_iff_nat`.
2. **Andrica's Conjecture (1986)**:
   `AndricaConjecture` (`√(nthPrime (n + 1)) - √(nthPrime n) < 1`) and its exact pure-integer
   reformulation `AndricaNatConjecture` (`(primeGap n - 1) ^ 2 < 4 * nthPrime n`), proved
   equivalent in `andricaConjecture_iff_nat`.
3. **Oppermann's Conjecture (1882)**, **Legendre's Conjecture**, and **Brocard's Conjecture (1904)**
   on primes in half-square and prime-square intervals.
4. **Cramér's Quadratic-Logarithm Bound (`O((log p_n)^2)`)** and **Granville's Cramér-Model
   Lower-Bound Conjecture** (`limsup g_n / (log p_n)^2 ≥ 2 e^{-γ}`).
-/

namespace TruthMines.FiroozbakhtAndricaPrimeGaps

/-- Zero-indexed `k`-th prime (`nthPrimeZero 0 = 2`, `nthPrimeZero 1 = 3`, ...). -/
noncomputable def nthPrimeZero (k : ℕ) : ℕ :=
  Nat.nth Nat.Prime k

/-- One-indexed `n`-th prime (`nthPrime 1 = 2`, `nthPrime 2 = 3`, ...; `nthPrime 0 = 2`). -/
noncomputable def nthPrime (n : ℕ) : ℕ :=
  Nat.nth Nat.Prime (n - 1)

/-- Consecutive prime gap `g_n = p_{n+1} - p_n` (`1`-indexed). -/
noncomputable def primeGap (n : ℕ) : ℕ :=
  nthPrime (n + 1) - nthPrime n

theorem nthPrime_succ (k : ℕ) : nthPrime (k + 1) = nthPrimeZero k := by
  simp [nthPrime, nthPrimeZero]

theorem prime_nthPrimeZero (k : ℕ) : Nat.Prime (nthPrimeZero k) :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k

theorem prime_nthPrime {n : ℕ} (_ : 1 ≤ n) : Nat.Prime (nthPrime n) :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n - 1)

theorem nthPrimeZero_strictMono : StrictMono nthPrimeZero :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

theorem nthPrime_strictMono {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    nthPrime m < nthPrime n := by
  unfold nthPrime
  exact nthPrimeZero_strictMono (by omega)

theorem nthPrime_lt_succ {n : ℕ} (hn : 1 ≤ n) : nthPrime n < nthPrime (n + 1) :=
  nthPrime_strictMono hn (by omega)

theorem two_le_nthPrime {n : ℕ} (hn : 1 ≤ n) : 2 ≤ nthPrime n :=
  (prime_nthPrime hn).two_le

theorem primeGap_pos {n : ℕ} (hn : 1 ≤ n) : 0 < primeGap n := by
  unfold primeGap
  have hlt := nthPrime_lt_succ hn
  omega

theorem nthPrime_add_primeGap {n : ℕ} (hn : 1 ≤ n) :
    nthPrime n + primeGap n = nthPrime (n + 1) := by
  unfold primeGap
  have hlt := nthPrime_lt_succ hn
  omega

theorem nthPrimeZero_zero : nthPrimeZero 0 = 2 := by
  have hp := prime_nthPrimeZero 0
  have hge2 : 2 ≤ nthPrimeZero 0 := hp.two_le
  have hle2 : nthPrimeZero 0 ≤ 2 := by
    have htwo : nthPrimeZero (Nat.count Nat.Prime 2) = 2 := by
      unfold nthPrimeZero
      exact Nat.nth_count Nat.prime_two
    rw [← htwo]
    exact nthPrimeZero_strictMono.monotone (Nat.zero_le _)
  omega

theorem nthPrime_one : nthPrime 1 = 2 :=
  nthPrimeZero_zero

theorem odd_nthPrime_of_two_le {n : ℕ} (hn : 2 ≤ n) : Odd (nthPrime n) := by
  have hp := prime_nthPrime (by omega : 1 ≤ n)
  have hgt : 2 < nthPrime n := by
    rw [← nthPrime_one]
    exact nthPrime_strictMono (by omega) hn
  exact hp.odd_of_ne_two (by omega)

theorem even_primeGap_of_two_le {n : ℕ} (hn : 2 ≤ n) : Even (primeGap n) := by
  rcases odd_nthPrime_of_two_le hn with ⟨a, ha⟩
  rcases odd_nthPrime_of_two_le (by omega : 2 ≤ n + 1) with ⟨b, hb⟩
  have hlt := nthPrime_lt_succ (by omega : 1 ≤ n)
  refine ⟨b - a, ?_⟩
  unfold primeGap
  omega

/-! ## Famous Open Prime-Gap Conjectures -/

/-- **Firoozbakht's Conjecture (1982)**: `p_{n+1}^{1/(n+1)} < p_n^{1/n}` for all `n ≥ 1`. -/
def FiroozbakhtConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (nthPrime (n + 1) : ℝ) ^ (1 / ((n + 1 : ℕ) : ℝ)) <
      (nthPrime n : ℝ) ^ (1 / (n : ℝ))

/-- Pure-integer form of Firoozbakht's Conjecture: `p_{n+1}^n < p_n^{n+1}` for all `n ≥ 1`. -/
def FiroozbakhtNatConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → nthPrime (n + 1) ^ n < nthPrime n ^ (n + 1)

/-- **Andrica's Conjecture (1986)**: `√p_{n+1} - √p_n < 1` for all `n ≥ 1`. -/
def AndricaConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    Real.sqrt (nthPrime (n + 1) : ℝ) - Real.sqrt (nthPrime n : ℝ) < 1

/-- Pure-integer form of Andrica's Conjecture: `(p_{n+1} - p_n - 1)^2 < 4 p_n` for all `n ≥ 1`. -/
def AndricaNatConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → (primeGap n - 1) ^ 2 < 4 * nthPrime n

/-- **Oppermann's Conjecture (1882)**: For every `m ≥ 2`, each half-square interval
`(m(m - 1), m^2)` and `(m^2, m(m + 1))` contains at least one prime. -/
def OppermannConjecture : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    (∃ p : ℕ, Nat.Prime p ∧ m * (m - 1) < p ∧ p < m ^ 2) ∧
    (∃ q : ℕ, Nat.Prime q ∧ m ^ 2 < q ∧ q < m * (m + 1))

/-- **Legendre's Conjecture**: For every `m ≥ 1`, `(m^2, (m + 1)^2)` contains a prime. -/
def LegendrePrimeSquareConjecture : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ p : ℕ, Nat.Prime p ∧ m ^ 2 < p ∧ p < (m + 1) ^ 2

/-- **Brocard's Conjecture (1904)**: For every `n ≥ 2` (`p_n ≥ 3`), there are at least `4`
primes strictly between `p_n^2` and `p_{n+1}^2`. -/
def BrocardPrimeSquareConjecture : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    4 ≤ ((Finset.Ioo (nthPrime n ^ 2) (nthPrime (n + 1) ^ 2)).filter Nat.Prime).card

/-- **Cramér's Bounded-Ratio Prime-Gap Conjecture (`O((log p_n)^2)`)**: There exists `C > 0`
such that `p_{n+1} - p_n ≤ C (log p_n)^2` for all `n ≥ 2`. -/
def CramerBoundConjecture : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
    (primeGap n : ℝ) ≤ C * (Real.log (nthPrime n : ℝ)) ^ 2

/-- **Granville's Cramér-Model Conjecture (`limsup ≥ c_G`)** parameterized by threshold `c`
(instantiated at `2 e^{-γ} ≈ 1.12291897` in `GranvilleRefinementAtConstant`): infinitely many
prime gaps exceed `c' (log p_n)^2` for every `c' < c`. -/
def PrimeGapLimsupAtLeast (c : ℝ) : Prop :=
  ∀ c' : ℝ, c' < c → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
    c' * (Real.log (nthPrime n : ℝ)) ^ 2 < (primeGap n : ℝ)

/-! ## Exact Real-to-Integer Equivalences -/

theorem rpow_inv_lt_iff_pow_lt {a b n : ℕ} (hn : 1 ≤ n) :
    (b : ℝ) ^ (1 / ((n + 1 : ℕ) : ℝ)) < (a : ℝ) ^ (1 / (n : ℝ)) ↔
      b ^ n < a ^ (n + 1) := by
  have haR : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  have hbR : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1R : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + 1)
  have hprod : (0 : ℝ) < (n : ℝ) * ((n + 1 : ℕ) : ℝ) := mul_pos hnR hn1R
  have hleft :
      ((b : ℝ) ^ (1 / ((n + 1 : ℕ) : ℝ))) ^ ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) =
        ((b ^ n : ℕ) : ℝ) := by
    rw [← Real.rpow_mul hbR]
    have hexp : 1 / ((n + 1 : ℕ) : ℝ) * ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) = (n : ℝ) := by
      field_simp
    rw [hexp, Real.rpow_natCast, Nat.cast_pow]
  have hright :
      ((a : ℝ) ^ (1 / (n : ℝ))) ^ ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) =
        ((a ^ (n + 1) : ℕ) : ℝ) := by
    rw [← Real.rpow_mul haR]
    have hexp : 1 / (n : ℝ) * ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) = ((n + 1 : ℕ) : ℝ) := by
      field_simp
    rw [hexp, Real.rpow_natCast, Nat.cast_pow]
  have hnonnegL : (0 : ℝ) ≤ (b : ℝ) ^ (1 / ((n + 1 : ℕ) : ℝ)) :=
    Real.rpow_nonneg hbR _
  have hnonnegR : (0 : ℝ) ≤ (a : ℝ) ^ (1 / (n : ℝ)) :=
    Real.rpow_nonneg haR _
  constructor
  · intro hlt
    have hpow := Real.rpow_lt_rpow hnonnegL hlt hprod
    rw [hleft, hright] at hpow
    exact_mod_cast hpow
  · intro hlt
    have hltR : ((b ^ n : ℕ) : ℝ) < ((a ^ (n + 1) : ℕ) : ℝ) := by exact_mod_cast hlt
    rw [← hleft, ← hright] at hltR
    by_contra hge
    have hle := not_lt.mp hge
    have hpow := Real.rpow_le_rpow hnonnegR hle (le_of_lt hprod)
    exact not_lt_of_ge hpow hltR

/-- Exact equivalence between the real-power and pure-integer forms of Firoozbakht's Conjecture. -/
theorem firoozbakhtConjecture_iff_nat :
    FiroozbakhtConjecture ↔ FiroozbakhtNatConjecture := by
  constructor
  · intro h n hn
    exact (rpow_inv_lt_iff_pow_lt hn).mp (h n hn)
  · intro h n hn
    exact (rpow_inv_lt_iff_pow_lt hn).mpr (h n hn)

theorem sqrt_sub_lt_one_iff_nat {a b : ℕ} (hab : a < b) :
    Real.sqrt (b : ℝ) - Real.sqrt (a : ℝ) < 1 ↔ (b - a - 1) ^ 2 < 4 * a := by
  have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
  have hsq_a : Real.sqrt (a : ℝ) ^ 2 = (a : ℝ) := Real.sq_sqrt ha0
  have hsq_b : Real.sqrt (b : ℝ) ^ 2 = (b : ℝ) := Real.sq_sqrt hb0
  have hge1 : 1 ≤ b - a := by omega
  have hsub_nonneg : (0 : ℝ) ≤ ((b - a - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hcast_eq : ((b - a - 1 : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) - 1 := by
    have hba : a + 1 ≤ b := by omega
    rw [Nat.cast_sub hge1, Nat.cast_sub (le_of_lt hab), Nat.cast_one]
  constructor
  · intro hlt
    have h1 : Real.sqrt (b : ℝ) < Real.sqrt (a : ℝ) + 1 := by linarith
    have h2 : (Real.sqrt (b : ℝ)) ^ 2 < (Real.sqrt (a : ℝ) + 1) ^ 2 := by
      nlinarith [Real.sqrt_nonneg (b : ℝ), Real.sqrt_nonneg (a : ℝ)]
    rw [hsq_b] at h2
    have h3 : (b : ℝ) - (a : ℝ) - 1 < 2 * Real.sqrt (a : ℝ) := by
      nlinarith [hsq_a]
    rw [← hcast_eq] at h3
    have h4 : (((b - a - 1 : ℕ) : ℝ)) ^ 2 < (2 * Real.sqrt (a : ℝ)) ^ 2 := by
      nlinarith [hsub_nonneg, Real.sqrt_nonneg (a : ℝ)]
    have h5 : (((b - a - 1) ^ 2 : ℕ) : ℝ) < ((4 * a : ℕ) : ℝ) := by
      push_cast
      nlinarith [hsq_a, h4]
    exact_mod_cast h5
  · intro hlt
    have hltR : (((b - a - 1 : ℕ) : ℝ)) ^ 2 < (2 * Real.sqrt (a : ℝ)) ^ 2 := by
      have hcast : (((b - a - 1) ^ 2 : ℕ) : ℝ) < ((4 * a : ℕ) : ℝ) := by exact_mod_cast hlt
      push_cast at hcast ⊢
      nlinarith [hsq_a, hcast]
    have h3 : ((b - a - 1 : ℕ) : ℝ) < 2 * Real.sqrt (a : ℝ) := by
      nlinarith [hsub_nonneg, Real.sqrt_nonneg (a : ℝ)]
    rw [hcast_eq] at h3
    have h2 : (Real.sqrt (b : ℝ)) ^ 2 < (Real.sqrt (a : ℝ) + 1) ^ 2 := by
      nlinarith [hsq_a, hsq_b]
    have h1 : Real.sqrt (b : ℝ) < Real.sqrt (a : ℝ) + 1 := by
      nlinarith [Real.sqrt_nonneg (b : ℝ), Real.sqrt_nonneg (a : ℝ)]
    linarith

/-- Exact equivalence between the real-radical and pure-integer forms of Andrica's Conjecture. -/
theorem andricaConjecture_iff_nat :
    AndricaConjecture ↔ AndricaNatConjecture := by
  constructor
  · intro h n hn
    exact (sqrt_sub_lt_one_iff_nat (nthPrime_lt_succ hn)).mp (h n hn)
  · intro h n hn
    exact (sqrt_sub_lt_one_iff_nat (nthPrime_lt_succ hn)).mpr (h n hn)

end TruthMines.FiroozbakhtAndricaPrimeGaps
