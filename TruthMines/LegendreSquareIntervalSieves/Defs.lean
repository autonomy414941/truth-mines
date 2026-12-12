import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

/-!
# Legendre's Conjecture, Almost-Primes Between Consecutive Squares, and Primorial Covering

Core definitions and structural equivalences for **Legendre's Conjecture** (1798; Landau's 1912 ICM
Problem #3), the almost-prime relaxation `Ω(a) ≤ k` for `a ∈ (n^2, (n + 1)^2)` studied by
Dudek–Johnston (`arXiv:2501.18048`) and Campbell (`arXiv:2603.10356v2`, *J. Number Theory* 2026),
and the translation-invariant primorial covering predicate `PrimorialCoversLength n` (`j(P(n)) > 2n`).
-/

set_option autoImplicit false

namespace TruthMines.LegendreSquareIntervalSieves

/-- **Legendre's Conjecture at `n`**: there exists a prime strictly between `n^2` and `(n + 1)^2`. -/
def LegendreConjectureAt (n : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2

/-- **Legendre's Conjecture**: every interval `(n^2, (n + 1)^2)` (`n ≥ 1`) contains a prime. -/
def LegendreConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → LegendreConjectureAt n

/-- **`k`-Almost-Prime in `(n^2, (n + 1)^2)`**: there exists an integer `a ∈ (n^2, (n + 1)^2)`
having at most `k` prime factors counted with multiplicity (`Ω(a) = a.primeFactorsList.length ≤ k`). -/
def AlmostPrimeInSquareInterval (k n : ℕ) : Prop :=
  ∃ a : ℕ, n ^ 2 < a ∧ a < (n + 1) ^ 2 ∧ a.primeFactorsList.length ≤ k

/-- **Translation-Invariant Primorial Covering of Length `2n`** (`j(P(n)) > 2n`):
there exists a shift `M : ℕ` such that every integer in `{M + 1, ..., M + 2n}` is divisible by at
least one prime `p ≤ n`. -/
def PrimorialCoversLength (n : ℕ) : Prop :=
  ∃ M : ℕ, ∀ j ∈ Finset.Icc 1 (2 * n), ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ p ∣ M + j

theorem almostPrimeInSquareInterval_mono {k₁ k₂ n : ℕ} (hk : k₁ ≤ k₂)
    (h : AlmostPrimeInSquareInterval k₁ n) : AlmostPrimeInSquareInterval k₂ n := by
  rcases h with ⟨a, hlo, hhi, hlen⟩
  exact ⟨a, hlo, hhi, le_trans hlen hk⟩

theorem almostPrimeInSquareInterval_of_legendreConjectureAt {k n : ℕ} (hk : 1 ≤ k)
    (h : LegendreConjectureAt n) : AlmostPrimeInSquareInterval k n := by
  rcases h with ⟨p, hp, hlo, hhi⟩
  refine ⟨p, hlo, hhi, ?_⟩
  rw [Nat.primeFactorsList_prime hp]
  simpa using hk

/-- For `n ≥ 1`, `1`-almost-primes in `(n^2, (n + 1)^2)` coincide with primes in `(n^2, (n + 1)^2)`. -/
theorem almostPrimeInSquareInterval_one_iff {n : ℕ} (hn : 1 ≤ n) :
    AlmostPrimeInSquareInterval 1 n ↔ LegendreConjectureAt n := by
  constructor
  · rintro ⟨a, hlo, hhi, hlen⟩
    have ha2 : 2 ≤ a := by nlinarith
    have hne : a.primeFactorsList ≠ [] := by
      rw [ne_eq, Nat.primeFactorsList_eq_nil]
      omega
    cases hlist : a.primeFactorsList with
    | nil => exact False.elim (hne hlist)
    | cons p rest =>
      have hrest : rest = [] := by
        rw [hlist] at hlen
        cases rest with
        | nil => rfl
        | cons q tl => simp at hlen
      subst hrest
      have hprod : a.primeFactorsList.prod = a := Nat.prod_primeFactorsList (by omega)
      rw [hlist, List.prod_singleton] at hprod
      have hp_mem : p ∈ a.primeFactorsList := by rw [hlist]; simp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactorsList hp_mem
      subst hprod
      exact ⟨p, hp_prime, hlo, hhi⟩
  · exact almostPrimeInSquareInterval_of_legendreConjectureAt (le_refl 1)

/-- **Translation-Invariant Primorial Sifting Implies Legendre's Conjecture**:
Whenever `¬ PrimorialCoversLength n` (equivalently `j(P(n)) ≤ 2n`), the Legendre interval
`(n^2, (n + 1)^2)` contains a prime purely by translation-invariant sifting by primes `p ≤ n`. -/
theorem legendreConjectureAt_of_not_primorialCoversLength {n : ℕ} (hn : 1 ≤ n)
    (hnc : ¬ PrimorialCoversLength n) : LegendreConjectureAt n := by
  by_contra hleg
  apply hnc
  refine ⟨n ^ 2, fun j hj => ?_⟩
  rw [Finset.mem_Icc] at hj
  set a := n ^ 2 + j
  have ha_lo : n ^ 2 < a := by omega
  have ha_hi : a < (n + 1) ^ 2 := by dsimp only [a]; nlinarith
  have ha_ge2 : 2 ≤ a := by dsimp only [a]; nlinarith
  have hnot_prime : ¬ a.Prime := fun hp => hleg ⟨a, hp, ha_lo, ha_hi⟩
  have hmin_prime : a.minFac.Prime := Nat.minFac_prime (by omega)
  have hmin_dvd : a.minFac ∣ a := Nat.minFac_dvd a
  have hmin_sq : a.minFac ^ 2 ≤ a := Nat.minFac_sq_le_self (by omega) hnot_prime
  have hmin_le : a.minFac ≤ n := by nlinarith
  exact ⟨a.minFac, hmin_prime, hmin_le, hmin_dvd⟩

/-- Contrapositive reduction: any counterexample `n ≥ 1` to Legendre's Conjecture forces
`PrimorialCoversLength n` witnessed at `M = n^2`. -/
theorem primorialCoversLength_of_not_legendreConjectureAt {n : ℕ} (hn : 1 ≤ n)
    (hnot : ¬ LegendreConjectureAt n) : PrimorialCoversLength n := by
  by_contra hnc
  exact hnot (legendreConjectureAt_of_not_primorialCoversLength hn hnc)

end TruthMines.LegendreSquareIntervalSieves
